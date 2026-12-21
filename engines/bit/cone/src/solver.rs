//! COI-clustered multi-property reachability driver with shared inductive frontier.

use crate::cluster::{cluster_targets, ConeCluster};
use crate::sim::sim_sweep_cluster;
use informal_aig::{Aig, Lit};
use informal_bmc::certify;
use informal_bmc::ic3::{Cube, Ic3};
use informal_engine::{RunContext, Verdict};
use informal_sat::Sat;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::time::Duration;

/// Configuration for [`solve_multi_target`].
#[derive(Debug, Clone)]
pub struct ConeConfig {
    /// Minimum Jaccard COI overlap (`0.0..=1.0`) to merge targets into one cluster.
    pub min_jaccard: f64,
    /// Maximum targets per COI cluster.
    pub max_cluster_size: usize,
    /// Number of 64-lane bit-parallel simulation cycles in Phase 0.
    pub sim_cycles: usize,
    /// Deterministic PRNG seed for Phase-0 simulation.
    pub sim_seed: u64,
    /// Per-target timeout budget inside Phase-1 IC3.
    pub per_target_timeout: Duration,
}

impl Default for ConeConfig {
    fn default() -> Self {
        Self {
            min_jaccard: 0.7,
            max_cluster_size: 64,
            sim_cycles: 128,
            sim_seed: 0xC0DE_1C30,
            per_target_timeout: Duration::from_secs(30),
        }
    }
}

/// Verified status of one target in `Aig::bads`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum TargetStatus {
    /// Target `bad` is reachable (witnessed at `depth`, verified on the un-preprocessed AIG).
    Reachable { depth: usize, via_sim: bool },
    /// Target `bad` is unreachable (inductive invariant verified by `informal_bmc::certify::check`).
    Unreachable { invariant_clauses: usize },
    /// Solver did not close within budget.
    Unknown { reason: String },
}

/// Result record for a single target index in `Aig::bads`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetResult {
    pub target_idx: usize,
    pub cluster_idx: usize,
    pub outcome: TargetStatus,
}

/// Aggregate result of running `Cone-IC3` on a multi-target AIG.
#[derive(Debug, Clone)]
pub struct ConeOutcome {
    pub clusters: Vec<ConeCluster>,
    pub sim_retired: usize,
    pub shared_lemmas_reused: usize,
    pub results: Vec<TargetResult>,
}

fn single_target_aig(g: &Aig, bad: Lit) -> Aig {
    let mut sub = g.clone();
    sub.bads = vec![bad];
    sub
}

fn cubes_to_clauses(cubes: &[Cube]) -> Vec<certify::Clause> {
    cubes
        .iter()
        .map(|c| c.iter().map(|&l| informal_aig::neg(l)).collect())
        .collect()
}

/// Solve all `g.bads` targets using COI clustering, Phase-0 64-lane sim sweep, and
/// Phase-1 shared-invariant IC3 with per-target TCB verification.
pub fn solve_multi_target(
    g: &Aig,
    cfg: &ConeConfig,
    make_sat: impl Fn() -> Box<dyn Sat> + Copy + Sync + 'static,
    ctx: &RunContext,
) -> ConeOutcome {
    let clusters = cluster_targets(g, cfg.min_jaccard, cfg.max_cluster_size);
    let mut results = Vec::with_capacity(g.bads.len());
    let mut sim_retired = 0usize;
    let mut shared_lemmas_reused = 0usize;

    for (cluster_idx, cluster) in clusters.iter().enumerate() {
        if ctx.should_stop() {
            for &tid in &cluster.targets {
                results.push(TargetResult {
                    target_idx: tid,
                    cluster_idx,
                    outcome: TargetStatus::Unknown {
                        reason: ctx.stop_reason().into(),
                    },
                });
            }
            continue;
        }

        // Phase 0: 64-lane bit-parallel simulation across all cluster targets at once.
        let sim_hits = sim_sweep_cluster(g, &cluster.targets, cfg.sim_cycles, cfg.sim_seed);

        // Cluster-shared proved inductive cubes (sound across all targets sharing (I, T, C)).
        let mut shared_set: BTreeSet<Cube> = BTreeSet::new();
        let mut shared_cubes: Vec<Cube> = Vec::new();

        for &tid in &cluster.targets {
            let sub = single_target_aig(g, g.bads[tid]);
            if let Some(&hit_depth) = sim_hits.get(&tid) {
                // Confirm sim hit with exact bounded SAT witness on the un-preprocessed model.
                if let Ok(trace) =
                    certify::find_unsafe(&sub, hit_depth, &make_sat, &|| ctx.should_stop())
                {
                    if certify::replay_unsafe(&sub, hit_depth, &trace).is_ok() {
                        sim_retired += 1;
                        results.push(TargetResult {
                            target_idx: tid,
                            cluster_idx,
                            outcome: TargetStatus::Reachable {
                                depth: hit_depth,
                                via_sim: true,
                            },
                        });
                        continue;
                    }
                }
            }

            if ctx.should_stop() {
                results.push(TargetResult {
                    target_idx: tid,
                    cluster_idx,
                    outcome: TargetStatus::Unknown {
                        reason: ctx.stop_reason().into(),
                    },
                });
                continue;
            }

            // Phase 1: IC3 seeded with every inductive cube proved by earlier sibling targets.
            let target_ctx = RunContext::new(cfg.per_target_timeout);
            let Some(mut ic3) = Ic3::new(&sub, Box::new(make_sat)) else {
                results.push(TargetResult {
                    target_idx: tid,
                    cluster_idx,
                    outcome: TargetStatus::Unknown {
                        reason: "ic3 init failed".into(),
                    },
                });
                continue;
            };
            if !shared_cubes.is_empty() {
                shared_lemmas_reused += shared_cubes.len();
                ic3.assume_invariant(shared_cubes.clone());
            }

            let outcome = match ic3.check(&target_ctx) {
                Verdict::Safe => {
                    if let Some(inv_cubes) = ic3.invariant() {
                        let clauses = cubes_to_clauses(&inv_cubes);
                        if certify::check(&sub, &clauses, &make_sat).is_ok() {
                            // Harvest newly proved inductive cubes into the shared cluster frontier.
                            for mut cube in inv_cubes {
                                cube.sort_unstable();
                                if shared_set.insert(cube.clone()) {
                                    shared_cubes.push(cube);
                                }
                            }
                            TargetStatus::Unreachable {
                                invariant_clauses: clauses.len(),
                            }
                        } else {
                            TargetStatus::Unknown {
                                reason: "invariant failed TCB check".into(),
                            }
                        }
                    } else {
                        TargetStatus::Unknown {
                            reason: "no invariant returned".into(),
                        }
                    }
                }
                Verdict::Unsafe { depth } => {
                    let d = depth.unwrap_or(0) as usize;
                    if let Ok(trace) = certify::find_unsafe(&sub, d, &make_sat, &|| false) {
                        if certify::replay_unsafe(&sub, d, &trace).is_ok() {
                            TargetStatus::Reachable {
                                depth: d,
                                via_sim: false,
                            }
                        } else {
                            TargetStatus::Unknown {
                                reason: "CEX replay failed".into(),
                            }
                        }
                    } else {
                        TargetStatus::Unknown {
                            reason: "CEX reconstruction failed".into(),
                        }
                    }
                }
                Verdict::Unknown { reason } => TargetStatus::Unknown { reason },
            };

            results.push(TargetResult {
                target_idx: tid,
                cluster_idx,
                outcome,
            });
        }
    }

    results.sort_by_key(|r| r.target_idx);
    ConeOutcome {
        clusters,
        sim_retired,
        shared_lemmas_reused,
        results,
    }
}
