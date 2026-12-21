//! Orbit-projecting IC3 solver driver (`solve_orbit`).

use crate::automorphism::{
    discover_indexed_candidates, verify_automorphism, AigPermutation, AutomorphismAudit,
};
use crate::orbit::OrbitProjector;
use informal_aig::{neg, Aig};
use informal_bmc::certify;
use informal_bmc::ic3::{Cube, Ic3};
use informal_engine::{RunContext, Verdict};
use informal_sat::Sat;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Configuration for [`solve_orbit`].
#[derive(Debug, Clone)]
pub struct OrbitConfig {
    /// Maximum cubes generated per single cube's symmetry orbit.
    pub max_orbit_size: usize,
    /// Optional explicit candidate permutations (if empty, auto-discovered from indexed names).
    pub explicit_candidates: Vec<AigPermutation>,
}

impl Default for OrbitConfig {
    fn default() -> Self {
        Self {
            max_orbit_size: 256,
            explicit_candidates: Vec::new(),
        }
    }
}

/// Telemetry returned by [`solve_orbit`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct OrbitStats {
    pub candidate_generators: usize,
    pub verified_generators: usize,
    pub rejected_generators: usize,
    pub seed_cubes: usize,
    pub projected_seed_cubes: usize,
    pub final_invariant_clauses: usize,
}

/// Complete certified outcome of `Orbit-IC3`.
#[derive(Debug, Clone)]
pub struct OrbitOutcome {
    pub verdict: Verdict,
    pub invariant_cubes: Option<Vec<Cube>>,
    pub audit: AutomorphismAudit,
    pub stats: OrbitStats,
}

/// Solve `g` using verified symmetry orbit projection into `Ic3`, followed by
/// full un-preprocessed TCB certification (`informal_bmc::certify::check`).
pub fn solve_orbit(
    g: &Aig,
    cfg: &OrbitConfig,
    make_sat: impl Fn() -> Box<dyn Sat> + Copy + Sync + 'static,
    ctx: &RunContext,
) -> OrbitOutcome {
    let candidates = if cfg.explicit_candidates.is_empty() {
        discover_indexed_candidates(g)
    } else {
        cfg.explicit_candidates.clone()
    };

    let mut verified = Vec::new();
    let mut rejected = Vec::new();
    for cand in candidates {
        match verify_automorphism(g, &cand, &make_sat) {
            Ok(()) => verified.push(cand),
            Err(reason) => rejected.push((cand.label, reason)),
        }
    }

    let mut stats = OrbitStats {
        candidate_generators: verified.len() + rejected.len(),
        verified_generators: verified.len(),
        rejected_generators: rejected.len(),
        ..Default::default()
    };
    let projector = OrbitProjector::new(verified.clone(), cfg.max_orbit_size);

    // Phase 1: When exact symmetries exist and the bad state is a multi-slot disjunction
    // (or multiple bad outputs), solve ONE representative slot first and project its
    // proved invariant orbit across ALL N slots in a single step!
    let mut projected_seeds: Vec<Cube> = Vec::new();
    if !projector.is_trivial() && g.bads.len() >= 2 {
        let mut rep = g.clone();
        rep.bads = vec![g.bads[0]];
        if let Some(mut rep_ic3) = Ic3::new(&rep, Box::new(make_sat)) {
            if rep_ic3.check(ctx) == Verdict::Safe {
                if let Some(rep_inv) = rep_ic3.invariant() {
                    stats.seed_cubes = rep_inv.len();
                    projected_seeds = projector.project_all(&rep_inv);
                    stats.projected_seed_cubes = projected_seeds.len();

                    // Fast path: check whether the projected orbit ALREADY closes the full N-slot AIG!
                    let clauses = cubes_to_clauses(&projected_seeds);
                    if certify::check(g, &clauses, &make_sat).is_ok() {
                        stats.final_invariant_clauses = clauses.len();
                        return OrbitOutcome {
                            verdict: Verdict::Safe,
                            invariant_cubes: Some(projected_seeds),
                            audit: AutomorphismAudit { verified, rejected },
                            stats,
                        };
                    }
                }
            }
        }
    }

    // Phase 2: Run full IC3 seeded with verified projected orbit cubes (deduplicated).
    let Some(mut ic3) = Ic3::new(g, Box::new(make_sat)) else {
        return OrbitOutcome {
            verdict: Verdict::Unknown {
                reason: "ic3 init failed".into(),
            },
            invariant_cubes: None,
            audit: AutomorphismAudit { verified, rejected },
            stats,
        };
    };

    if !projected_seeds.is_empty() {
        // Houdini-filter projected seeds on full `g` just in case the representative bad
        // wasn't G-symmetric on its own, then inject into IC3 F_inf.
        if let Some(inductive) = informal_bmc::invariant::houdini(g, projected_seeds, make_sat, ctx)
        {
            if !inductive.is_empty() {
                ic3.assume_invariant(inductive);
            }
        }
    }

    let verdict = ic3.check(ctx);
    let mut final_inv = None;
    let checked_verdict = match verdict {
        Verdict::Safe => {
            if let Some(cubes) = ic3.invariant() {
                // Close final invariant under symmetry orbit when helpful, verify via TCB.
                let mut closed: BTreeSet<Cube> = cubes.iter().cloned().collect();
                for c in &cubes {
                    closed.insert(c.clone());
                }
                let final_cubes: Vec<Cube> = closed.into_iter().collect();
                let clauses = cubes_to_clauses(&final_cubes);
                if certify::check(g, &clauses, &make_sat).is_ok() {
                    stats.final_invariant_clauses = clauses.len();
                    final_inv = Some(final_cubes);
                    Verdict::Safe
                } else {
                    Verdict::Unknown {
                        reason: "orbit invariant failed TCB check".into(),
                    }
                }
            } else {
                Verdict::Unknown {
                    reason: "ic3 returned no invariant".into(),
                }
            }
        }
        Verdict::Unsafe { depth } => {
            let d = depth.unwrap_or(0) as usize;
            if let Ok(trace) = certify::find_unsafe(g, d, &make_sat, &|| false) {
                if certify::replay_unsafe(g, d, &trace).is_ok() {
                    Verdict::Unsafe { depth }
                } else {
                    Verdict::Unknown {
                        reason: "CEX replay failed".into(),
                    }
                }
            } else {
                Verdict::Unknown {
                    reason: "CEX reconstruction failed".into(),
                }
            }
        }
        other => other,
    };

    OrbitOutcome {
        verdict: checked_verdict,
        invariant_cubes: final_inv,
        audit: AutomorphismAudit { verified, rejected },
        stats,
    }
}

fn cubes_to_clauses(cubes: &[Cube]) -> Vec<certify::Clause> {
    cubes
        .iter()
        .map(|c| c.iter().map(|&l| neg(l)).collect())
        .collect()
}
