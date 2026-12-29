//! Shared-frame multi-property IC3 / PDR (`Stage B`).
//!
//! Runs a single IC3 frame sequence `F_0, F_1, ..., F_k` and standing invariant
//! set `inf` across a cluster of compatible safety targets (`g.bads[0..m]`).
//!
//! # Soundness
//! Every lemma added to `frames[1..=k]` or promoted to `inf` is proved
//! unreachable from `Init` under `(Init, T, Constraints)` alone (independent of
//! any target `bad` literal). Consequently:
//! - When one target `t` produces a counterexample in `block()`, retiring only
//!   `t` preserves 100% soundness of all learned lemmas for every remaining
//!   active target.
//! - After Houdini promotes mutually inductive clauses to `inf`, any active
//!   target `t` for which `inf & Constraints & t` is UNSAT retires early as
//!   `Safe` with `inf` as its inductive invariant.
//! - When forward propagation empties some frame `i`, `frames[i+1..] U inf`
//!   proves every remaining active target `Safe` simultaneously.
//! - [`check_multi_ic3_model`] independently verifies every `Safe` invariant
//!   via [`crate::certify::check_target`] and every `Unsafe` counterexample via
//!   target-specific trace extraction and replay on the unsimplified cluster AIG.

use super::{t, Config, Cube, Ic3, Solver};
use crate::bmc::{format_named_witness, replay_target};
use crate::certify;
use crate::hub::HubBridge;
use crate::prep::latch_keys_of;
use crate::verify::PreparedTrace;
use informal_aig::{is_neg, var, Aig, Init, Lit, FALSE};
use informal_engine::{CanonicalClause, LatchKey, LemmaHub, RunContext};
use informal_sat::{Answer, Sat};
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Verification status of one target bad output in [`Ic3::check_multi`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BadTargetStatus {
    /// Still active (neither proved nor falsified yet).
    Active,
    /// Proved safe with an inductive invariant (blocked state cubes on `g`).
    Safe(Vec<Cube>),
    /// Falsified at zero-based step depth `depth`.
    Unsafe {
        /// Zero-based cycle/step depth at which the target bad literal fired.
        depth: u32,
    },
}

/// One target bad output tracked inside [`Ic3::check_multi`].
#[derive(Debug, Clone)]
pub struct BadTarget {
    /// Index into `g.bads` (aligned with cluster `Op::Bad` order).
    pub idx: usize,
    /// AIG literal for `g.bads[idx]`.
    pub lit: Lit,
    /// Current verification status of this target.
    pub status: BadTargetStatus,
}

/// Live settlement notification emitted by [`Ic3::check_multi_with`].
#[derive(Debug, Clone)]
pub enum MultiIc3Event {
    /// Target `idx` proved safe with inductive invariant cubes on the IC3 AIG.
    Safe {
        /// Index into `g.bads`.
        idx: usize,
        /// Blocked state cubes forming the inductive invariant on `g`.
        invariant: Vec<Cube>,
    },
    /// Target `idx` falsified at step `depth`.
    Unsafe {
        /// Index into `g.bads`.
        idx: usize,
        /// Zero-based counterexample depth.
        depth: u32,
    },
}

/// Final summary returned by [`Ic3::check_multi`] / [`Ic3::check_multi_with`].
#[derive(Debug, Clone)]
pub struct MultiIc3Outcome {
    /// Per-target final statuses in `0..g.bads.len()` order.
    pub targets: Vec<BadTarget>,
    /// Highest IC3 frame depth reached.
    pub depth: usize,
}

/// One independently verified target settled during [`check_multi_ic3_model`].
#[derive(Debug, Clone)]
pub enum MultiIc3Settled {
    /// Target `bad_idx` proved safe and verified via `certify::check_target` on
    /// the unsimplified cluster AIG.
    Safe {
        /// Index into `raw_aig.bads` (aligned with cluster `Op::Bad` order).
        bad_idx: usize,
        /// Canonical clauses over cluster [`LatchKey`]s for downstream
        /// certificate projection onto isolated per-property models.
        canonical_clauses: Vec<CanonicalClause>,
    },
    /// Target `bad_idx` falsified with a verified trace and `informalw 1` witness.
    Unsafe {
        /// Index into `raw_aig.bads` (aligned with cluster `Op::Bad` order).
        bad_idx: usize,
        /// Zero-based cycle/step depth at which `raw_aig.bads[bad_idx]` fired.
        depth: u32,
        /// Named `informalw 1` witness on the unsimplified cluster AIG.
        witness: String,
        /// Lifted trace over the unsimplified cluster AIG.
        trace: PreparedTrace,
    },
}

/// Summary returned by [`check_multi_ic3_model`].
#[derive(Debug, Clone, Default)]
pub struct MultiIc3ModelOutcome {
    /// Highest IC3 frame depth reached.
    pub depth: usize,
    /// Indices into `raw_aig.bads` that remained unsettled (or failed certification).
    pub surviving: Vec<usize>,
}

impl<'g> Ic3<'g> {
    /// Construct a multi-target IC3 instance with [`Config::default`].
    ///
    /// Returns `None` when `g` contains `Init::Expr` latches.
    pub fn new_multi(g: &'g Aig, make_sat: Box<dyn Fn() -> Box<dyn Sat>>) -> Option<Self> {
        Self::with_config_multi_until(g, make_sat, Config::default(), &|| false)
    }

    /// Construct a multi-target IC3 instance with explicit [`Config`], aborting
    /// early if `stop()` triggers during CNF template ingestion.
    pub fn with_config_multi_until(
        g: &'g Aig,
        make_sat: Box<dyn Fn() -> Box<dyn Sat>>,
        cfg: Config,
        stop: &dyn Fn() -> bool,
    ) -> Option<Self> {
        Self::with_config_until(g, make_sat, cfg, stop)
    }

    /// Run shared-frame multi-property IC3/PDR across all targets in `self.g.bads`.
    pub fn check_multi(&mut self, ctx: &RunContext) -> MultiIc3Outcome {
        self.check_multi_with(ctx, &mut |_| {})
    }

    /// Like [`Ic3::check_multi`], invoking `on_event` live whenever a target is
    /// proved safe or falsified.
    pub fn check_multi_with(
        &mut self,
        ctx: &RunContext,
        on_event: &mut dyn FnMut(MultiIc3Event),
    ) -> MultiIc3Outcome {
        self.open_trace_if_needed();
        let mut targets: Vec<BadTarget> = self
            .g
            .bads
            .iter()
            .enumerate()
            .map(|(idx, &lit)| {
                if lit == FALSE {
                    on_event(MultiIc3Event::Safe {
                        idx,
                        invariant: Vec::new(),
                    });
                    BadTarget {
                        idx,
                        lit,
                        status: BadTargetStatus::Safe(Vec::new()),
                    }
                } else {
                    BadTarget {
                        idx,
                        lit,
                        status: BadTargetStatus::Active,
                    }
                }
            })
            .collect();

        if !targets
            .iter()
            .any(|t| matches!(t.status, BadTargetStatus::Active))
        {
            self.proof_level = Some(0);
            return MultiIc3Outcome {
                targets,
                depth: self.top(),
            };
        }

        // If standing invariants were seeded upfront (e.g. from LemmaHub),
        // retire any target already ruled out by `inf & Constraints`.
        if !self.inf.is_empty() && !ctx.should_stop() {
            self.retire_by_standing(&mut targets, ctx, on_event);
            if !targets
                .iter()
                .any(|t| matches!(t.status, BadTargetStatus::Active))
            {
                return MultiIc3Outcome {
                    targets,
                    depth: self.top(),
                };
            }
        }

        // Base check (k = 0): test `F_0 & Constraints & t.lit` for each active
        // target independently so a depth-0 CEX retires only that target.
        for target in &mut targets {
            if !matches!(target.status, BadTargetStatus::Active) {
                continue;
            }
            if ctx.should_stop() {
                return MultiIc3Outcome {
                    targets,
                    depth: self.top(),
                };
            }
            let mut a0 = self.frame_assumptions(0);
            a0.push(t(target.lit));
            if self.single {
                self.solvers[0].sat.set_active_groups_from(0);
            }
            match self.sol(0).sat.solve(&a0) {
                Answer::Sat => {
                    target.status = BadTargetStatus::Unsafe { depth: 0 };
                    on_event(MultiIc3Event::Unsafe {
                        idx: target.idx,
                        depth: 0,
                    });
                }
                Answer::Unknown => {
                    return MultiIc3Outcome {
                        targets,
                        depth: self.top(),
                    };
                }
                Answer::Unsat => {}
            }
        }

        if !targets
            .iter()
            .any(|t| matches!(t.status, BadTargetStatus::Active))
        {
            return MultiIc3Outcome {
                targets,
                depth: self.top(),
            };
        }

        self.push_frame(); // F_1

        loop {
            if ctx.should_stop() {
                break;
            }
            self.import(ctx);

            // Block bad states in the top frame for every active target.
            let mut aborted = false;
            for target in &mut targets {
                while matches!(target.status, BadTargetStatus::Active) {
                    if ctx.should_stop() {
                        aborted = true;
                        break;
                    }
                    self.import(ctx);
                    let k = self.top();
                    let tlit = t(target.lit);
                    let dom = self.domain(&[tlit], k);
                    let mut ak = self.frame_assumptions(k);
                    ak.push(tlit);
                    if self.single {
                        self.solvers[0].sat.set_active_groups_from(k as u32);
                    }
                    match self.sol(k).sat.solve_domain(&ak, &dom) {
                        Answer::Unknown => {
                            aborted = true;
                            break;
                        }
                        Answer::Unsat => break,
                        Answer::Sat => {
                            let (latches, inputs) = self.model(k);
                            let cube = self.lift(latches, &inputs, &[tlit]);
                            match self.block(cube, ctx) {
                                Err(depth) => {
                                    // Real counterexample for this target only:
                                    // all lemmas learned in frames[1..=k] and
                                    // `inf` remain sound for remaining targets.
                                    target.status = BadTargetStatus::Unsafe {
                                        depth: depth as u32,
                                    };
                                    on_event(MultiIc3Event::Unsafe {
                                        idx: target.idx,
                                        depth: depth as u32,
                                    });
                                    break;
                                }
                                Ok(false) => {
                                    aborted = true;
                                    break;
                                }
                                Ok(true) => {}
                            }
                        }
                    }
                }
                if aborted {
                    break;
                }
            }

            if aborted
                || !targets
                    .iter()
                    .any(|t| matches!(t.status, BadTargetStatus::Active))
            {
                break;
            }

            self.push_frame();
            if self.propagate(ctx) {
                let inv = self.invariant().unwrap_or_default();
                if let Some(hub) = &self.hub {
                    hub.publish_standing(&inv);
                }
                for target in &mut targets {
                    if matches!(target.status, BadTargetStatus::Active) {
                        target.status = BadTargetStatus::Safe(inv.clone());
                        on_event(MultiIc3Event::Safe {
                            idx: target.idx,
                            invariant: inv.clone(),
                        });
                    }
                }
                break;
            }

            let pool: usize = self.frames[1..].iter().map(Vec::len).sum();
            let due = if self.cfg.houdini_grow {
                pool >= 100 && pool >= 2 * self.pool_after_houdini
            } else {
                self.cfg.houdini_every > 0 && self.top().is_multiple_of(self.cfg.houdini_every)
            };
            if due && !self.has_inn {
                self.houdini_to_inf(ctx);
                self.pool_after_houdini = self.frames[1..].iter().map(Vec::len).sum();
                if !self.inf.is_empty() && !ctx.should_stop() {
                    self.retire_by_standing(&mut targets, ctx, on_event);
                    if !targets
                        .iter()
                        .any(|t| matches!(t.status, BadTargetStatus::Active))
                    {
                        break;
                    }
                }
            }
        }

        MultiIc3Outcome {
            targets,
            depth: self.top(),
        }
    }

    /// Test `inf & Constraints & t.lit` for each active target `t`; if UNSAT,
    /// retire `t` early as `Safe` with the current standing invariant.
    fn retire_by_standing(
        &mut self,
        targets: &mut [BadTarget],
        ctx: &RunContext,
        on_event: &mut dyn FnMut(MultiIc3Event),
    ) {
        if self.inf.is_empty() {
            return;
        }
        let standing = self.standing_invariant();
        if self.single {
            let group_past_all = self.frames.len() as u32;
            let mut inf_roots = Vec::new();
            for c in &self.inf {
                for &l in c {
                    inf_roots.push(t(l));
                }
            }
            for target in targets.iter_mut() {
                if !matches!(target.status, BadTargetStatus::Active) {
                    continue;
                }
                if ctx.should_stop() {
                    break;
                }
                let tlit = t(target.lit);
                let mut roots = Vec::with_capacity(inf_roots.len() + 1);
                roots.push(tlit);
                roots.extend_from_slice(&inf_roots);
                let dom = self.domain(&roots, 0);
                self.solvers[0].sat.set_active_groups_from(group_past_all);
                if self.solvers[0].sat.solve_domain(&[tlit], &dom) == Answer::Unsat {
                    target.status = BadTargetStatus::Safe(standing.clone());
                    on_event(MultiIc3Event::Safe {
                        idx: target.idx,
                        invariant: standing.clone(),
                    });
                }
            }
            return;
        }

        // Per-frame solver layout: build a fresh solver with `T & Constraints & inf`.
        let Some(base) = Solver::new_until(&self.t, self.nvars, (self.make_sat)(), &|| {
            ctx.should_stop()
        }) else {
            return;
        };
        let mut s = self.base_solver_from(base);
        for c in &self.inf {
            let clause: Vec<i32> = c.iter().map(|&l| -t(l)).collect();
            s.sat.add_clause(&clause);
        }
        for target in targets.iter_mut() {
            if !matches!(target.status, BadTargetStatus::Active) {
                continue;
            }
            if ctx.should_stop() {
                break;
            }
            if s.sat.solve(&[t(target.lit)]) == Answer::Unsat {
                target.status = BadTargetStatus::Safe(standing.clone());
                on_event(MultiIc3Event::Safe {
                    idx: target.idx,
                    invariant: standing.clone(),
                });
            }
        }
    }
}

/// Encode lifted clauses over `raw_aig` latch literals into canonical clauses
/// over [`LatchKey`]s so downstream callers can project certificates onto
/// isolated per-property models.
fn canonicalize_raw_clauses(
    raw_aig: &Aig,
    latch_keys: &[LatchKey],
    clauses: &[certify::Clause],
) -> Option<Vec<CanonicalClause>> {
    let var_to_key: HashMap<u32, LatchKey> = raw_aig
        .latches
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let key = latch_keys
                .get(i)
                .cloned()
                .unwrap_or_else(|| LatchKey::index(i as u32));
            (var(l.lit), key)
        })
        .collect();
    let mut out = Vec::with_capacity(clauses.len());
    for c in clauses {
        let mut cc = Vec::with_capacity(c.len());
        for &l in c {
            let key = var_to_key.get(&var(l))?.clone();
            cc.push((key, is_neg(l)));
        }
        cc.sort_unstable();
        cc.dedup();
        out.push(cc);
    }
    Some(out)
}

/// Bit-blast a pruned multi-bad Btor2 [`informal_ir::Model`] directly in memory,
/// run shared-frame multi-property IC3/PDR with bidirectional [`LemmaHub`]
/// standing-invariant sharing, independently verify every settled target on the
/// unsimplified cluster AIG, and stream verified results live to `on_settled`.
pub fn check_multi_ic3_model(
    model: &informal_ir::Model,
    timeout: Duration,
    stop: Option<Arc<AtomicBool>>,
    lemma_hub: Option<Arc<LemmaHub>>,
    on_settled: &mut dyn FnMut(MultiIc3Settled),
) -> Result<MultiIc3ModelOutcome, String> {
    let raw_aig = informal_aig::btor::from_btor2_raw(model).map_err(|e| format!("{e:#}"))?;
    let all_indices: Vec<usize> = (0..raw_aig.bads.len()).collect();
    let deadline = Instant::now() + timeout;
    let cancel_flag = stop.unwrap_or_else(|| Arc::new(AtomicBool::new(false)));
    let should_stop = || {
        cancel_flag.load(Ordering::SeqCst)
            || Instant::now() >= deadline
            || informal_engine::memory::exceeded()
    };
    if raw_aig.bads.is_empty() || should_stop() {
        return Ok(MultiIc3ModelOutcome {
            depth: 0,
            surviving: all_indices,
        });
    }

    let Some((simp, _, latch_map, input_map)) =
        informal_aig::preprocess::simplify_maps_until(&raw_aig, &should_stop)
    else {
        return Ok(MultiIc3ModelOutcome {
            depth: 0,
            surviving: all_indices,
        });
    };
    if simp.latches.iter().any(|l| matches!(l.init, Init::Expr(_))) || should_stop() {
        return Ok(MultiIc3ModelOutcome {
            depth: 0,
            surviving: all_indices,
        });
    }

    let mut ctx = RunContext::new(timeout);
    ctx.deadline = deadline;
    ctx.cancel = informal_engine::CancelToken::from_shared(cancel_flag.clone());
    ctx.lemma_hub = lemma_hub;
    let cancel_for_sat = cancel_flag.clone();
    let make_sat = move || -> Box<dyn Sat> {
        let mut s = informal_sat::Mini::with_seed(0);
        let cf = cancel_for_sat.clone();
        s.set_terminate(Box::new(move || {
            cf.load(Ordering::SeqCst)
                || Instant::now() >= deadline
                || informal_engine::memory::exceeded()
        }));
        Box::new(s)
    };
    let cancel_for_verify = cancel_flag.clone();
    let make_verify_sat = move || -> Box<dyn Sat> {
        let mut s = informal_sat::best();
        let cf = cancel_for_verify.clone();
        s.set_terminate(Box::new(move || {
            cf.load(Ordering::SeqCst)
                || Instant::now() >= deadline
                || informal_engine::memory::exceeded()
        }));
        s
    };

    let cfg = Config {
        houdini_every: 4,
        ..Config::default()
    };
    let Some(mut ic3) =
        Ic3::with_config_multi_until(&simp, Box::new(make_sat), cfg, &should_stop)
    else {
        return Ok(MultiIc3ModelOutcome {
            depth: 0,
            surviving: all_indices,
        });
    };

    if let Some(mut hub) = HubBridge::from_parts(&raw_aig, &simp, &latch_map, &ctx, "informal-ic3")
    {
        let seeded = hub.poll_standing_verified(&simp, &[], &ctx, Duration::from_secs(1));
        if !seeded.is_empty() {
            ic3.assume_invariant(seeded);
        }
        ic3.attach_hub(hub);
    }

    let latch_keys = latch_keys_of(&raw_aig);
    let mut settled = vec![false; raw_aig.bads.len()];

    let verify_stop = || {
        cancel_flag.load(Ordering::SeqCst)
            || Instant::now() >= deadline
            || informal_engine::memory::exceeded()
    };

    let out = ic3.check_multi_with(&ctx, &mut |ev| {
        if verify_stop() {
            return;
        }
        match ev {
            MultiIc3Event::Safe { idx, invariant } => {
                if settled.get(idx).copied().unwrap_or(true) {
                    return;
                }
                let Ok(lifted_clauses) = certify::lift(&raw_aig, &latch_map, &simp, &invariant)
                else {
                    return;
                };
                if certify::check_target(&raw_aig, idx, &lifted_clauses, &make_verify_sat).is_ok() {
                    let canonical_clauses =
                        canonicalize_raw_clauses(&raw_aig, &latch_keys, &lifted_clauses)
                            .unwrap_or_default();
                    settled[idx] = true;
                    on_settled(MultiIc3Settled::Safe {
                        bad_idx: idx,
                        canonical_clauses,
                    });
                }
            }
            MultiIc3Event::Unsafe { idx, depth } => {
                if settled.get(idx).copied().unwrap_or(true) {
                    return;
                }
                let d = depth as usize;
                let lifted = certify::find_unsafe_target(
                    &simp,
                    idx,
                    d,
                    &make_verify_sat,
                    &verify_stop,
                )
                .ok()
                .and_then(|simp_tr| {
                    let lifted = PreparedTrace {
                        init: simp_tr.init,
                        inputs: simp_tr.inputs,
                    }
                    .lift_maps(&simp, &latch_map, &input_map, &raw_aig);
                    replay_target(&raw_aig, idx, &lifted, d)
                        .ok()
                        .map(|()| lifted)
                })
                .or_else(|| {
                    certify::find_unsafe_target(&raw_aig, idx, d, &make_verify_sat, &verify_stop)
                        .ok()
                });
                let Some(tr) = lifted else {
                    return;
                };
                let witness = format_named_witness(&raw_aig, &tr.init, &tr.inputs);
                settled[idx] = true;
                on_settled(MultiIc3Settled::Unsafe {
                    bad_idx: idx,
                    depth,
                    witness,
                    trace: PreparedTrace {
                        init: tr.init,
                        inputs: tr.inputs,
                    },
                });
            }
        }
    });

    let surviving = (0..raw_aig.bads.len())
        .filter(|&idx| !settled[idx])
        .collect();
    Ok(MultiIc3ModelOutcome {
        depth: out.depth,
        surviving,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    /// Multi-bad wrapping 3-bit counter (0..=5 -> 0):
    /// - bad[0]: cnt == 7 (Safe)
    /// - bad[1]: cnt == 6 (Safe)
    /// - bad[2]: cnt == 4 (Unsafe at depth 4)
    /// - bad[3]: cnt == 0 (Unsafe at depth 0)
    fn multi_counter_btor() -> &'static str {
        "\
1 sort bitvec 3
2 sort bitvec 1
3 zero 1
4 state 1 cnt
5 init 1 4 3
6 one 1
7 add 1 4 6
8 constd 1 5
9 eq 2 4 8
10 ite 1 9 3 7
11 next 1 4 10
12 constd 1 7
13 eq 2 4 12
14 bad 13 b_safe7
15 constd 1 6
16 eq 2 4 15
17 bad 16 b_safe6
18 constd 1 4
19 eq 2 4 18
20 bad 19 b_cex4
21 constd 1 0
22 eq 2 4 21
23 bad 22 b_cex0
"
    }

    #[test]
    fn multi_ic3_settles_mixed_safe_and_unsafe_targets_with_verification() {
        if informal_sat::Cadical::signature().is_none() {
            informal_engine::tool_missing("needs CaDiCaL");
            return;
        }
        let model = informal_ir::parse(multi_counter_btor()).unwrap();
        let hub = Arc::new(LemmaHub::new());
        let mut results: HashMap<usize, MultiIc3Settled> = HashMap::new();
        let out = check_multi_ic3_model(
            &model,
            Duration::from_secs(15),
            None,
            Some(hub),
            &mut |s| {
                let idx = match &s {
                    MultiIc3Settled::Safe { bad_idx, .. }
                    | MultiIc3Settled::Unsafe { bad_idx, .. } => *bad_idx,
                };
                results.insert(idx, s);
            },
        )
        .unwrap();

        assert!(
            out.surviving.is_empty(),
            "all 4 targets should settle, surviving: {:?}",
            out.surviving
        );
        assert!(matches!(
            results.get(&0),
            Some(MultiIc3Settled::Safe { .. })
        ));
        assert!(matches!(
            results.get(&1),
            Some(MultiIc3Settled::Safe { .. })
        ));
        assert!(matches!(
            results.get(&2),
            Some(MultiIc3Settled::Unsafe { depth: 4, witness, .. }) if witness.contains("depth 4\n")
        ));
        assert!(matches!(
            results.get(&3),
            Some(MultiIc3Settled::Unsafe { depth: 0, witness, .. }) if witness.contains("depth 0\n")
        ));
    }
}
