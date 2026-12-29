//! Shared-unrolling multi-bad BMC (`check_multi_bad`, `check_multi_bad_model`).

use crate::bmc::format_named_witness;
use crate::certify;
use crate::unroll::Unroll;
use crate::verify::PreparedTrace;
use informal_aig::Aig;
use informal_sat::Answer;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// One bad target falsified during [`check_multi_bad`] or [`check_multi_bad_model`].
#[derive(Debug, Clone)]
pub struct MultiBadHit {
    /// Index into `raw_aig.bads` (aligned with `Op::Bad` order) that fired.
    pub bad_idx: usize,
    /// Zero-based cycle/step depth at which `raw_aig.bads[bad_idx]` fired.
    pub depth: u32,
    /// Named `informalw 1` witness on the unsimplified cluster AIG.
    pub witness: String,
    /// Lifted trace over the unsimplified cluster AIG.
    pub trace: PreparedTrace,
}

/// Summary returned by [`check_multi_bad`] / [`check_multi_bad_model`].
#[derive(Debug, Clone, Default)]
pub struct MultiBadOutcome {
    /// Deepest frame `k` proved UNSAT for every remaining active target.
    pub max_bound: Option<u32>,
    /// True if environment constraints became UNSAT at `max_bound`.
    pub constraints_unsat: bool,
    /// Indices into `raw_aig.bads` that were not hit before checking stopped.
    pub surviving: Vec<usize>,
}

/// Replay `tr` over `g` frames `0..=d`, verifying `Init`, all constraints in
/// every frame, and specifically that `g.bads[bad_idx]` holds in frame `d`.
pub fn replay_target(
    g: &Aig,
    bad_idx: usize,
    tr: &certify::Trace,
    d: usize,
) -> Result<(), String> {
    let Some(&target_bad) = g.bads.get(bad_idx) else {
        return Err(format!("bad index {bad_idx} out of range"));
    };
    if tr.init.len() != g.latches.len() {
        return Err(format!(
            "init length {} does not match {} latches",
            tr.init.len(),
            g.latches.len()
        ));
    }
    if tr.inputs.len() <= d {
        return Err(format!(
            "trace has {} frames, need at least {}",
            tr.inputs.len(),
            d + 1
        ));
    }
    let lv = |val: &[bool], l: informal_aig::Lit| {
        val[informal_aig::var(l) as usize] ^ informal_aig::is_neg(l)
    };
    let n = g.nodes.len();
    let mut state = tr.init.clone();
    let mut val = vec![false; n];
    for (f, frame_in) in tr.inputs.iter().enumerate().take(d + 1) {
        if frame_in.len() != g.inputs.len() {
            return Err(format!(
                "frame {f} input length {} does not match {} inputs",
                frame_in.len(),
                g.inputs.len()
            ));
        }
        let mut li = 0usize;
        let mut ii = 0usize;
        for v in 0..n {
            val[v] = match g.nodes[v] {
                informal_aig::Node::Const => false,
                informal_aig::Node::Input => {
                    let b = frame_in[ii];
                    ii += 1;
                    b
                }
                informal_aig::Node::Latch => {
                    let b = state[li];
                    li += 1;
                    b
                }
                informal_aig::Node::And(a, b) => lv(&val, a) && lv(&val, b),
            };
        }
        if f == 0 {
            for (idx, l) in g.latches.iter().enumerate() {
                let ok = match l.init {
                    informal_aig::Init::Zero => !state[idx],
                    informal_aig::Init::One => state[idx],
                    informal_aig::Init::Free => true,
                    informal_aig::Init::Expr(e) => state[idx] == lv(&val, e),
                };
                if !ok {
                    return Err(format!("latch {idx} initial value mismatch"));
                }
            }
        }
        if let Some(c) = g.constraints.iter().position(|&c| !lv(&val, c)) {
            return Err(format!("constraint {c} fails at frame {f}"));
        }
        if f == d && !lv(&val, target_bad) {
            return Err(format!("bad[{bad_idx}] does not hold at frame {d}"));
        }
        for (i, l) in g.latches.iter().enumerate() {
            state[i] = lv(&val, l.next);
        }
    }
    Ok(())
}

/// Run shared-unrolling multi-bad BMC directly in memory on `raw_aig`,
/// retiring each falsified target as soon as it fires and invoking `on_hit`
/// with a verified trace and `informalw 1` witness.
pub fn check_multi_bad(
    raw_aig: &Aig,
    timeout: Duration,
    max_depth: Option<u32>,
    stop: Option<&AtomicBool>,
    on_hit: &mut dyn FnMut(MultiBadHit),
) -> MultiBadOutcome {
    let deadline = Instant::now() + timeout;
    let should_stop = || {
        stop.is_some_and(|s| s.load(Ordering::SeqCst))
            || Instant::now() >= deadline
            || informal_engine::memory::exceeded()
    };
    let all_indices: Vec<usize> = (0..raw_aig.bads.len()).collect();
    if raw_aig.bads.is_empty() || should_stop() {
        return MultiBadOutcome {
            max_bound: None,
            constraints_unsat: false,
            surviving: all_indices,
        };
    }

    let Some((simp, _, latch_map, input_map)) =
        informal_aig::preprocess::simplify_maps_until(raw_aig, &should_stop)
    else {
        return MultiBadOutcome {
            max_bound: None,
            constraints_unsat: false,
            surviving: all_indices,
        };
    };

    let mut sat = informal_sat::best();
    let stop_ptr = stop.map(|s| s as *const AtomicBool as usize);
    sat.set_terminate(Box::new(move || {
        let user_stop = stop_ptr.is_some_and(|addr| {
            // SAFETY: `sat` is owned by `Unroll` inside this stack frame and
            // dropped before `check_multi_bad` returns, while `stop` outlives the call.
            unsafe { &*(addr as *const AtomicBool) }.load(Ordering::SeqCst)
        });
        user_stop || Instant::now() >= deadline || informal_engine::memory::exceeded()
    }));

    let mut u = Unroll::new(&simp, sat, false);
    let mut active: Vec<usize> = (0..simp.bads.len())
        .filter(|&idx| simp.bads[idx] != informal_aig::FALSE)
        .collect();
    let mut retired: Vec<bool> = vec![false; raw_aig.bads.len()];
    let mut max_bound: Option<u32> = None;
    let mut constraints_unsat = false;
    let mut any_unverified = false;
    let mut k = 0usize;

    loop {
        if active.is_empty() || should_stop() {
            break;
        }
        if max_depth.is_some_and(|m| k > m as usize) {
            break;
        }
        if u.add_frame_until(true, &should_stop).is_none() {
            break;
        }
        // If constraints alone are UNSAT at frame `k`, no remaining target can fire at >= k.
        if !simp.constraints.is_empty() && u.sat.solve(&[]) == Answer::Unsat {
            constraints_unsat = true;
            if !any_unverified {
                max_bound = Some(k as u32);
            }
            break;
        }

        let mut frame_finished = false;
        while !active.is_empty() {
            if should_stop() {
                break;
            }
            let assume = if active.len() == 1 {
                u.lit(k, simp.bads[active[0]])
            } else {
                let act = u.new_var();
                let mut cl = Vec::with_capacity(active.len() + 1);
                cl.push(-act);
                for &idx in &active {
                    cl.push(u.lit(k, simp.bads[idx]));
                }
                u.sat.add_clause(&cl);
                act
            };

            match u.sat.solve(&[assume]) {
                Answer::Sat => {
                    let hitting: Vec<usize> = active
                        .iter()
                        .copied()
                        .filter(|&idx| u.sat.value(u.lit(k, simp.bads[idx])))
                        .collect();
                    let simp_tr =
                        (!hitting.is_empty()).then(|| PreparedTrace::from_unroll(&simp, &u, k));
                    if active.len() > 1 {
                        u.sat.add_clause(&[-assume]);
                    }
                    let Some(simp_tr) = simp_tr else {
                        break;
                    };
                    let lifted = simp_tr.lift_maps(&simp, &latch_map, &input_map, raw_aig);
                    let witness = format_named_witness(raw_aig, &lifted.init, &lifted.inputs);
                    let mut any_retired = false;
                    for idx in hitting {
                        if replay_target(raw_aig, idx, &lifted, k).is_ok() {
                            // Never assert `-bad[idx]@k` for a SAT target: doing so would
                            // over-constrain the transition system for later targets whose
                            // paths pass through the same state. Retiring `idx` from
                            // `active` excludes it from all subsequent disjunctions.
                            retired[idx] = true;
                            any_retired = true;
                            on_hit(MultiBadHit {
                                bad_idx: idx,
                                depth: k as u32,
                                witness: witness.clone(),
                                trace: PreparedTrace {
                                    init: lifted.init.clone(),
                                    inputs: lifted.inputs.clone(),
                                },
                            });
                        } else {
                            // Unverified hit: drop from `active` (leaving `retired[idx] == false`)
                            // and suppress future `max_bound` advances so a surviving target is
                            // never given a bound past an unverified frame.
                            any_unverified = true;
                            active.retain(|&x| x != idx);
                            any_retired = true;
                        }
                    }
                    active.retain(|&idx| !retired[idx]);
                    if !any_retired {
                        break;
                    }
                }
                Answer::Unsat => {
                    if active.len() > 1 {
                        u.sat.add_clause(&[-assume]);
                    }
                    for &idx in &active {
                        u.sat.add_clause(&[-u.lit(k, simp.bads[idx])]);
                    }
                    if !any_unverified {
                        max_bound = Some(k as u32);
                    }
                    frame_finished = true;
                    break;
                }
                Answer::Unknown => {
                    break;
                }
            }
        }
        if !frame_finished {
            if active.is_empty() && !any_unverified {
                max_bound = Some(k as u32);
            }
            break;
        }
        k += 1;
    }

    let surviving = (0..raw_aig.bads.len())
        .filter(|&idx| !retired[idx])
        .collect();
    MultiBadOutcome {
        max_bound,
        constraints_unsat,
        surviving,
    }
}

/// Bit-blast a pruned multi-bad Btor2 [`informal_ir::Model`] directly in memory
/// and run [`check_multi_bad`] without touching disk.
pub fn check_multi_bad_model(
    model: &informal_ir::Model,
    timeout: Duration,
    max_depth: Option<u32>,
    stop: Option<&AtomicBool>,
    on_hit: &mut dyn FnMut(MultiBadHit),
) -> Result<MultiBadOutcome, String> {
    let raw_aig = informal_aig::btor::from_btor2_raw(model).map_err(|e| format!("{e:#}"))?;
    Ok(check_multi_bad(&raw_aig, timeout, max_depth, stop, on_hit))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn multi_bad_bmc_retires_simultaneous_and_staggered_hits_and_records_bound() {
        let btor = "\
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
12 constd 1 2
13 eq 2 4 12
14 constd 1 4
15 eq 2 4 14
16 constd 1 7
17 eq 2 4 16
18 bad 13 p_d2a
19 bad 13 p_d2b
20 bad 15 p_d4
21 bad 17 p_safe
";
        let m = informal_ir::parse(btor).unwrap();
        let mut hits: Vec<(usize, u32, String)> = Vec::new();
        let out = check_multi_bad_model(
            &m,
            Duration::from_secs(10),
            Some(8),
            None,
            &mut |h| hits.push((h.bad_idx, h.depth, h.witness)),
        )
        .unwrap();

        assert_eq!(out.max_bound, Some(8));
        assert!(!out.constraints_unsat);
        assert_eq!(out.surviving, vec![3]);
        assert_eq!(hits.len(), 3);
        let mut hit_pairs: Vec<(usize, u32)> = hits.iter().map(|(i, d, _)| (*i, *d)).collect();
        hit_pairs.sort();
        assert_eq!(hit_pairs, vec![(0, 2), (1, 2), (2, 4)]);
        for (_, d, w) in &hits {
            assert!(w.starts_with(&format!("informalw 1\ndepth {d}\n")), "{w}");
        }
    }
}
