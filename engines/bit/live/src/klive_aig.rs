//! Safety-AIG construction and certified one-shot streak helpers for
//! [`crate::KLive`] (`informal-klive`).

use informal_aig::{is_neg, neg, var, Aig, Init, Lit, Node, FALSE, TRUE};
use informal_bmc::unroll::Unroll;
use informal_bmc::{certify, ic3, invariant, seed_raw_aig_from_hub, solver};
use informal_engine::{Progress, RunContext, Verdict};
use informal_sat::Answer;
use std::time::{Duration, Instant};

fn or(g: &mut Aig, a: Lit, b: Lit) -> Lit {
    neg(g.and(neg(a), neg(b)))
}

/// Build the `k`-liveness safety AIG for bound `k` from `raw_g`.
/// Keeps `raw_g.bads` first, then appends one counter-overflow `bad` per
/// justice property in `raw_g.justice`. Adds zero new primary inputs.
pub(crate) fn build_klive_aig(raw_g: &Aig, k: u32) -> Aig {
    let mut g = raw_g.clone();
    let justice = std::mem::take(&mut g.justice);
    let fairness = std::mem::take(&mut g.fairness);
    // When a verified autonomous cyclic `<prefix>_clock_phase` counter is present
    // and no explicit fairness constraints exist, append `phase_zero` as an extra
    // round-robin obligation (100% sound since `phase == 0` holds infinitely often
    // on every infinite trace, capping counter increments to at most 1 per LCM cycle).
    let phase_zero = if fairness.is_empty() {
        informal_aig::l2s::build_clock_phase_zero(&mut g)
    } else {
        None
    };

    for conds in &justice {
        let mut all: Vec<Lit> = conds.iter().chain(&fairness).copied().collect();
        if let Some(pz) = phase_zero {
            if !all.contains(&pz) {
                all.push(pz);
            }
        }
        let hit = match all.as_slice() {
            [] => TRUE,
            [single] => *single,
            many => {
                let seen: Vec<Lit> = (0..many.len()).map(|_| g.latch(Init::Zero)).collect();
                let now: Vec<Lit> = seen
                    .iter()
                    .zip(many)
                    .map(|(&s, &c)| or(&mut g, s, c))
                    .collect();
                let mut all_now = TRUE;
                for &n in &now {
                    all_now = g.and(all_now, n);
                }
                let keep_round = neg(all_now);
                for (&s, &n) in seen.iter().zip(&now) {
                    let nxt = g.and(keep_round, n);
                    g.set_next(s, nxt);
                }
                all_now
            }
        };

        let cnt_bad = if k == 0 {
            hit
        } else {
            let w = (u32::BITS - k.leading_zeros()) as usize;
            let cnt: Vec<Lit> = (0..w).map(|_| g.latch(Init::Zero)).collect();
            let mut at_k = TRUE;
            for (b, &cb) in cnt.iter().enumerate() {
                let bit_lit = if (k >> b) & 1 == 1 { cb } else { neg(cb) };
                at_k = g.and(at_k, bit_lit);
            }
            let overflow = g.and(at_k, hit);
            let inc = g.and(hit, neg(at_k));
            let mut carry = inc;
            for &cb in &cnt {
                let nxt = g.xor(cb, carry);
                carry = g.and(cb, carry);
                g.set_next(cb, nxt);
            }
            overflow
        };
        g.bads.push(cnt_bad);
    }
    g
}

fn verify_no_streak_with_inv(
    raw_g: &Aig,
    raw_inv: &[certify::Clause],
    h: Lit,
    depth: usize,
    ctx: &RunContext,
) -> Result<(), String> {
    if !raw_inv.is_empty() {
        let mut rg_only = raw_g.clone();
        rg_only.bads.clear();
        rg_only.justice.clear();
        rg_only.fairness.clear();
        certify::check(&rg_only, raw_inv, &|| solver(ctx))?;
    }

    let mut sat = solver(ctx);
    sat.reserve(1);
    let tru: informal_sat::Lit = 1;
    sat.add_clause(&[tru]);
    let mut next_v: informal_sat::Lit = 2;
    let mut prev_frame: Vec<informal_sat::Lit> = Vec::new();
    let map_lit = |frame: &[informal_sat::Lit], l: Lit| -> informal_sat::Lit {
        let v = frame[var(l) as usize];
        if is_neg(l) {
            -v
        } else {
            v
        }
    };
    for f in 0..=depth {
        if ctx.should_stop() {
            return Err("streak certificate check stopped".into());
        }
        sat.reserve(raw_g.nodes.len() as i32);
        let mut cur = vec![0; raw_g.nodes.len()];
        let mut li = 0usize;
        for (vi, node) in raw_g.nodes.iter().enumerate() {
            cur[vi] = match *node {
                Node::Const => -tru,
                Node::Input => {
                    let v = next_v;
                    next_v += 1;
                    v
                }
                Node::Latch => {
                    let latch = &raw_g.latches[li];
                    li += 1;
                    if f == 0 {
                        let v = next_v;
                        next_v += 1;
                        v
                    } else {
                        map_lit(&prev_frame, latch.next)
                    }
                }
                Node::And(a, b) => {
                    let v = next_v;
                    next_v += 1;
                    let (sa, sb) = (map_lit(&cur, a), map_lit(&cur, b));
                    sat.add_clause(&[-v, sa]);
                    sat.add_clause(&[-v, sb]);
                    sat.add_clause(&[v, -sa, -sb]);
                    v
                }
            };
        }
        if f == 0 {
            for cl in raw_inv {
                let sat_cl: Vec<informal_sat::Lit> = cl.iter().map(|&l| map_lit(&cur, l)).collect();
                sat.add_clause(&sat_cl);
            }
        }
        for &c in &raw_g.constraints {
            sat.add_clause(&[map_lit(&cur, c)]);
        }
        sat.add_clause(&[map_lit(&cur, h)]);
        prev_frame = cur;
    }
    match sat.solve(&[]) {
        Answer::Unsat => Ok(()),
        Answer::Unknown => Err("streak certificate check stopped".into()),
        Answer::Sat => Err("streak certificate failed: trajectory exists".into()),
    }
}

/// Prove that a single-shot persistence condition `h` cannot re-enter after
/// falling (`1 -> ... -> 0 -> ... -> 1`) and cannot stay high for more than a
/// bounded streak, independently certifying both halves.
pub(crate) fn try_prove_contiguous_streak(raw_g: &Aig, h: Lit, ctx: &RunContext) -> bool {
    let mut g_re = raw_g.clone();
    g_re.bads.clear();
    g_re.justice.clear();
    g_re.fairness.clear();
    let ever_h = g_re.latch(Init::Zero);
    let dropped = g_re.latch(Init::Zero);
    let next_ever = or(&mut g_re, ever_h, h);
    let fell = g_re.and(ever_h, neg(h));
    let next_dropped = or(&mut g_re, dropped, fell);
    g_re.set_next(ever_h, next_ever);
    g_re.set_next(dropped, next_dropped);
    let reenter = g_re.and(dropped, h);
    g_re.bads.push(reenter);

    let (simp, _, map, _) = informal_aig::preprocess::simplify_maps(&g_re);
    let mut raw_inv: Vec<certify::Clause> = Vec::new();
    if simp.bads.iter().all(|&b| b == FALSE) {
        if std::env::var_os("INFORMAL_NO_CERT").is_none() {
            let Ok(inv) = certify::lift(&g_re, &map, &simp, &[]) else {
                return false;
            };
            if certify::check(&g_re, &inv, &|| solver(ctx)).is_err() {
                return false;
            }
        }
    } else {
        let mut rctx = ctx.clone();
        let left = ctx.deadline.saturating_duration_since(Instant::now());
        rctx.deadline = Instant::now() + (left / 6).min(Duration::from_millis(600));

        let mut seed_cubes: Vec<ic3::Cube> =
            seed_raw_aig_from_hub(&g_re, &simp, &map, &rctx, Duration::from_millis(200));
        let cand_latches: Vec<(Lit, bool)> = simp
            .latches
            .iter()
            .rev()
            .filter_map(|l| match l.init {
                Init::Zero => Some((l.lit, false)),
                Init::One => Some((l.lit, true)),
                _ => None,
            })
            .take(16)
            .collect();
        let mut cands: Vec<ic3::Cube> = Vec::new();
        for &(lit, init_one) in &cand_latches {
            cands.push(vec![if init_one { neg(lit) } else { lit }]);
        }
        for i in 0..cand_latches.len() {
            for j in (i + 1)..cand_latches.len() {
                let (li, ii) = cand_latches[i];
                let (lj, ij) = cand_latches[j];
                for &a in &[li, neg(li)] {
                    let a_at_init = if a == li { ii } else { !ii };
                    for &b in &[lj, neg(lj)] {
                        let b_at_init = if b == lj { ij } else { !ij };
                        if !(a_at_init && b_at_init) {
                            let mut cube = if a < b { vec![a, b] } else { vec![b, a] };
                            cube.dedup();
                            cands.push(cube);
                        }
                    }
                }
            }
        }
        if !cands.is_empty() {
            if let Some(core) = invariant::houdini(&simp, cands, || solver(&rctx), &rctx) {
                seed_cubes.extend(core);
            }
        }

        let c_make = rctx.clone();
        let cfg = ic3::Config {
            houdini_every: 4,
            ..ic3::Config::default()
        };
        let Some(mut ic3) = ic3::Ic3::with_config(&simp, Box::new(move || solver(&c_make)), cfg)
        else {
            return false;
        };
        if !seed_cubes.is_empty() {
            ic3.assume_invariant(seed_cubes);
        }
        if ic3.check(&rctx) != Verdict::Safe {
            return false;
        }
        let Some(lemmas) = ic3.invariant() else {
            return false;
        };
        let Ok(inv) = certify::lift(&g_re, &map, &simp, &lemmas) else {
            return false;
        };
        if std::env::var_os("INFORMAL_NO_CERT").is_none()
            && certify::check(&g_re, &inv, &|| solver(ctx)).is_err()
        {
            return false;
        }
        let raw_vars: std::collections::HashSet<u32> =
            raw_g.latches.iter().map(|l| var(l.lit)).collect();
        let cand: Vec<certify::Clause> = inv
            .into_iter()
            .filter(|c| c.iter().all(|&l| raw_vars.contains(&var(l))))
            .collect();
        if !cand.is_empty() {
            let mut rg_only = raw_g.clone();
            rg_only.bads.clear();
            rg_only.justice.clear();
            rg_only.fairness.clear();
            if certify::check(&rg_only, &cand, &|| solver(ctx)).is_ok() {
                raw_inv = cand;
            }
        }
    }

    let mut streak_g = raw_g.clone();
    streak_g.bads.clear();
    streak_g.justice.clear();
    streak_g.fairness.clear();
    streak_g.constraints.push(h);

    if ctx.lemma_hub.is_some() {
        let (st_simp, _, st_map, _) = informal_aig::preprocess::simplify_maps(&streak_g);
        let hub_cubes =
            seed_raw_aig_from_hub(&streak_g, &st_simp, &st_map, ctx, Duration::from_millis(200));
        if !hub_cubes.is_empty() {
            if let Ok(lifted) = certify::lift(&streak_g, &st_map, &st_simp, &hub_cubes) {
                let mut rg_only = raw_g.clone();
                rg_only.bads.clear();
                rg_only.justice.clear();
                rg_only.fairness.clear();
                if certify::check(&rg_only, &lifted, &|| solver(ctx)).is_ok() {
                    raw_inv.extend(lifted);
                }
            }
        }
    }

    let mut sctx = ctx.clone();
    let left = ctx.deadline.saturating_duration_since(Instant::now());
    sctx.deadline = Instant::now() + (left / 2).max(Duration::from_millis(500));
    let mut u = Unroll::new(&streak_g, solver(&sctx), true);
    let mut next_check: usize = 0;
    let max_streak: usize = 16_384;
    for f in 0..=max_streak {
        if sctx.should_stop() {
            return false;
        }
        u.add_frame();
        if f == 0 {
            for cl in &raw_inv {
                let sat_cl: Vec<informal_sat::Lit> = cl.iter().map(|&l| u.lit(0, l)).collect();
                u.sat.add_clause(&sat_cl);
            }
        }
        if f == next_check || f == max_streak {
            ctx.report(Progress {
                engine: "informal-klive".into(),
                bound: Some(f as u32),
                note: format!("streak bound {f}"),
                output: None,
            });
            match u.sat.solve(&[]) {
                Answer::Unsat => {
                    if std::env::var_os("INFORMAL_NO_CERT").is_none()
                        && verify_no_streak_with_inv(raw_g, &raw_inv, h, f, ctx).is_err()
                    {
                        return false;
                    }
                    return true;
                }
                Answer::Unknown => return false,
                Answer::Sat => {}
            }
            next_check = if next_check < 15 {
                next_check * 2 + 3
            } else {
                (next_check * 2 + 1).min(max_streak)
            };
        }
    }
    false
}
