//! Bounded model checking (`informal-bmc`, `informal-bmc-10`, `informal-bmc-65`).

use crate::certify;
use crate::prep::{fold_on, prepare_ctx_fold, result, solver, unknown, Checked, FORMATS};
use crate::unroll::Unroll;
use crate::verify::{unsafe_certified, PreparedTrace};
use informal_aig::Aig;
use informal_engine::{
    Capabilities, Certificate, CheckRequest, Effort, Engine, EngineDomain, EngineKind,
    EngineResult, Progress, RunContext, Verdict,
};
use informal_sat::Answer;
use std::time::Instant;

pub use crate::multi_bmc::{
    check_multi_bad, check_multi_bad_model, replay_target, MultiBadHit, MultiBadOutcome,
};

/// Bounded model checking: is a bad state reachable in exactly k steps,
/// for k = 0, 1, 2, ...? Never proves. With `step` > 1 it unrolls `step`
/// frames per SAT call and asks for a bad state in any of them (rIC3's
/// `bmc --step N`): far fewer calls on deep bugs, and the depth reported
/// is the first bad frame of the model found, not always the shortest.
pub struct Bmc {
    /// Optional hard depth ceiling (overrides none; `CheckRequest::max_depth`
    /// is used when `None`).
    pub max_depth: Option<usize>,
    /// Number of frames unrolled per SAT query (`<= 1` checks one frame at a
    /// time; `> 1` checks a window of `step` frames per SAT call).
    pub step: usize,
}

impl Engine for Bmc {
    fn name(&self) -> &str {
        match self.step {
            0 | 1 => "informal-bmc",
            10 => "informal-bmc-10",
            65 => "informal-bmc-65",
            _ => "informal-bmc-n",
        }
    }
    fn capabilities(&self) -> Capabilities {
        Capabilities {
            formats: FORMATS.to_vec(),
            finds_bugs: true,
            liveness: true,
            domain: EngineDomain::BitLevel,
            kind: EngineKind::Bmc,
            min_effort: if self.step <= 1 {
                Effort::Low
            } else if self.step >= 32 {
                Effort::High
            } else {
                Effort::Standard
            },
            certifies: true,
            deep_step: self.step >= 32,
            ..Default::default()
        }
    }
    /// BMC grows with depth: shed first, deepest steps before shallow.
    fn shed_rank(&self) -> u32 {
        match self.step {
            0 | 1 => 3,
            2..=10 => 4,
            _ => 5,
        }
    }
    fn check(&self, req: &CheckRequest, ctx: &RunContext) -> anyhow::Result<EngineResult> {
        let t0 = Instant::now();
        let g = match prepare_ctx_fold(req, ctx, fold_on()) {
            Ok(g) => g,
            Err(e) => return Ok(result(self.name(), unknown(e), t0)),
        };
        let folded = g.folded.is_some();
        let step = self.step.max(1);
        let eff_max = self.max_depth.or_else(|| req.max_depth.map(|d| d as usize));
        let eff_fold_max = if folded {
            eff_max.map(|m| m / 2)
        } else {
            eff_max
        };
        let mut witness = None;
        let mut cert_trace = None;
        let mut folded_checked: Option<Checked> = None;
        let mut u = Unroll::new(&g, solver(ctx), false);
        let mut k = 0; // first frame not yet checked
        let v = loop {
            if ctx.should_stop() {
                break unknown(ctx.stop_reason());
            }
            if eff_fold_max.is_some_and(|m| k > m) {
                let reported = eff_max.unwrap_or_else(|| k - 1);
                break unknown(format!("bound {reported} reached"));
            }
            let mut last = k + step - 1;
            if let Some(m) = eff_fold_max {
                last = last.min(m);
            }
            // When folded with a positive even `max_depth = 2*q`, never query
            // boundary frame `q` (covering unfolded steps `2*q` and `2*q + 1`)
            // in the same SAT batch as earlier frames `k < q`: prove frames
            // `0..q` (unfolded steps `0..=2*q-1`) UNSAT first so a step `2*q+1`
            // bug cannot mask a genuine CEX at depth `< 2*q`.
            if folded && eff_max.is_some_and(|m| m > 0 && m % 2 == 0 && last == m / 2) && k < last {
                last -= 1;
            }
            // When unrolling multiple frames in one batch on a constrained
            // model, guard each frame's bad output by its prefix constraints
            // `pref_ok[f]` instead of asserting future-frame constraints up
            // front, so an unsatisfiable constraint at frame `f + 1` cannot
            // mask a genuine CEX at frame `f`.
            let guarded = last > k && !g.constraints.is_empty();
            let mut bads = Vec::new();
            let mut pref_ok = None;
            for f in k..=last {
                // A deep step adds many frames before its one SAT call; check
                // `should_stop` inside frame encoding too so large designs
                // abort cleanly at deadline.
                if u.add_frame_until(!guarded, &|| ctx.should_stop()).is_none() {
                    break;
                }
                let raw_bad = u.bad(f);
                if guarded {
                    let ck = u.constraints_lit(f);
                    let next_ok = match pref_ok {
                        None => ck,
                        Some(prev) => u.and_lit(prev, ck),
                    };
                    pref_ok = Some(next_ok);
                    bads.push(u.and_lit(next_ok, raw_bad));
                } else {
                    bads.push(raw_bad);
                }
            }
            if bads.len() < last + 1 - k || ctx.should_stop() {
                break unknown(ctx.stop_reason());
            }
            // One call: is any of frames k..=last bad?
            let assume = if let [b] = bads[..] {
                b
            } else {
                let a = u.new_var();
                let mut c = vec![-a];
                c.extend(&bads);
                u.sat.add_clause(&c);
                a
            };
            match u.sat.solve(&[assume]) {
                Answer::Sat => {
                    let d = (k..=last)
                        .zip(&bads)
                        .find(|(_, &b)| u.sat.value(b))
                        .map_or(last, |(f, _)| f);
                    // Never report a trace we cannot replay.
                    if let Err(e) = replay(&g, &u, d) {
                        break unknown(format!(
                            "internal error: counterexample does not replay: {e}"
                        ));
                    }
                    if folded {
                        // Unfold the clock-folded CEX back onto the original
                        // loaded model (trying `2*d` first, then `2*d + 1` if
                        // within `eff_max`) so reported depth, named witness,
                        // and `Certificate::Trace` are 100% sound on `orig`.
                        let orig = match informal_aig::load(&req.model) {
                            Ok(o) => o,
                            Err(e) => {
                                break unknown(format!("cannot reload the model: {e:#}"));
                            }
                        };
                        let exact_even_cap = eff_max.is_some_and(|m| m == 2 * d);
                        let candidates: &[usize] = if exact_even_cap {
                            &[2 * d]
                        } else {
                            &[2 * d, 2 * d + 1]
                        };
                        let mut unfolded = None;
                        let mut last_err = String::new();
                        for &d2 in candidates {
                            match certify::find_unsafe(&orig, d2, &|| solver(ctx), &|| {
                                ctx.should_stop()
                            }) {
                                Ok(tr) => {
                                    unfolded = Some((d2, tr));
                                    break;
                                }
                                Err(e) => last_err = e,
                            }
                        }
                        if let Some((d2, tr)) = unfolded {
                            witness = Some(format_named_witness(&orig, &tr.init, &tr.inputs));
                            let cert = Certificate::Trace {
                                init: informal_engine::certificate::bits(tr.init),
                                inputs: tr
                                    .inputs
                                    .into_iter()
                                    .map(informal_engine::certificate::bits)
                                    .collect(),
                            };
                            let verdict = Verdict::Unsafe {
                                depth: Some(d2 as u32),
                            };
                            folded_checked = Some(Checked::new(verdict.clone(), Some(cert)));
                            break verdict;
                        }
                        if exact_even_cap
                            && k == d
                            && last_err.starts_with("unsafe fails: no counterexample of depth")
                        {
                            break unknown(format!("bound {} reached", 2 * d));
                        }
                        if last_err.ends_with("check stopped") || ctx.should_stop() {
                            break unknown(ctx.stop_reason());
                        }
                        break unknown(format!("certificate {last_err}"));
                    }
                    witness = Some(named_witness(&g, &u, d));
                    cert_trace = Some(PreparedTrace::from_unroll(&g, &u, d));
                    break Verdict::Unsafe {
                        depth: Some(d as u32),
                    };
                }
                Answer::Unsat => {
                    for &b in &bads {
                        u.sat.add_clause(&[-b]);
                    }
                    if assume != bads[0] || bads.len() > 1 {
                        u.sat.add_clause(&[-assume]);
                    }
                    if let Some(ok) = pref_ok {
                        u.sat.add_clause(&[ok]);
                        if eff_max.is_none() && u.sat.solve(&[]) == Answer::Unsat {
                            let rep_bound = if folded { 2 * last + 1 } else { last };
                            break unknown(format!(
                                "constraints unsatisfiable by bound {rep_bound}"
                            ));
                        }
                    }
                }
                Answer::Unknown => break unknown(ctx.stop_reason()),
            }
            let rep_bound = if folded {
                let b = 2 * last + 1;
                eff_max.map_or(b, |m| b.min(m))
            } else {
                last
            };
            ctx.report(Progress {
                engine: self.name().into(),
                bound: Some(rep_bound as u32),
                note: String::new(),
                output: None,
            });
            k = last + 1;
        };
        let checked = match folded_checked {
            Some(c) => c,
            None => unsafe_certified(req, v, ctx, cert_trace.map(|t| (&*g, t))),
        };
        let mut r = result(self.name(), checked, t0);
        r.witness = witness;
        Ok(r)
    }
}

/// Format a counterexample trace (`init` latch values and per-frame `inputs`)
/// over `g` into the `informalw 1` named witness format, read by `informal-fpv`
/// to build a VCD on the original model.
///
/// Only named non-constant initial latches and named primary inputs are emitted.
pub fn format_named_witness(g: &Aig, init: &[bool], inputs: &[Vec<bool>]) -> String {
    let bit = |b: bool| if b { '1' } else { '0' };
    let d = inputs.len().saturating_sub(1);
    let mut s = format!("informalw 1\ndepth {d}\ninit");
    for (idx, l) in g.latches.iter().enumerate() {
        if matches!(l.init, informal_aig::Init::Zero | informal_aig::Init::One) {
            continue;
        }
        if let Some(name) = g.names.get(&informal_aig::var(l.lit)) {
            let v = init.get(idx).copied().unwrap_or(false);
            s += &format!(" {name}={}", bit(v));
        }
    }
    for (f, frame) in inputs.iter().enumerate() {
        s += &format!("\n@{f}");
        for (idx, &i) in g.inputs.iter().enumerate() {
            if let Some(name) = g.names.get(&informal_aig::var(i)) {
                let v = frame.get(idx).copied().unwrap_or(false);
                s += &format!(" {name}={}", bit(v));
            }
        }
    }
    s.push('\n');
    s
}

/// The solver's counterexample, frames `0..=d`, formatted in `informalw 1` by
/// signal name (see [`format_named_witness`]).
pub fn named_witness(g: &Aig, u: &Unroll, d: usize) -> String {
    let tr = PreparedTrace::from_unroll(g, u, d);
    format_named_witness(g, &tr.init, &tr.inputs)
}

/// Simulate `g` with the inputs (and free initial latch values) of the
/// solver's model, frames 0..=d: the constraints must hold in every frame
/// and some bad output in frame d. Checks the SAT encoding end to end.
pub fn replay(g: &Aig, u: &Unroll, d: usize) -> Result<(), String> {
    let n = g.nodes.len();
    let lv = |val: &[bool], l: informal_aig::Lit| {
        val[informal_aig::var(l) as usize] ^ informal_aig::is_neg(l)
    };
    let mut state: Vec<bool> = g
        .latches
        .iter()
        .map(|l| match l.init {
            informal_aig::Init::Zero => false,
            informal_aig::Init::One => true,
            _ => u.sat.value(u.lit(0, l.lit)),
        })
        .collect();
    let mut val = vec![false; n];
    for f in 0..=d {
        let mut li = 0;
        for v in 0..n {
            val[v] = match g.nodes[v] {
                informal_aig::Node::Const => false,
                informal_aig::Node::Input => u.sat.value(u.lit(f, 2 * v as u32)),
                informal_aig::Node::Latch => {
                    li += 1;
                    state[li - 1]
                }
                informal_aig::Node::And(a, b) => lv(&val, a) && lv(&val, b),
            };
        }
        if f == 0 {
            for l in &g.latches {
                if let informal_aig::Init::Expr(e) = l.init {
                    if lv(&val, l.lit) != lv(&val, e) {
                        return Err("initial value expression".into());
                    }
                }
            }
        }
        if let Some(c) = g.constraints.iter().position(|&c| !lv(&val, c)) {
            return Err(format!("constraint {c} fails at frame {f}"));
        }
        if f == d && !g.bads.iter().any(|&b| lv(&val, b)) {
            return Err(format!("no bad output at frame {d}"));
        }
        for (i, l) in g.latches.iter().enumerate() {
            state[i] = lv(&val, l.next);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prep::prepare_ctx_fold;
    use informal_engine::ModelFormat;
    use std::time::Duration;

    fn toggle_clock_counter(target: u32, fire_on_clk_high: bool) -> String {
        // Explicit free-running toggle clock `clk` (init 0, next !clk):
        //   step 0: clk=0, cnt=0
        //   step 1: clk=1, cnt=0 -> next cnt=1
        //   step 2: clk=0, cnt=1
        //   step 3: clk=1, cnt=1 -> next cnt=2
        //   ...
        //   step 2*target: clk=0, cnt=target
        //   step 2*target + 1: clk=1, cnt=target
        let bad_expr = if fire_on_clk_high {
            "20 and 2 19 7"
        } else {
            "20 and 2 19 -7"
        };
        format!(
            "\
1 sort bitvec 4
2 sort bitvec 1
3 zero 1
4 state 1 cnt
5 init 1 4 3
6 zero 2
7 state 2 clk
8 init 2 7 6
9 not 2 7
10 next 2 7 9
11 one 1
12 add 1 4 11
13 input 2 en
14 and 2 7 13
15 ite 1 14 12 4
16 next 1 4 15
17 constd 1 {target}
18 eq 2 4 17
19 and 2 18 18
{bad_expr}
21 bad 20
"
        )
    }

    #[test]
    fn folded_bmc_unfolds_even_and_odd_cex_depths_and_honors_even_max_depth() {
        let dir = std::env::temp_dir().join(format!("informal-bmc-fold-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();

        // 1. Even unfolded depth: cnt == 3 with clk == 0 happens at step 6.
        let p_even = dir.join("even_cex.btor2");
        std::fs::write(&p_even, toggle_clock_counter(3, false)).unwrap();
        let req_even =
            CheckRequest::new(p_even.clone(), ModelFormat::Btor2, Duration::from_secs(10));
        let ctx = RunContext::new(req_even.timeout);
        let prep_even = prepare_ctx_fold(&req_even, &ctx, true).unwrap();
        assert!(prep_even.folded.is_some(), "toggle clock model must fold");

        let bmc = Bmc {
            max_depth: None,
            step: 1,
        };
        let r_even = bmc.check(&req_even, &ctx).unwrap();
        assert_eq!(r_even.verdict, Verdict::Unsafe { depth: Some(6) });
        let w_even = r_even.witness.as_deref().expect("named witness expected");
        assert!(w_even.contains("depth 6\n"), "got witness:\n{w_even}");
        assert!(w_even.contains("\n@6"), "got witness:\n{w_even}");
        let orig_even = informal_aig::load(&p_even).unwrap();
        let Some(Certificate::Trace { init, inputs }) = r_even.certificate else {
            panic!("expected Certificate::Trace");
        };
        let tr = certify::Trace {
            init: init.bytes().map(|b| b == b'1').collect(),
            inputs: inputs
                .iter()
                .map(|row| row.bytes().map(|b| b == b'1').collect())
                .collect(),
        };
        certify::replay_unsafe(&orig_even, 6, &tr).expect("even unfolded trace must replay");

        // 2. Odd unfolded depth: cnt == 3 with clk == 1 happens at step 7.
        let p_odd = dir.join("odd_cex.btor2");
        std::fs::write(&p_odd, toggle_clock_counter(3, true)).unwrap();
        let req_odd = CheckRequest::new(p_odd.clone(), ModelFormat::Btor2, Duration::from_secs(10));
        let r_odd = bmc.check(&req_odd, &ctx).unwrap();
        assert_eq!(r_odd.verdict, Verdict::Unsafe { depth: Some(7) });
        let w_odd = r_odd.witness.as_deref().expect("named witness expected");
        assert!(w_odd.contains("depth 7\n"), "got witness:\n{w_odd}");
        assert!(w_odd.contains("\n@7"), "got witness:\n{w_odd}");
        let orig_odd = informal_aig::load(&p_odd).unwrap();
        let Some(Certificate::Trace { init, inputs }) = r_odd.certificate else {
            panic!("expected Certificate::Trace");
        };
        let tr_odd = certify::Trace {
            init: init.bytes().map(|b| b == b'1').collect(),
            inputs: inputs
                .iter()
                .map(|row| row.bytes().map(|b| b == b'1').collect())
                .collect(),
        };
        certify::replay_unsafe(&orig_odd, 7, &tr_odd).expect("odd unfolded trace must replay");

        // 3. Exact even max_depth = Some(6) must NOT overshoot to report the step-7 CEX,
        //    while still finding the step-6 CEX on `p_even`.
        let bmc_cap6 = Bmc {
            max_depth: Some(6),
            step: 1,
        };
        let r_cap6_odd = bmc_cap6.check(&req_odd, &ctx).unwrap();
        assert!(
            matches!(r_cap6_odd.verdict, Verdict::Unknown { ref reason } if reason.contains("bound 6")),
            "even max_depth=6 must not report depth-7 CEX: {r_cap6_odd:?}"
        );
        let r_cap6_even = bmc_cap6.check(&req_even, &ctx).unwrap();
        assert_eq!(r_cap6_even.verdict, Verdict::Unsafe { depth: Some(6) });

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn folded_stepped_bmc_with_even_max_depth_does_not_mask_earlier_cex() {
        // Toggle-clock counter (`clk` starts 0, toggles every step, `cnt` increments on `clk == 1`):
        //   step 0: clk=0, cnt=0   step 1: clk=1, cnt=0
        //   step 2: clk=0, cnt=1   step 3: clk=1, cnt=1
        //   step 4: clk=0, cnt=2   step 5: clk=1, cnt=2  <- input-gated bug when `en == 1`
        //   step 6: clk=0, cnt=3   <- safe!
        //   step 7: clk=1, cnt=3   <- unconditional bug!
        // With `step = 10` and even `max_depth = Some(6)`, folded frame 3 (steps 6..=7)
        // must NOT be batched with frames 0..=2, otherwise SAT can satisfy step 7 with
        // `en == 0` at step 5 and falsely conclude `"bound 6 reached"`.
        let btor = "\
1 sort bitvec 4
2 sort bitvec 1
3 zero 1
4 state 1 cnt
5 init 1 4 3
6 zero 2
7 state 2 clk
8 init 2 7 6
9 not 2 7
10 next 2 7 9
11 one 1
12 add 1 4 11
13 ite 1 7 12 4
14 next 1 4 13
15 input 2 en
16 constd 1 2
17 eq 2 4 16
18 and 2 17 7
19 and 2 18 15
20 constd 1 3
21 eq 2 4 20
22 and 2 21 7
23 or 2 19 22
24 bad 23
";
        let dir =
            std::env::temp_dir().join(format!("informal-bmc-fold-step-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("step5_vs_7.btor2");
        std::fs::write(&path, btor).unwrap();

        let req = CheckRequest::new(path.clone(), ModelFormat::Btor2, Duration::from_secs(10));
        let ctx = RunContext::new(req.timeout);
        let prep = prepare_ctx_fold(&req, &ctx, true).unwrap();
        assert!(prep.folded.is_some(), "toggle clock model must fold");

        let bmc_step10 = Bmc {
            max_depth: Some(6),
            step: 10,
        };
        let res = bmc_step10.check(&req, &ctx).unwrap();
        assert_eq!(
            res.verdict,
            Verdict::Unsafe { depth: Some(5) },
            "stepped folded BMC with max_depth=6 must find step-5 CEX, not bound 6: {res:?}"
        );
        let orig = informal_aig::load(&path).unwrap();
        let Some(Certificate::Trace { init, inputs }) = res.certificate else {
            panic!("expected Certificate::Trace");
        };
        let tr = certify::Trace {
            init: init.bytes().map(|b| b == b'1').collect(),
            inputs: inputs
                .iter()
                .map(|row| row.bytes().map(|b| b == b'1').collect())
                .collect(),
        };
        certify::replay_unsafe(&orig, 5, &tr).expect("unfolded step-5 trace must replay");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
