//! Claessen–Sörensson `k`-Liveness & Stabilizing Streak engine (`informal-klive`).
//!
//! Biere–Schuppan liveness-to-safety (`informal_aig::l2s`) duplicates every
//! design latch into a shadow latch, forcing IC3 to unroll equality over wide
//! timers/dividers. `informal-klive` avoids shadow state copies completely:
//!
//! 1. **Certified One-Shot / Persistence Streak (`FG h`):** Single-shot SVA
//!    liveness monitors (`_sva_watch` / `_sva_picked`) and stabilizing Buchi
//!    conditions can never transition `1 -> ... -> 0 -> ... -> 1`. We check
//!    this 2-latch trap property (`dropped && h`) with IC3 and certify its
//!    inductive invariant via `certify::check`. Once certified, any infinite
//!    fair trace must satisfy `h` on *every* step from its first hit onwards,
//!    so proving that no `(K + 1)`-step constrained trajectory keeps `h` high
//!    (verified by an independent Tseitin SAT query) proves `Safe` without
//!    adding counter latches.
//! 2. **General Claessen–Sörensson `k`-Liveness (FMCAD 2012):** For general
//!    multi-condition or recurring Buchi properties (`1 -> 0 -> 1`), reduces
//!    persistence to pure safety via a `ceil(log2(k + 1))`-bit saturating
//!    counter (`bad = (cnt == k) && hit`) with round-robin fairness reduction,
//!    verifying every `Safe` invariant via `certify::check` and every `Unsafe`
//!    lasso via `l2s::check_lasso` + `certify::replay_unsafe`.

use crate::klive_aig::{build_klive_aig, try_prove_contiguous_streak};
use crate::lasso::{prove_raw_safety_bads, try_extract_counterexample};
use informal_aig::{Init, FALSE};
use informal_bmc::unroll::Unroll;
use informal_bmc::{
    certify, ic3, report_certificate, result, seed_raw_aig_from_hub, solver, unknown, Checked,
    FORMATS,
};
use informal_engine::{
    Capabilities, CheckRequest, Effort, Engine, EngineDomain, EngineKind, EngineResult, Progress,
    RunContext, Verdict,
};
use informal_sat::Answer;
use std::time::{Duration, Instant};

/// Claessen–Sörensson `k`-liveness and certified one-shot streak engine
/// (`informal-klive`).
pub struct KLive;

impl Engine for KLive {
    fn name(&self) -> &str {
        "informal-klive"
    }

    fn capabilities(&self) -> Capabilities {
        Capabilities {
            formats: FORMATS.to_vec(),
            proves: true,
            finds_bugs: true,
            liveness: true,
            domain: EngineDomain::BitLevel,
            kind: EngineKind::Liveness,
            min_effort: Effort::Low,
            // Emits `Certificate::Trace` on `Unsafe`, but `Safe` returns `certificate: None`.
            certifies: false,
            lemma_import: true,
            ..Default::default()
        }
    }

    fn check(&self, req: &CheckRequest, ctx: &RunContext) -> anyhow::Result<EngineResult> {
        let t0 = Instant::now();
        let raw_g = match informal_aig::load_raw(&req.model) {
            Ok(g) => g,
            Err(e) => return Ok(result(self.name(), unknown(format!("{e:#}")), t0)),
        };
        if raw_g.justice.is_empty() {
            return Ok(result(
                self.name(),
                unknown("model has no liveness property"),
                t0,
            ));
        }
        if raw_g
            .latches
            .iter()
            .any(|l| matches!(l.init, Init::Expr(_)))
        {
            return Ok(result(
                self.name(),
                unknown("latch inits that are not constants"),
                t0,
            ));
        }

        // Fast shallow check at `k = 0` first.
        {
            let g0 = build_klive_aig(&raw_g, 0);
            let mut bctx = ctx.clone();
            let left = ctx.deadline.saturating_duration_since(Instant::now());
            bctx.deadline = Instant::now() + (left / 10).min(Duration::from_millis(100));
            let mut u = Unroll::new(&g0, solver(&bctx), false);
            let mut bads = Vec::with_capacity(9);
            for f in 0..=8 {
                if bctx.should_stop() {
                    break;
                }
                u.add_frame();
                bads.push(u.bad(f));
            }
            if !bads.is_empty() {
                let assume = if let [b] = bads[..] {
                    b
                } else {
                    let a = u.new_var();
                    let mut c = vec![-a];
                    c.extend(&bads);
                    u.sat.add_clause(&c);
                    a
                };
                if u.sat.solve(&[assume]) == Answer::Sat {
                    if let Some(d) = (0..bads.len()).find(|&f| u.sat.value(bads[f])) {
                        let init_vals: Vec<bool> = g0
                            .latches
                            .iter()
                            .map(|l| u.sat.value(u.lit(0, l.lit)))
                            .collect();
                        let in_vals: Vec<Vec<bool>> = (0..=d)
                            .map(|f| {
                                g0.inputs
                                    .iter()
                                    .map(|&i| u.sat.value(u.lit(f, i)))
                                    .collect()
                            })
                            .collect();
                        if let Some((verdict, cert, witness)) =
                            try_extract_counterexample(req, &raw_g, &init_vals, &in_vals)
                        {
                            return Ok(EngineResult {
                                engine: self.name().into(),
                                verdict,
                                wall_ms: t0.elapsed().as_millis(),
                                witness,
                                certificate: cert,
                            });
                        }
                    }
                }
            }
        }

        // Prong 1: Certified One-Shot Contiguous Streak (`FG h`).
        if raw_g.fairness.is_empty() && raw_g.justice.iter().all(|j| j.len() == 1) {
            match prove_raw_safety_bads(req, &raw_g, ctx, t0, self.name()) {
                Some(Err(cex)) => return Ok(cex),
                Some(Ok(())) => {
                    let all_streaks_safe = raw_g
                        .justice
                        .iter()
                        .all(|j| try_prove_contiguous_streak(&raw_g, j[0], ctx));
                    if all_streaks_safe {
                        return Ok(result(self.name(), Checked::new(Verdict::Safe, None), t0));
                    }
                }
                None => {}
            }
        }

        // Prong 2: General Claessen–Sörensson `k`-Liveness over IC3.
        let mut k: u32 = 0;
        let mut round: u32 = 0;
        loop {
            if ctx.should_stop() {
                return Ok(result(self.name(), unknown(ctx.stop_reason()), t0));
            }
            ctx.report(Progress {
                engine: self.name().into(),
                bound: Some(k),
                note: format!("k-liveness k={k}"),
                output: None,
            });

            let klive_g = build_klive_aig(&raw_g, k);

            if k <= 63 {
                let bmc_max = (k as usize + 6).min(72);
                let mut bmc_ctx = ctx.clone();
                let left = ctx.deadline.saturating_duration_since(Instant::now());
                bmc_ctx.deadline = Instant::now() + (left / 10).min(Duration::from_millis(120));
                let mut u = Unroll::new(&klive_g, solver(&bmc_ctx), false);
                let mut hit_at = None;
                let mut bads = Vec::with_capacity(bmc_max + 1);
                for f in 0..=bmc_max {
                    if bmc_ctx.should_stop() {
                        break;
                    }
                    u.add_frame();
                    bads.push(u.bad(f));
                }
                if !bads.is_empty() {
                    let assume = if let [b] = bads[..] {
                        b
                    } else {
                        let a = u.new_var();
                        let mut c = vec![-a];
                        c.extend(&bads);
                        u.sat.add_clause(&c);
                        a
                    };
                    if u.sat.solve(&[assume]) == Answer::Sat {
                        hit_at = (0..bads.len())
                            .find(|&f| u.sat.value(bads[f]))
                            .or(Some(bads.len() - 1));
                    }
                }
                if let Some(d) = hit_at {
                    let init_vals: Vec<bool> = klive_g
                        .latches
                        .iter()
                        .map(|l| u.sat.value(u.lit(0, l.lit)))
                        .collect();
                    let in_vals: Vec<Vec<bool>> = (0..=d)
                        .map(|f| {
                            klive_g
                                .inputs
                                .iter()
                                .map(|&i| u.sat.value(u.lit(f, i)))
                                .collect()
                        })
                        .collect();
                    if let Some((verdict, cert, witness)) =
                        try_extract_counterexample(req, &raw_g, &init_vals, &in_vals)
                    {
                        return Ok(EngineResult {
                            engine: self.name().into(),
                            verdict,
                            wall_ms: t0.elapsed().as_millis(),
                            witness,
                            certificate: cert,
                        });
                    }
                    k = k.saturating_mul(8).saturating_add(7);
                    round += 1;
                    continue;
                }
            }

            let (simp, _, map, _) = informal_aig::preprocess::simplify_maps(&klive_g);
            if simp.bads.iter().all(|&b| b == FALSE) {
                let t_cert = Instant::now();
                let r = if std::env::var_os("INFORMAL_NO_CERT").is_some() {
                    Ok(())
                } else {
                    certify::lift(&klive_g, &map, &simp, &[])
                        .and_then(|inv| certify::check(&klive_g, &inv, &|| solver(ctx)))
                };
                let v = report_certificate(req, r, t_cert, ctx);
                return Ok(result(self.name(), Checked::new(v, None), t0));
            }

            let now = Instant::now();
            let mut slice = ctx.clone();
            if round < 8 {
                let base_ms = if matches!(req.effort, Effort::High | Effort::Max) {
                    600u64
                } else {
                    300u64
                };
                let cap = Duration::from_millis(base_ms.saturating_mul(1u64 << round.min(5)));
                slice.deadline = ctx.deadline.min(now + cap);
            }
            let c_make = slice.clone();
            let cfg = ic3::Config {
                houdini_every: 4,
                ..ic3::Config::default()
            };
            let Some(mut ic3) =
                ic3::Ic3::with_config(&simp, Box::new(move || solver(&c_make)), cfg)
            else {
                return Ok(result(
                    self.name(),
                    unknown("latch inits that are not constants"),
                    t0,
                ));
            };
            let hub_cubes =
                seed_raw_aig_from_hub(&klive_g, &simp, &map, &slice, Duration::from_millis(250));
            if !hub_cubes.is_empty() {
                ic3.assume_invariant(hub_cubes);
            }

            let v = ic3.check(&slice);
            match v {
                Verdict::Safe => {
                    let t_cert = Instant::now();
                    let r = if std::env::var_os("INFORMAL_NO_CERT").is_some() {
                        Ok(())
                    } else {
                        (|| {
                            let lemmas = ic3
                                .invariant()
                                .ok_or("missing: IC3 said safe without an invariant")?;
                            let inv = certify::lift(&klive_g, &map, &simp, &lemmas)?;
                            certify::check(&klive_g, &inv, &|| solver(ctx))
                        })()
                    };
                    let checked_v = report_certificate(req, r, t_cert, ctx);
                    return Ok(result(self.name(), Checked::new(checked_v, None), t0));
                }
                Verdict::Unsafe { depth: Some(d) } => {
                    let mut fctx = ctx.clone();
                    let fleft = ctx.deadline.saturating_duration_since(Instant::now());
                    fctx.deadline = Instant::now() + (fleft / 4).max(Duration::from_millis(200));
                    if let Ok(tr) =
                        certify::find_unsafe(&klive_g, d as usize, &|| solver(&fctx), &|| {
                            fctx.should_stop()
                        })
                    {
                        if let Some((verdict, cert, witness)) =
                            try_extract_counterexample(req, &raw_g, &tr.init, &tr.inputs)
                        {
                            return Ok(EngineResult {
                                engine: self.name().into(),
                                verdict,
                                wall_ms: t0.elapsed().as_millis(),
                                witness,
                                certificate: cert,
                            });
                        }
                    }
                }
                _ => {
                    if ctx.should_stop() {
                        return Ok(result(self.name(), unknown(ctx.stop_reason()), t0));
                    }
                }
            }

            if k >= (1 << 24) {
                return Ok(result(
                    self.name(),
                    unknown("k-liveness bound limit reached"),
                    t0,
                ));
            }
            k = k.saturating_mul(8).saturating_add(7);
            round += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use informal_engine::ModelFormat;

    fn run_btor2(tag: &str, text: &str) -> EngineResult {
        let dir = std::env::temp_dir().join(format!("informal-klive-{tag}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("m.btor2");
        std::fs::write(&path, text).unwrap();
        let req = CheckRequest::new(path, ModelFormat::Btor2, Duration::from_secs(30));
        KLive.check(&req, &RunContext::new(req.timeout)).unwrap()
    }

    #[test]
    fn klive_proves_bounded_streak_and_extracts_lassos() {
        if informal_sat::Cadical::signature().is_none() {
            return;
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests/models");
        let liv = std::fs::read_to_string(root.join("liveness.btor2")).unwrap();
        let r_bad = run_btor2("repo-liv", &liv);
        assert!(matches!(r_bad.verdict, Verdict::Unsafe { .. }), "{r_bad:?}");
        assert!(r_bad.certificate.is_some());
        assert!(r_bad.witness.is_some());

        let safe_btor = "\
1 sort bitvec 10
2 sort bitvec 1
3 zero 1
4 one 1
5 state 1 cnt
6 init 1 5 3
7 add 1 5 4
8 next 1 5 7
9 constd 1 400
10 ult 2 5 9
11 zero 2
12 input 2 pick
13 state 2 picked
14 init 2 13 11
15 state 2 watch
16 init 2 15 11
17 not 2 13
18 and 2 12 10
19 and 2 18 17
20 or 2 13 19
21 next 2 13 20
22 or 2 15 19
23 and 2 22 10
24 next 2 15 23
25 justice 1 15 j_pwm
";
        let r_safe = run_btor2("pwm-safe", safe_btor);
        assert_eq!(r_safe.verdict, Verdict::Safe);

        let both_btor = format!("{safe_btor}26 eq 2 5 4\n27 bad 26 b_step1\n");
        let r_both = run_btor2("both-unsafe", &both_btor);
        assert_eq!(r_both.verdict, Verdict::Unsafe { depth: Some(1) });

        let recurring_safe = "\
1 sort bitvec 1
2 zero 1
3 one 1
4 input 1 en
5 state 1 st
6 init 1 5 3
7 and 1 5 4
8 next 1 5 7
9 not 1 4
10 fair 9 f_drop
11 justice 1 7 j_both
";
        let r_rec = run_btor2("recurring-safe", recurring_safe);
        assert_eq!(r_rec.verdict, Verdict::Safe);
    }

    #[test]
    fn extracts_counterexamples_at_depth_above_64() {
        if informal_sat::Cadical::signature().is_none() {
            return;
        }
        // 7-bit counter with both a safety `bad` at depth 70 (`cnt == 70`) and
        // a trivially safe justice property (`0`): `prove_raw_safety_bads` (via
        // `lasso.rs`) and `KLive` must NOT drop the depth-70 CEX.
        let deep_bad = "\
1 sort bitvec 7
2 sort bitvec 1
3 zero 1
4 one 1
5 state 1 cnt
6 init 1 5 3
7 add 1 5 4
8 next 1 5 7
9 constd 1 70
10 eq 2 5 9
11 bad 10
12 zero 2
13 justice 1 12 j_never
";
        let r = run_btor2("deep-70", deep_bad);
        assert_eq!(r.verdict, Verdict::Unsafe { depth: Some(70) });
        assert!(r.certificate.is_some());
    }

    #[test]
    fn klive_clock_phase_round_robin_and_lemma_hub_seeding_safe_and_cex() {
        if informal_sat::Cadical::signature().is_none() {
            return;
        }
        // 1. Multi-clock `informal_clock_phase` (mod 4) with Safe recurring justice:
        //    `cnt` increments at phase==1 up to 8 then saturates; justice asks for
        //    `(cnt < 8) && (phase == 1)` infinitely often -> Safe.
        let phase_safe = "\
1 sort bitvec 2
2 sort bitvec 4
3 sort bitvec 1
4 zero 1
5 one 1
6 state 1 informal_clock_phase
7 init 1 6 4
8 add 1 6 5
9 next 1 6 8
10 eq 3 6 5
11 zero 2
12 one 2
13 constd 2 8
14 state 2 cnt
15 init 2 14 11
16 ult 3 14 13
17 and 3 10 16
18 add 2 14 12
19 ite 2 17 18 14
20 next 2 14 19
21 justice 1 17 j_phase_safe
";
        let r_ps = run_btor2("phase-safe", phase_safe);
        assert_eq!(r_ps.verdict, Verdict::Safe);

        // 2. Multi-clock `informal_clock_phase` (mod 4) with Counterexample where
        //    justice holds ONLY at phase == 1 (disjoint from phase == 0!):
        //    must still find a verified lasso (`verify_lasso` rotates to phase == 0).
        let phase_cex = "\
1 sort bitvec 2
2 sort bitvec 1
3 zero 1
4 one 1
5 state 1 informal_clock_phase
6 init 1 5 3
7 add 1 5 4
8 next 1 5 7
9 eq 2 5 4
10 justice 1 9 j_phase_cex
";
        let r_pc = run_btor2("phase-cex", phase_cex);
        assert!(
            matches!(r_pc.verdict, Verdict::Unsafe { .. }),
            "expected verified lasso on disjoint-phase liveness, got {r_pc:?}"
        );
        assert!(r_pc.certificate.is_some());
        assert!(r_pc.witness.is_some());

        // 3. LemmaHub seeding into KLive (and RLive): publish a true standing invariant
        //    `!bad_bit` (plus one bogus false clause that Houdini MUST reject!) and
        //    confirm `hub.stats().accepted >= 1` and `rejected >= 1`.
        let dir = std::env::temp_dir().join(format!("informal-klive-hub-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("hub_live.btor2");
        std::fs::write(&path, phase_safe).unwrap();
        let hub = std::sync::Arc::new(informal_engine::LemmaHub::new());
        let pub_id = hub.next_publisher_id();
        // True invariant: `!cnt[3] || !cnt[0]` (cnt <= 8, so bit 3 & bit 0 can never both be 1).
        hub.publish(informal_engine::SharedLemma {
            design_hash: 0,
            property_hash: 0,
            scope: informal_engine::LemmaScope::Standing,
            clause: vec![
                (informal_engine::LatchKey::symbol("cnt", 0), true),
                (informal_engine::LatchKey::symbol("cnt", 3), true),
            ],
            source: "test".into(),
            publisher_id: pub_id,
        });
        // False candidate: `!cnt[0]` (fails at cnt == 1 -> MUST be rejected by Houdini).
        hub.publish(informal_engine::SharedLemma {
            design_hash: 0,
            property_hash: 0,
            scope: informal_engine::LemmaScope::Standing,
            clause: vec![(informal_engine::LatchKey::symbol("cnt", 0), true)],
            source: "test".into(),
            publisher_id: pub_id,
        });
        let req = CheckRequest::new(path, ModelFormat::Btor2, Duration::from_secs(30));
        let mut ctx = RunContext::new(req.timeout);
        ctx.lemma_hub = Some(hub.clone());
        let r_hub = KLive.check(&req, &ctx).unwrap();
        assert_eq!(r_hub.verdict, Verdict::Safe);
        let st = hub.stats();
        assert!(st.accepted >= 1, "expected accepted standing lemma: {st:?}");
        assert!(st.rejected >= 1, "expected rejected bogus lemma: {st:?}");
        assert!(KLive.capabilities().lemma_import);
        assert!(crate::RLive.capabilities().lemma_import);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn klive_rejects_stalling_input_gated_clock_phase_and_finds_lasso() {
        if informal_sat::Cadical::signature().is_none() {
            return;
        }
        // Input-gated `informal_clock_phase`: can advance to 1 and stall forever when `en == 0`.
        // Justice asks for `phase == 1` infinitely often. `KLive` MUST reject `phase_zero`
        // round-robin and find the real lasso (NEVER false `Safe`).
        let stalling_phase = "\
1 sort bitvec 1
2 zero 1
3 input 1 en
4 state 1 informal_clock_phase
5 init 1 4 2
6 not 1 4
7 ite 1 3 6 4
8 next 1 4 7
9 justice 1 4 j_stall
";
        let r = run_btor2("stall-phase", stalling_phase);
        assert!(
            matches!(r.verdict, Verdict::Unsafe { .. }),
            "stalling input-gated clock_phase must yield Unsafe lasso, got {r:?}"
        );
        assert!(r.certificate.is_some());
    }
}
