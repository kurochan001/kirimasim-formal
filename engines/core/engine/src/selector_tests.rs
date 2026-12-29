use super::*;
use crate::{Capabilities, CheckRequest, EngineResult, ModelFormat, RunContext, Verdict};

struct Stub {
    name: &'static str,
    caps: Capabilities,
    rank: u32,
}

impl Engine for Stub {
    fn name(&self) -> &str {
        self.name
    }
    fn capabilities(&self) -> Capabilities {
        self.caps.clone()
    }
    fn shed_rank(&self) -> u32 {
        self.rank
    }
    fn check(&self, _req: &CheckRequest, _ctx: &RunContext) -> anyhow::Result<EngineResult> {
        Ok(EngineResult {
            engine: self.name.into(),
            verdict: Verdict::Unknown {
                reason: "stub".into(),
            },
            wall_ms: 0,
            witness: None,
            certificate: None,
        })
    }
}

fn stub(name: &'static str, caps: Capabilities) -> Arc<dyn Engine> {
    Arc::new(Stub {
        name,
        caps,
        rank: 1,
    })
}

fn stub_ranked(name: &'static str, caps: Capabilities, rank: u32) -> Arc<dyn Engine> {
    Arc::new(Stub { name, caps, rank })
}

fn fleet() -> Vec<Arc<dyn Engine>> {
    let bit_formats = vec![ModelFormat::Aiger, ModelFormat::Btor2];
    vec![
        stub(
            "bmc-1",
            Capabilities {
                formats: bit_formats.clone(),
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Bmc,
                min_effort: Effort::Low,
                certifies: true,
                ..Default::default()
            },
        ),
        stub(
            "bmc-65",
            Capabilities {
                formats: bit_formats.clone(),
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Bmc,
                min_effort: Effort::Standard,
                certifies: true,
                deep_step: true,
                ..Default::default()
            },
        ),
        stub(
            "kind",
            Capabilities {
                formats: bit_formats.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::KInduction,
                min_effort: Effort::Low,
                certifies: true,
                ..Default::default()
            },
        ),
        stub(
            "ic3-single",
            Capabilities {
                formats: bit_formats.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Ic3,
                min_effort: Effort::Low,
                certifies: true,
                ..Default::default()
            },
        ),
        stub(
            "ic3-mt",
            Capabilities {
                formats: bit_formats.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Ic3,
                min_effort: Effort::Standard,
                certifies: true,
                multi_worker: true,
                ..Default::default()
            },
        ),
        stub(
            "klive",
            Capabilities {
                formats: bit_formats.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Liveness,
                min_effort: Effort::Low,
                certifies: true,
                ..Default::default()
            },
        ),
        stub(
            "wbmc",
            Capabilities {
                formats: vec![ModelFormat::Btor2],
                finds_bugs: true,
                domain: EngineDomain::WordLevel,
                kind: EngineKind::Bmc,
                arrays: true,
                min_effort: Effort::Low,
                ..Default::default()
            },
        ),
        stub(
            "wkind",
            Capabilities {
                formats: vec![ModelFormat::Btor2],
                proves: true,
                finds_bugs: true,
                domain: EngineDomain::WordLevel,
                kind: EngineKind::KInduction,
                arrays: true,
                min_effort: Effort::Standard,
                ..Default::default()
            },
        ),
        stub(
            "bdd",
            Capabilities {
                formats: bit_formats,
                proves: true,
                finds_bugs: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Bdd,
                min_effort: Effort::Standard,
                max_state_bits: Some(200),
                certifies: true,
                ..Default::default()
            },
        ),
        stub(
            "heavy-signoff",
            Capabilities {
                formats: vec![ModelFormat::Btor2],
                proves: true,
                domain: EngineDomain::WordLevel,
                kind: EngineKind::Ic3,
                min_effort: Effort::High,
                ..Default::default()
            },
        ),
    ]
}

fn full_liveness_fleet() -> Vec<Arc<dyn Engine>> {
    let f = vec![ModelFormat::Aiger, ModelFormat::Btor2];
    vec![
        stub_ranked(
            "informal-klive",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Liveness,
                min_effort: Effort::Low,
                ..Default::default()
            },
            1,
        ),
        stub_ranked(
            "informal-rlive",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Liveness,
                min_effort: Effort::Standard,
                ..Default::default()
            },
            1,
        ),
        stub_ranked(
            "informal-bmc",
            Capabilities {
                formats: f.clone(),
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Bmc,
                min_effort: Effort::Low,
                ..Default::default()
            },
            3,
        ),
        stub_ranked(
            "informal-bmc-65",
            Capabilities {
                formats: f.clone(),
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Bmc,
                min_effort: Effort::Standard,
                deep_step: true,
                ..Default::default()
            },
            5,
        ),
        stub_ranked(
            "informal-ic3",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Ic3,
                min_effort: Effort::Low,
                ..Default::default()
            },
            2,
        ),
        stub_ranked(
            "informal-ic3-mt",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Ic3,
                min_effort: Effort::Standard,
                multi_worker: true,
                ..Default::default()
            },
            2,
        ),
        stub_ranked(
            "informal-ic3-inn",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Ic3,
                min_effort: Effort::High,
                ..Default::default()
            },
            2,
        ),
        stub_ranked(
            "informal-kind",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::KInduction,
                min_effort: Effort::Low,
                ..Default::default()
            },
            2,
        ),
        stub_ranked(
            "informal-car",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Car,
                min_effort: Effort::Standard,
                ..Default::default()
            },
            3,
        ),
        stub_ranked(
            "informal-imc",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Interpolation,
                min_effort: Effort::High,
                ..Default::default()
            },
            3,
        ),
        stub_ranked(
            "informal-bdd",
            Capabilities {
                formats: f.clone(),
                proves: true,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Bdd,
                min_effort: Effort::Standard,
                max_state_bits: Some(200),
                ..Default::default()
            },
            4,
        ),
        stub_ranked(
            "informal-swarm",
            Capabilities {
                formats: f,
                finds_bugs: true,
                liveness: true,
                domain: EngineDomain::BitLevel,
                kind: EngineKind::Swarm,
                min_effort: Effort::Standard,
                ..Default::default()
            },
            5,
        ),
    ]
}

fn names(es: &[Arc<dyn Engine>]) -> Vec<String> {
    es.iter().map(|e| e.name().to_string()).collect()
}

#[test]
fn routes_liveness_arrays_effort_state_caps_and_shedding_declaratively() {
    let f_all = fleet();
    let has = |list: &[String], name: &str| list.iter().any(|n| n == name);

    // 1. Liveness at Standard keeps all liveness-capable engines (drops wbmc/wkind/bdd/heavy).
    let live_f = Features {
        justice: 1,
        states: 2,
        state_bits: 4,
        ..Default::default()
    };
    let live_std = names(&select_for_features(
        &f_all,
        &live_f,
        false,
        Effort::Standard,
    ));
    assert!(has(&live_std, "klive"));
    assert!(has(&live_std, "ic3-mt"));
    assert!(!has(&live_std, "wbmc"));
    assert!(!has(&live_std, "bdd"));

    // Liveness at Low keeps only Low-effort liveness engines.
    let live_low = names(&select_for_features(&f_all, &live_f, false, Effort::Low));
    assert_eq!(live_low, vec!["bmc-1", "kind", "ic3-single", "klive"]);

    // 2. Arrays route exclusively to array-capable engines.
    let arr_f = Features {
        has_arrays: true,
        array_states: 1,
        states: 1,
        ..Default::default()
    };
    assert_eq!(
        names(&select_for_features(
            &f_all,
            &arr_f,
            false,
            Effort::Standard
        )),
        vec!["wbmc", "wkind"]
    );
    assert_eq!(
        names(&select_for_features(&f_all, &arr_f, false, Effort::Low)),
        vec!["wbmc"]
    );

    // 3. Effort::Low safety sweep drops heavy / Standard+ engines, keeps Low safety ones.
    let seq_big = Features {
        states: 10,
        state_bits: 300,
        ..Default::default()
    };
    assert_eq!(
        names(&select_for_features(&f_all, &seq_big, false, Effort::Low)),
        vec!["bmc-1", "kind", "ic3-single", "wbmc"]
    );

    // 4. max_state_bits drops bdd when state_bits > 200, keeps bdd when state_bits <= 200.
    let std_big = names(&select_for_features(
        &f_all,
        &seq_big,
        false,
        Effort::Standard,
    ));
    assert!(!has(&std_big, "bdd"));
    assert!(!has(&std_big, "heavy-signoff"));
    assert!(has(&std_big, "bmc-65"));
    assert!(has(&std_big, "ic3-mt"));
    assert!(!has(&std_big, "ic3-single"));

    let seq_med = Features {
        states: 4,
        state_bits: 64,
        ..Default::default()
    };
    let high_med = names(&select_for_features(&f_all, &seq_med, false, Effort::High));
    assert!(has(&high_med, "bdd"));
    assert!(has(&high_med, "heavy-signoff"));

    // 5. Tiny state or arith-heavy sheds deep_step BMC and redundant single-worker IC3.
    let tiny_f = Features {
        states: 2,
        state_bits: 8,
        ..Default::default()
    };
    let std_tiny = names(&select_for_features(
        &f_all,
        &tiny_f,
        false,
        Effort::Standard,
    ));
    assert!(!has(&std_tiny, "bmc-65"));
    assert!(!has(&std_tiny, "ic3-single"));
    assert!(has(&std_tiny, "ic3-mt"));
    assert!(has(&std_tiny, "bdd"));

    // 6. Purely combinational keeps lightweight BMC + k-induction, skips IC3/BDD/deep-step.
    let comb_f = Features {
        states: 0,
        state_bits: 0,
        ..Default::default()
    };
    assert_eq!(
        names(&select_for_features(
            &f_all,
            &comb_f,
            false,
            Effort::Standard
        )),
        vec!["bmc-1", "kind", "wbmc", "wkind"]
    );

    // 7. Explicit filter keeps every non-liveness-only engine regardless of caps/effort.
    let exp = names(&select_for_features(&f_all, &seq_big, true, Effort::Low));
    assert!(has(&exp, "bdd"));
    assert!(has(&exp, "heavy-signoff"));
    assert!(!has(&exp, "klive"));
}

#[test]
fn aiger_header_routes_safety_size_and_liveness() {
    let f_all = fleet();
    let has = |list: &[String], name: &str| list.iter().any(|n| n == name);

    // Large AIGER 1.9 safety model (500 latches > BDD cap 200).
    let big_aig = b"aig 1200 100 500 0 600 1 2\n";
    let feat = aiger_features(big_aig).unwrap();
    assert_eq!(feat.states, 500);
    assert_eq!(feat.state_bits, 500);
    assert_eq!(feat.bad, 1);
    assert_eq!(feat.constraints, 2);
    assert_eq!(feat.justice, 0);
    let sel_big = names(&select_for_aiger_bytes(
        &f_all,
        big_aig,
        false,
        Effort::Standard,
    ));
    assert!(!has(&sel_big, "bdd"));
    assert!(!has(&sel_big, "klive"));
    assert!(has(&sel_big, "ic3-mt"));
    assert!(!has(&sel_big, "ic3-single"));

    // Small AIGER 1.0 safety model (40 latches <= 200): keeps BDD.
    let small_aig = b"aag 90 10 40 1 40\n";
    let sel_small = names(&select_for_aiger_bytes(
        &f_all,
        small_aig,
        false,
        Effort::Standard,
    ));
    assert!(has(&sel_small, "bdd"));
    assert!(has(&sel_small, "ic3-mt"));

    // AIGER 1.9 liveness model (justice = 1): routes to liveness-capable engines.
    let live_aig = b"aig 50 5 12 0 33 0 0 1 1\n";
    let sel_live = names(&select_for_aiger_bytes(
        &f_all,
        live_aig,
        false,
        Effort::Standard,
    ));
    assert!(has(&sel_live, "klive"));
    assert!(!has(&sel_live, "bdd"));
}

#[test]
fn liveness_portfolio_stages_three_waves_with_slot_aware_ic3_and_elevated_shed_ranks() {
    let engs = full_liveness_fleet();
    let live_f = Features {
        justice: 1,
        states: 8,
        state_bits: 32,
        ..Default::default()
    };

    // High slot cap (>= 3): Wave 0 = native klive/rlive + light bmc, Wave 1 = ic3-mt, Wave 2 = fallbacks.
    let plan_wide = plan_for_features_with_slots(
        &engs,
        &live_f,
        false,
        Effort::Standard,
        Duration::from_secs(20),
        Some(4),
    );
    let w0: Vec<&str> = plan_wide
        .schedule
        .iter()
        .filter(|e| e.delay.is_zero())
        .map(|e| e.engine.name())
        .collect();
    assert_eq!(w0, vec!["informal-klive", "informal-rlive", "informal-bmc"]);

    let (w1_delay, w2_delay) = liveness_wave_delays(Duration::from_secs(20));
    assert!(w1_delay >= Duration::from_millis(1500));
    assert!(w2_delay > w1_delay);

    let w1: Vec<&str> = plan_wide
        .schedule
        .iter()
        .filter(|e| e.delay == w1_delay)
        .map(|e| e.engine.name())
        .collect();
    assert_eq!(w1, vec!["informal-ic3-mt"]);

    let w2: Vec<&str> = plan_wide
        .schedule
        .iter()
        .filter(|e| e.delay == w2_delay)
        .map(|e| e.engine.name())
        .collect();
    for expected in [
        "informal-kind",
        "informal-car",
        "informal-ic3-inn",
        "informal-imc",
        "informal-bdd",
        "informal-swarm",
    ] {
        assert!(
            w2.contains(&expected),
            "expected `{expected}` in Wave 2, got {w2:?}"
        );
    }
    assert!(
        !w2.contains(&"informal-ic3"),
        "redundant single-worker ic3 must not run alongside ic3-mt: {w2:?}"
    );

    // Effective shed rank: native klive/rlive (1) < Wave 1 ic3-mt (>= 4) < Wave 2 fallbacks (>= 6) <= heavy bdd/imc/swarm (>= 8).
    let eff_rank = |name: &str| -> u32 {
        let entry = plan_wide
            .schedule
            .iter()
            .find(|e| e.engine.name() == name)
            .unwrap_or_else(|| panic!("missing `{name}`"));
        entry
            .shed_rank_override
            .unwrap_or_else(|| entry.engine.shed_rank())
    };
    assert_eq!(eff_rank("informal-klive"), 1);
    assert_eq!(eff_rank("informal-rlive"), 1);
    assert!(eff_rank("informal-ic3-mt") >= 4);
    assert!(eff_rank("informal-kind") >= 6);
    assert!(eff_rank("informal-car") >= 6);
    assert!(eff_rank("informal-ic3-inn") >= 6);
    assert!(eff_rank("informal-bdd") >= 8);
    assert!(eff_rank("informal-imc") >= 8);
    assert!(eff_rank("informal-swarm") >= 8);

    // Constrained slot cap (<= 2): Wave 1 picks single-worker `informal-ic3` instead of `informal-ic3-mt`.
    let plan_narrow = plan_for_features_with_slots(
        &engs,
        &live_f,
        false,
        Effort::Standard,
        Duration::from_secs(20),
        Some(2),
    );
    let w1_narrow: Vec<&str> = plan_narrow
        .schedule
        .iter()
        .filter(|e| e.delay == w1_delay)
        .map(|e| e.engine.name())
        .collect();
    assert_eq!(w1_narrow, vec!["informal-ic3"]);
    assert!(
        !plan_narrow
            .schedule
            .iter()
            .any(|e| e.engine.name() == "informal-ic3-mt"),
        "ic3-mt must be omitted when slot_cap <= 2"
    );
}
