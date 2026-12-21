use informal_pulse::{PulseAction, PulseController, PulsePolicy, PulseReason};

#[test]
fn suspends_ballooning_non_primary_before_projected_oom() {
    let mut pulse = PulseController::new(PulsePolicy {
        mem_budget_mb: Some(1_000.0),
        oom_horizon_secs: 10.0,
        trace_enabled: true,
        ..PulsePolicy::default()
    });
    pulse.register_active("informal-ic3-mt", 4, 0);
    pulse.register_active("informal-bmc-65", 1, 0);

    pulse.record_rss("informal-ic3-mt", 0, 200.0);
    pulse.record_rss("informal-bmc-65", 0, 300.0);
    // BMC grows +80 MB in 1 s -> projected +800 MB over 10 s -> breaches 1000 MB budget.
    pulse.record_rss("informal-bmc-65", 1_000, 380.0);

    let actions = pulse.tick(1_000, 8);
    assert_eq!(
        actions,
        vec![PulseAction::Suspend {
            engine: "informal-bmc-65".into(),
            reason: PulseReason::ProjectedOom,
        }]
    );
    assert_eq!(pulse.events().len(), 1);
    assert!(pulse.to_jsonl().contains("projected_oom"));
}

#[test]
fn retires_zero_progress_specialist_and_promotes_reserve_on_primary_stall() {
    let mut pulse = PulseController::new(PulsePolicy {
        mem_budget_mb: None,
        niche_probe_ms: 5_000,
        primary_stall_ms: 10_000,
        trace_enabled: true,
        ..PulsePolicy::default()
    });
    pulse.register_active("informal-ic3-mt", 4, 0);
    pulse.register_active("informal-bdd", 1, 0);
    pulse.register_reserve("informal-gla", 1);

    // At 5 s: BDD has made zero progress -> retired; IC3 still within stall window.
    let a1 = pulse.tick(5_000, 5);
    assert_eq!(
        a1,
        vec![PulseAction::Suspend {
            engine: "informal-bdd".into(),
            reason: PulseReason::NicheZeroProgress,
        }]
    );
    assert_eq!(pulse.active_slots(), 4);

    // At 10 s: IC3 has stalled for 10 s and 1 slot is free -> GLA promoted immediately.
    let a2 = pulse.tick(10_000, 5);
    assert_eq!(
        a2,
        vec![PulseAction::PromoteReserve {
            engine: "informal-gla".into(),
            reason: PulseReason::PrimaryStalled,
        }]
    );
    assert_eq!(pulse.active_slots(), 5);
}

#[test]
fn escalates_immediately_on_obligation_blowup() {
    let mut pulse = PulseController::new(PulsePolicy {
        mem_budget_mb: None,
        obligation_blowup: 1_000,
        ..PulsePolicy::default()
    });
    pulse.register_active("informal-ic3-mt", 4, 0);
    pulse.register_reserve("informal-imc", 1);

    pulse.record_progress("informal-ic3-mt", 2_000, Some(3), Some(1_500));
    let actions = pulse.tick(2_000, 6);
    assert_eq!(
        actions,
        vec![PulseAction::PromoteReserve {
            engine: "informal-imc".into(),
            reason: PulseReason::PrimaryObligationBlowup,
        }]
    );
}
