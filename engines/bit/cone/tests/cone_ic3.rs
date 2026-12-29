use informal_aig::{neg, var, Aig, Init};
use informal_cone::{cluster_targets, solve_multi_target, ConeConfig, TargetStatus};
use informal_engine::RunContext;
use informal_sat::{Mini, Sat};
use std::time::Duration;

fn build_multi_target_aig() -> Aig {
    let mut g = Aig::new();
    let en = g.input();
    g.names.insert(var(en), "en".into());

    // Cone A: s0 starts 1, s1 starts 0; when en=1 they swap -> s0 & s1 is unreachable.
    let s0 = g.latch(Init::One);
    let s1 = g.latch(Init::Zero);
    g.names.insert(var(s0), "s0".into());
    g.names.insert(var(s1), "s1".into());
    let s0_next = g.ite(en, s1, s0);
    let s1_next = g.ite(en, s0, s1);
    g.set_next(s0, s0_next);
    g.set_next(s1, s1_next);

    // Cone B (completely disjoint COI): b0 starts 0 and stays 0.
    let b0 = g.latch(Init::Zero);
    g.names.insert(var(b0), "b0".into());
    g.set_next(b0, b0);

    let both_high = g.and(s0, s1);
    let both_low = g.and(neg(s0), neg(s1));
    let both_high_gated = g.and(both_high, en);

    // 0: reachable (s1 becomes 1 after en=1)
    // 1: reachable (s0 is 1 at cycle 0)
    // 2: unreachable (s0 & s1)
    // 3: unreachable (!s0 & !s1)
    // 4: unreachable (s0 & s1 & en)
    // 5: unreachable in disjoint Cone B (b0)
    g.bads = vec![s1, s0, both_high, both_low, both_high_gated, b0];
    g
}

#[test]
fn cone_ic3_clusters_disjoint_cones_sim_retires_hits_and_proves_unr_targets() {
    let g = build_multi_target_aig();

    // Cone A (targets 0..=4) and Cone B (target 5) must cluster separately.
    let clusters = cluster_targets(&g, 0.7, 64);
    assert_eq!(
        clusters.len(),
        2,
        "expected 2 disjoint COI clusters: {clusters:?}"
    );
    assert_eq!(clusters[0].targets, vec![0, 1, 2, 3, 4]);
    assert_eq!(clusters[1].targets, vec![5]);

    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(15));
    let out = solve_multi_target(&g, &ConeConfig::default(), sat, &ctx);

    assert_eq!(out.results.len(), 6);
    assert_eq!(
        out.sim_retired, 2,
        "Phase-0 sim should retire both reachable covers"
    );
    assert!(
        out.shared_lemmas_reused > 0,
        "sibling UNR targets in Cone A should reuse proved inductive lemmas"
    );

    assert!(matches!(
        out.results[0].outcome,
        TargetStatus::Reachable { via_sim: true, .. }
    ));
    assert!(matches!(
        out.results[1].outcome,
        TargetStatus::Reachable {
            depth: 0,
            via_sim: true
        }
    ));
    for idx in [2, 3, 4, 5] {
        assert!(
            matches!(out.results[idx].outcome, TargetStatus::Unreachable { .. }),
            "target {idx} should be proved unreachable, got {:?}",
            out.results[idx].outcome
        );
    }
}
