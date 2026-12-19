use informal_aig::{neg, var, Aig, Init};
use informal_engine::{RunContext, Verdict};
use informal_sat::{Mini, Sat};
use informal_swarm::{frontier_guided_search, solve_ic3_sim, Ic3SimConfig, RSimBank};
use std::time::Duration;

fn build_onehot_plus_free_counters() -> Aig {
    let mut g = Aig::new();
    let en = g.input();
    let inc = g.input();

    // One-hot FSM (s0, s1) where !(s0 & s1) and !(!s0 & !s1) are true invariants.
    let s0 = g.latch(Init::One);
    let s1 = g.latch(Init::Zero);
    g.names.insert(var(s0), "s0".into());
    g.names.insert(var(s1), "s1".into());
    let s0_n = g.ite(en, s1, s0);
    let s1_n = g.ite(en, s0, s1);
    g.set_next(s0, s0_n);
    g.set_next(s1, s1_n);

    // 4 free-toggling noise latches that break almost all pairwise candidate invariants.
    for i in 0..4 {
        let r = g.latch(Init::Zero);
        g.names.insert(var(r), format!("noise_{i}"));
        let flip = g.ite(inc, neg(r), r);
        let r_n = g.ite(en, flip, neg(r));
        g.set_next(r, r_n);
    }

    g.bads = vec![g.and(s0, s1)];
    g
}

#[test]
fn rsim_bank_prunes_false_candidates_and_proves_safe_invariant() {
    let g = build_onehot_plus_free_counters();
    let bank = RSimBank::populate(&g, 32, 32, 42);
    assert!(bank.total_states() > 0);
    assert_eq!(bank.bad_hit_depth, None);

    // Reachable state [s0] MUST intersect R_sim, while unreachable [s0, s1] MUST NOT!
    let s0 = g.latches[0].lit;
    let s1 = g.latches[1].lit;
    assert!(bank.intersects_cube(&[s0]));
    assert!(bank.intersects_cube(&[s1]));
    assert!(!bank.intersects_cube(&[s0, s1]));

    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(10));
    let out = solve_ic3_sim(&g, &Ic3SimConfig::default(), sat, &ctx);

    assert_eq!(out.verdict, Verdict::Safe);
    assert!(
        out.stats.rsim_pruned > out.stats.mined_candidates / 2,
        "R_sim should prune >50% of false mined candidates before SAT: {:?}",
        out.stats
    );
    assert!(out.stats.houdini_retained >= 1);

    // Frontier-guided search finds states hitting reachable frontier cube `[s1]`.
    let hit = frontier_guided_search(&g, &[vec![s1]], 16, 7);
    assert!(hit.is_some());
}
