use informal_aig::{neg, var, Aig, Init};
use informal_bmc::certify;
use informal_bmc::ic3::Ic3;
use informal_engine::{RunContext, Verdict};
use informal_repair::{capture_from_aig, repair_invariant, SvInvariant};
use informal_sat::{Mini, Sat};
use std::time::Duration;

/// Revision 1: one-hot FSM `(s0, s1)` + sibling latch `aux` stuck at 0.
fn build_rev1() -> Aig {
    let mut g = Aig::new();
    let en = g.input();
    g.names.insert(var(en), "top.en".into());

    let s0 = g.latch(Init::One);
    let s1 = g.latch(Init::Zero);
    let aux = g.latch(Init::Zero);
    g.names.insert(var(s0), "top.fsm.s0".into());
    g.names.insert(var(s1), "top.fsm.s1".into());
    g.names.insert(var(aux), "top.sibling.aux".into());

    let s0_n = g.ite(en, s1, s0);
    let s1_n = g.ite(en, s0, s1);
    g.set_next(s0, s0_n);
    g.set_next(s1, s1_n);
    g.set_next(aux, aux);

    let both_high = g.and(s0, s1);
    g.bads = vec![both_high];
    g
}

/// Revision 2:
/// - 4 brand-new unrelated debug flops inserted BEFORE `s0`/`s1` (shifting ALL latch IDs!),
/// - `top.sibling.aux` is now driven by `en` (so `!aux` is NO LONGER inductive!),
/// - `top.fsm.s0`/`s1` remain one-hot.
fn build_rev2() -> Aig {
    let mut g = Aig::new();
    let en = g.input();
    g.names.insert(var(en), "top.en".into());

    for i in 0..4 {
        let dbg = g.latch(Init::Zero);
        g.names.insert(var(dbg), format!("top.dbg.reg_{i}"));
        let dbg_n = g.ite(en, neg(dbg), dbg);
        g.set_next(dbg, dbg_n);
    }

    let s0 = g.latch(Init::One);
    let s1 = g.latch(Init::Zero);
    let aux = g.latch(Init::Zero);
    g.names.insert(var(s0), "top.fsm.s0".into());
    g.names.insert(var(s1), "top.fsm.s1".into());
    g.names.insert(var(aux), "top.sibling.aux".into());

    let s0_n = g.ite(en, s1, s0);
    let s1_n = g.ite(en, s0, s1);
    g.set_next(s0, s0_n);
    g.set_next(s1, s1_n);
    g.set_next(aux, en); // Breaks old invariant `!top.sibling.aux`!

    let both_high = g.and(s0, s1);
    g.bads = vec![both_high];
    g
}

#[test]
fn diff_repair_survives_latch_renumbering_and_filters_broken_sibling_clauses() {
    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(10));

    // 1. Prove Rev 1 and capture path-keyed invariant + extra sibling cube `[aux]` (!aux).
    let rev1 = build_rev1();
    let mut ic3 = Ic3::new(&rev1, Box::new(sat)).expect("ic3 rev1");
    assert_eq!(ic3.check(&ctx), Verdict::Safe);
    let mut cubes = ic3.invariant().expect("invariant rev1");
    cubes.push(vec![rev1.latches[2].lit]);

    let captured = capture_from_aig("top", "a_onehot", Some("rev1".into()), &rev1, &cubes);
    let json = captured.to_json_pretty().expect("json");
    let reloaded = SvInvariant::from_json(&json).expect("reload");
    assert_eq!(reloaded.unnamed_skipped, 0);
    assert!(reloaded.cubes.len() >= 2);

    // 2. Repair onto Rev 2 (completely shifted latch IDs + broken sibling latch).
    let rev2 = build_rev2();
    let repaired = repair_invariant(&reloaded, &rev2, &sat, &ctx);

    assert_eq!(repaired.stats.dropped_missing_signal, 0);
    assert!(
        repaired.stats.retained_inductive < repaired.stats.total_stored,
        "broken sibling clause must be dropped by Houdini"
    );
    assert!(
        repaired.stats.retained_inductive >= 1,
        "valid one-hot invariant must survive across shifted latch IDs"
    );
    assert!(
        repaired.stats.closed_immediately,
        "repaired invariant should immediately certify Rev 2 via TCB check"
    );

    // 3. Double-check TCB certification directly on Rev 2.
    let clauses: Vec<certify::Clause> = repaired
        .retained_cubes
        .iter()
        .map(|c| c.iter().map(|&l| neg(l)).collect())
        .collect();
    assert!(certify::check(&rev2, &clauses, &sat).is_ok());
}
