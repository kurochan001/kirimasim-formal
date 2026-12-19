use informal_aig::{var, Aig, Init};
use informal_cone::{ConeConfig, TargetStatus};
use informal_engine::{RunContext, Verdict};
use informal_repair::capture_from_aig;
use informal_session::nextgen::{
    cluster_env_assumes, hotcut_helpers, repair_session_invariant, slice_taint_cone,
    solve_unr_multi_target, try_polysec_equiv,
};
use informal_taint::TaintSpec;
use std::collections::BTreeSet;
use std::time::Duration;

#[test]
fn session_polysec_taint_cone_repair_and_hotcut_bridges_work_end_to_end() {
    // 1. PolySEC fast-path on a 64-bit fused MAC LEC miter.
    let mac64 = "\
1 sort bitvec 64
2 sort bitvec 1
3 input 1 a
4 input 1 b
5 input 1 c
6 add 1 3 4
7 mul 1 6 5 spec
8 mul 1 3 5
9 mul 1 4 5
10 add 1 8 9 impl
11 neq 2 7 10
12 bad 11
";
    assert_eq!(try_polysec_equiv(mac64), Some(true));

    // 2. TaintSlice on a word-level Btor2 design with 1 secret source and 3 clean registers.
    let taint_btor = "\
1 sort bitvec 1
2 zero 1
3 input 1 secret_in
4 input 1 pub_in
5 state 1 s_tainted
6 state 1 s_clean_0
7 state 1 s_clean_1
8 state 1 s_clean_2
9 init 1 5 2
10 init 1 6 2
11 init 1 7 2
12 init 1 8 2
13 next 1 5 3
14 next 1 6 4
15 next 1 7 6
16 next 1 8 7
17 bad 8
";
    let taint_model = informal_ir::parse(taint_btor).expect("parse taint btor2");
    let spec = TaintSpec {
        x_source_states: BTreeSet::new(),
        secret_ids: BTreeSet::from([3]),
    };
    let sliced = slice_taint_cone(&taint_model, &spec, &[8]).expect("taint slice");
    assert_eq!(sliced.report.total_states, 4);
    assert_eq!(sliced.report.tainted_states, 1);

    // 3. Cone-IC3 multi-target reachability (1 unreachable + 1 reachable).
    let mut cg = Aig::new();
    let inc = cg.input();
    let a = cg.latch(Init::Zero);
    let b = cg.latch(Init::Zero);
    let a_n = cg.and(inc, b ^ 1);
    let b_n = cg.and(inc ^ 1, a ^ 1);
    cg.set_next(a, a_n);
    cg.set_next(b, b_n);
    let unreach = cg.and(a, b);
    cg.bads.push(unreach);
    cg.bads.push(a);
    let ctx = RunContext::new(Duration::from_secs(10));
    let cone_out = solve_unr_multi_target(&cg, &ConeConfig::default(), &ctx);
    assert!(matches!(
        cone_out.results[0].outcome,
        TargetStatus::Unreachable { .. }
    ));
    assert!(matches!(
        cone_out.results[1].outcome,
        TargetStatus::Reachable { .. }
    ));

    // 4. DiffRepair across a latch addition + HotCut helper synthesis.
    let mut old_g = Aig::new();
    let r0 = old_g.input();
    let r1 = old_g.input();
    let g0 = old_g.latch(Init::Zero);
    let g1 = old_g.latch(Init::Zero);
    old_g.names.insert(var(g0), "arb.g0".into());
    old_g.names.insert(var(g1), "arb.g1".into());
    let g0n = old_g.and(r0, g1 ^ 1);
    let r1o = old_g.and(r1, r0 ^ 1);
    let g1n = old_g.and(r1o, g0 ^ 1);
    old_g.set_next(g0, g0n);
    old_g.set_next(g1, g1n);
    let bad = old_g.and(g0, g1);
    old_g.bads.push(bad);

    let hc = hotcut_helpers(&old_g, &[vec![g0, g1]], 2, &ctx);
    assert_eq!(hc.verdict, Verdict::Safe);
    assert!(hc.certified);

    let sv_inv = capture_from_aig("arb", "mutex", None, &old_g, &[vec![g0, g1]]);
    let mut new_g = old_g.clone();
    let extra = new_g.latch(Init::Zero);
    new_g.names.insert(var(extra), "arb.dbg".into());
    new_g.set_next(extra, r0);
    let rep = repair_session_invariant(&sv_inv, &new_g, &ctx);
    assert!(!rep.retained_cubes.is_empty());
    assert_eq!(rep.stats.retained_inductive, 1);

    // 5. HotCut diverse CEX clustering for advisory missing assumes.
    let mut hg = Aig::new();
    let v = hg.input();
    let r = hg.input();
    hg.names.insert(var(v), "valid".into());
    hg.names.insert(var(r), "ready".into());
    let err = hg.latch(Init::Zero);
    let viol = hg.and(v, r ^ 1);
    let err_n = hg.or(err, viol);
    hg.set_next(err, err_n);
    hg.bads.push(err);
    let report = cluster_env_assumes(&hg, 3, 8).expect("cluster assumes");
    assert!(!report.auto_applied);
    assert!(report
        .proposals
        .iter()
        .any(|p| p.expression == "!(valid && !ready)"));
}
