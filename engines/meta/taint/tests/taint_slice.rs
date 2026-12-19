use informal_ir::parse;
use informal_taint::{build_full_two_copy, build_selective_two_copy, TaintSpec};
use std::collections::BTreeSet;

fn demo_model() -> informal_ir::Model {
    // 32-bit untainted counter (state 10) + 4-bit uninit X-source (state 20)
    // feeding 4-bit tainted pipe (state 21) and gated output (node 25).
    let btor = "\
1 sort bitvec 1
2 sort bitvec 4
3 sort bitvec 32
4 zero 3
5 one 3
6 zero 2
7 input 1 en
10 state 3 untainted_cnt_q
11 init 3 10 4
12 add 3 10 5
13 next 3 10 12
20 state 2 x_secret_q
21 state 2 pipe_q
22 init 2 21 6
23 ite 2 7 20 6
24 next 2 21 23
";
    parse(btor).expect("valid btor2")
}

#[test]
fn selective_two_copy_matches_full_two_copy_and_cuts_state_bits() {
    let model = demo_model();
    let spec = TaintSpec::from_uninitialized_states(&model);
    assert_eq!(spec.x_source_states, BTreeSet::from([20]));

    // 1. Observe untainted 32-bit counter (state 10): statically proven safe!
    let safe_slice = build_selective_two_copy(&model, &spec, &[10]).expect("slice");
    assert_eq!(safe_slice.statically_safe_observes, vec![10]);
    assert!(safe_slice.checked_observes.is_empty());
    assert_eq!(safe_slice.report.shared_states, 1);
    assert_eq!(safe_slice.report.tainted_states, 2);
    // 32 of 40 state bits shared -> 80% saved!
    assert!(safe_slice.report.shared_bit_fraction >= 0.79);

    // 2. Observe tainted pipe (state 21): both selective and full 2-copy find depth-1 CEX.
    let leak_slice = build_selective_two_copy(&model, &spec, &[21]).expect("slice");
    let leak_full = build_full_two_copy(&model, &spec, &[21]).expect("full");
    assert_eq!(leak_slice.checked_observes, vec![21]);

    let aig_slice = informal_aig::btor::from_btor2(&leak_slice.model).expect("aig slice");
    let aig_full = informal_aig::btor::from_btor2(&leak_full.model).expect("aig full");
    assert!(
        aig_slice.latches.len() < aig_full.latches.len(),
        "selective miter ({}) must have fewer latches than full 2-copy ({})",
        aig_slice.latches.len(),
        aig_full.latches.len()
    );

    let sat = || Box::new(informal_sat::Mini::default()) as Box<dyn informal_sat::Sat>;
    let trace_slice = informal_bmc::certify::find_unsafe(&aig_slice, 5, &sat, &|| false);
    let trace_full = informal_bmc::certify::find_unsafe(&aig_full, 5, &sat, &|| false);
    assert!(trace_slice.is_ok(), "selective miter must detect leak");
    assert!(trace_full.is_ok(), "full miter must detect leak");
    assert_eq!(
        trace_slice.unwrap().inputs.len(),
        trace_full.unwrap().inputs.len(),
        "selective and full 2-copy must agree on exact shortest leak depth"
    );
}
