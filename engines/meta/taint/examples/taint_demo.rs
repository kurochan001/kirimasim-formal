//! Standalone demonstration of `TaintSlice` state-bit savings on a mixed control/secret model.

use informal_ir::parse;
use informal_taint::{build_selective_two_copy, TaintSpec};

fn main() {
    let btor = "\
1 sort bitvec 1
2 sort bitvec 4
3 sort bitvec 64
4 zero 3
5 one 3
6 zero 2
7 input 1 en
10 state 3 untainted_timer_q
11 init 3 10 4
12 add 3 10 5
13 next 3 10 12
20 state 2 secret_key_q
21 state 2 leak_reg_q
22 init 2 21 6
23 ite 2 7 20 6
24 next 2 21 23
";
    let model = parse(btor).unwrap();
    let spec = TaintSpec::from_uninitialized_states(&model);
    let sliced = build_selective_two_copy(&model, &spec, &[10, 21]).unwrap();
    println!("Report: {:#?}", sliced.report);
    println!(
        "Statically safe observes: {:?}",
        sliced.statically_safe_observes
    );
    println!(
        "Dynamically checked observes: {:?}",
        sliced.checked_observes
    );
}
