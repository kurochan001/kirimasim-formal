use informal_split::{solve_split_ic3, SplitConfig};

fn main() {
    let btor = "\
1 sort bitvec 32
2 sort bitvec 1
3 zero 1
4 one 1
5 state 1 wr_ptr
6 state 1 cnt
7 state 1 rd_ptr
8 state 2 empty_flag
9 init 1 5 3
10 init 1 6 3
11 init 1 7 3
12 one 2
13 init 2 8 12
14 input 2 push
15 input 2 pop
16 not 2 8
17 and 2 15 16 do_pop
18 ones 1
19 neq 2 6 18 p_not_full
20 and 2 14 19 do_push
21 ite 1 20 4 3
22 ite 1 17 4 3
23 add 1 5 21
24 add 1 7 22
25 next 1 5 23
26 next 1 7 24
27 add 1 6 21
28 sub 1 27 22
29 next 1 6 28
30 eq 2 5 7 p_ptr_eq
31 eq 2 6 3 p_cnt_zero
32 eq 2 6 4 p_cnt_one
33 and 2 17 32 becoming_empty
34 or 2 8 33 stay_or_empty
35 not 2 20
36 and 2 35 34 empty_next
37 next 2 8 36
38 xor 2 8 30 mismatch
39 bad 38
";
    let model = informal_ir::parse(btor).expect("parse 32-bit FIFO btor2");
    let res = solve_split_ic3(&model, &SplitConfig::default(), informal_sat::best)
        .expect("split-ic3 solve");
    println!("Verdict: {:?}", res.verdict);
    println!(
        "Concrete latches: {} -> Initial abstract latches: {}",
        res.report.concrete_latches, res.report.abstract_latches_initial
    );
    println!("Refinement rounds: {}", res.report.refinement_rounds);
    println!("Word invariants: {:?}", res.report.word_invariants);
    println!("Proved axioms ({}):", res.report.proved_axioms.len());
    for ax in &res.report.proved_axioms {
        println!("  - {ax}");
    }
    println!("Certified: {}", res.report.certified);
}
