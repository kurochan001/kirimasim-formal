use informal_engine::{CheckRequest, Engine, ModelFormat, RunContext, Verdict};
use informal_kind::{KInduction, KindIc3};
use std::time::Duration;

#[test]
fn kind_and_kind_ic3_prove_bounded_counter_safe() {
    let btor = "\
1 sort bitvec 3
2 sort bitvec 1
3 zero 1
4 one 1
5 constd 1 5
6 state 1 cnt
7 init 1 6 3
8 eq 2 6 5
9 add 1 6 4
10 ite 1 8 3 9
11 next 1 6 10
12 constd 1 6
13 eq 2 6 12
14 bad 13
";
    let dir = std::env::temp_dir().join(format!("informal-kind-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("cnt.btor2");
    std::fs::write(&path, btor).unwrap();

    let req = CheckRequest::new(path, ModelFormat::Btor2, Duration::from_secs(15));
    let ctx = RunContext::new(req.timeout);

    let r1 = KInduction {
        max_depth: Some(10),
    }
    .check(&req, &ctx)
    .expect("kind check");
    assert_eq!(r1.verdict, Verdict::Safe);

    let r2 = KindIc3 { ic3_share: 0.5 }
        .check(&req, &ctx)
        .expect("kind-ic3 check");
    assert_eq!(r2.verdict, Verdict::Safe);
}
