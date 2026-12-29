use informal_engine::{CheckRequest, Engine, ModelFormat, RunContext};
use informal_kind::KInduction;
use std::time::Duration;

fn main() {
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
    let path = std::env::temp_dir().join("informal-kind-demo.btor2");
    std::fs::write(&path, btor).expect("write demo btor2");
    let req = CheckRequest::new(path, ModelFormat::Btor2, Duration::from_secs(15));
    let res = KInduction {
        max_depth: Some(12),
    }
    .check(&req, &RunContext::new(req.timeout))
    .expect("kind solve");
    println!(
        "kInd verdict: {:?} (cert={})",
        res.verdict,
        res.certificate.is_some()
    );
}
