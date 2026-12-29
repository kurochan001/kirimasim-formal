//! Standalone demonstration of `DiffRepair` across an RTL edit that renumbers latches.

use informal_aig::{var, Aig, Init};
use informal_bmc::ic3::Ic3;
use informal_engine::RunContext;
use informal_repair::{capture_from_aig, repair_invariant};
use informal_sat::{Mini, Sat};
use std::time::Duration;

fn main() {
    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(10));

    let mut rev1 = Aig::new();
    let en1 = rev1.input();
    let s0 = rev1.latch(Init::One);
    let s1 = rev1.latch(Init::Zero);
    rev1.names.insert(var(s0), "fsm.s0".into());
    rev1.names.insert(var(s1), "fsm.s1".into());
    let s0_n1 = rev1.ite(en1, s1, s0);
    let s1_n1 = rev1.ite(en1, s0, s1);
    rev1.set_next(s0, s0_n1);
    rev1.set_next(s1, s1_n1);
    rev1.bads = vec![rev1.and(s0, s1)];

    let mut ic3 = Ic3::new(&rev1, Box::new(sat)).unwrap();
    ic3.check(&ctx);
    let inv = capture_from_aig(
        "top",
        "a_mutex",
        Some("rev1".into()),
        &rev1,
        &ic3.invariant().unwrap(),
    );

    // Rev 2 inserts 2 new latches ahead of fsm.s0 / fsm.s1:
    let mut rev2 = Aig::new();
    let en2 = rev2.input();
    let p0 = rev2.latch(Init::Zero);
    let p1 = rev2.latch(Init::Zero);
    rev2.names.insert(var(p0), "new_pipe.p0".into());
    rev2.names.insert(var(p1), "new_pipe.p1".into());
    let s0_2 = rev2.latch(Init::One);
    let s1_2 = rev2.latch(Init::Zero);
    rev2.names.insert(var(s0_2), "fsm.s0".into());
    rev2.names.insert(var(s1_2), "fsm.s1".into());
    let s0_n2 = rev2.ite(en2, s1_2, s0_2);
    let s1_n2 = rev2.ite(en2, s0_2, s1_2);
    rev2.set_next(s0_2, s0_n2);
    rev2.set_next(s1_2, s1_n2);
    rev2.bads = vec![rev2.and(s0_2, s1_2)];

    let out = repair_invariant(&inv, &rev2, &sat, &ctx);
    println!("Repair stats: {:#?}", out.stats);
}
