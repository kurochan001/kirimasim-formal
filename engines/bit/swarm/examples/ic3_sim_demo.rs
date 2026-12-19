//! Standalone demonstration of `IC3-Sim` (`RSimBank` + 1-shot mined Houdini + IC3).

use informal_aig::{neg, Aig, Init};
use informal_engine::RunContext;
use informal_sat::{Mini, Sat};
use informal_swarm::{solve_ic3_sim, Ic3SimConfig};
use std::time::Duration;

fn main() {
    let mut g = Aig::new();
    let en = g.input();
    let s0 = g.latch(Init::One);
    let s1 = g.latch(Init::Zero);
    let s0_n = g.ite(en, s1, s0);
    let s1_n = g.ite(en, s0, s1);
    g.set_next(s0, s0_n);
    g.set_next(s1, s1_n);
    for _ in 0..6 {
        let r = g.latch(Init::Zero);
        let r_n = g.ite(en, neg(r), r);
        g.set_next(r, r_n);
    }
    g.bads = vec![g.and(s0, s1)];

    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(10));
    let out = solve_ic3_sim(&g, &Ic3SimConfig::default(), sat, &ctx);
    println!("Verdict: {:?}", out.verdict);
    println!("R_sim stats: {:#?}", out.stats);
}
