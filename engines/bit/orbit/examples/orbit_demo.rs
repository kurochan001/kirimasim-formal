//! Standalone demonstration of `Orbit-IC3` on a 16-slot symmetric replicated design.

use informal_aig::{var, Aig, Init};
use informal_engine::RunContext;
use informal_orbit::{solve_orbit, OrbitConfig};
use informal_sat::{Mini, Sat};
use std::time::Duration;

fn main() {
    let mut g = Aig::new();
    for i in 0..16 {
        let en = g.input();
        g.names.insert(var(en), format!("rob.slot[{i}].en"));
        let a = g.latch(Init::One);
        let b = g.latch(Init::Zero);
        g.names.insert(var(a), format!("rob.slot[{i}].a"));
        g.names.insert(var(b), format!("rob.slot[{i}].b"));
        let a_n = g.ite(en, b, a);
        let b_n = g.ite(en, a, b);
        g.set_next(a, a_n);
        g.set_next(b, b_n);
        let bad = g.and(a, b);
        g.bads.push(bad);
    }

    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(15));
    let out = solve_orbit(&g, &OrbitConfig::default(), sat, &ctx);
    println!("Verdict: {:?}", out.verdict);
    println!("Stats: {:#?}", out.stats);
}
