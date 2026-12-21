//! Standalone demonstration of `PhaseFold` (symbolic phase splitting + period-3 folding).

use informal_aig::{Aig, Init, TRUE};
use informal_engine::RunContext;
use informal_phase::{solve_period_p, solve_phase_split, PhaseSplitConfig};
use informal_sat::{Mini, Sat};
use std::time::Duration;

fn main() {
    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(15));

    // 1. Symbolic phase split on a 3-cycle boot design.
    let mut g = Aig::new();
    let en = g.input();
    let b0 = g.latch(Init::Zero);
    let b1 = g.latch(Init::Zero);
    let done = g.latch(Init::Zero);
    g.set_next(b0, TRUE);
    g.set_next(b1, b0);
    let done_n = g.or(done, b1);
    g.set_next(done, done_n);
    let s0 = g.latch(Init::One);
    let s1 = g.latch(Init::Zero);
    let act = g.and(done, en);
    let s0_n = g.ite(act, s1, s0);
    let s1_n = g.ite(act, s0, s1);
    g.set_next(s0, s0_n);
    g.set_next(s1, s1_n);
    g.bads = vec![g.and(s0, s1)];

    let split_out = solve_phase_split(&g, &PhaseSplitConfig::default(), sat, &ctx);
    println!("Phase split: {:?} {:?}", split_out.verdict, split_out.stats);

    // 2. Period-3 phase ring folding.
    let mut ring = Aig::new();
    let p0 = ring.latch(Init::One);
    let p1 = ring.latch(Init::Zero);
    let p2 = ring.latch(Init::Zero);
    ring.set_next(p0, p2);
    ring.set_next(p1, p0);
    ring.set_next(p2, p1);
    let b01 = ring.and(p0, p1);
    let b12 = ring.and(p1, p2);
    ring.bads = vec![ring.or(b01, b12)];

    let fold_out = solve_period_p(&ring, 3, sat, &ctx);
    println!(
        "Period-3 fold: {:?} (clauses={})",
        fold_out.verdict, fold_out.invariant_clauses
    );
}
