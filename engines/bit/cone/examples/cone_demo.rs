//! Minimal standalone demonstration of `Cone-IC3` on a multi-target AIG.

use informal_aig::{neg, var, Aig, Init};
use informal_cone::{solve_multi_target, ConeConfig};
use informal_engine::RunContext;
use informal_sat::{Mini, Sat};
use std::time::Duration;

fn main() {
    let mut g = Aig::new();
    let en = g.input();
    let s0 = g.latch(Init::One);
    let s1 = g.latch(Init::Zero);
    g.names.insert(var(s0), "s0".into());
    g.names.insert(var(s1), "s1".into());
    let s0_next = g.ite(en, s1, s0);
    let s1_next = g.ite(en, s0, s1);
    g.set_next(s0, s0_next);
    g.set_next(s1, s1_next);

    let mutex_bad = g.and(s0, s1);
    let zero_bad = g.and(neg(s0), neg(s1));
    g.bads = vec![s1, mutex_bad, zero_bad];

    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(10));
    let out = solve_multi_target(&g, &ConeConfig::default(), sat, &ctx);
    println!(
        "clusters={} sim_retired={} shared_lemmas_reused={}",
        out.clusters.len(),
        out.sim_retired,
        out.shared_lemmas_reused
    );
    for r in &out.results {
        println!(
            "target[{}] (cluster {}): {:?}",
            r.target_idx, r.cluster_idx, r.outcome
        );
    }
}
