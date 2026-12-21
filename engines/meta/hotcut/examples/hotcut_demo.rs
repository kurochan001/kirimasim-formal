use informal_aig::{var, Aig, Init};
use informal_engine::RunContext;
use informal_hotcut::{cluster_diverse_cex, prove_with_hotcut};
use std::time::Duration;

fn main() {
    // 1. HotCut helper synthesis demo on a 2-client arbiter.
    let mut g = Aig::new();
    let req0 = g.input();
    let req1 = g.input();
    let g0 = g.latch(Init::Zero);
    let g1 = g.latch(Init::Zero);
    g.names.insert(var(g0), "arb.grant_0".into());
    g.names.insert(var(g1), "arb.grant_1".into());
    let g0_next = g.and(req0, g1 ^ 1);
    let r1_only = g.and(req1, req0 ^ 1);
    let g1_next = g.and(r1_only, g0 ^ 1);
    g.set_next(g0, g0_next);
    g.set_next(g1, g1_next);
    let bad = g.and(g0, g1);
    g.bads.push(bad);

    let ctx = RunContext::new(Duration::from_secs(10));
    let proof = prove_with_hotcut(&g, &[vec![g0, g1]], 4, informal_sat::best, &ctx);
    println!("=== HotCut Helper CEGIS ===");
    println!(
        "Verdict: {:?} (certified={})",
        proof.verdict, proof.certified
    );
    for h in &proof.helpers {
        println!("  helper: {} (certified={})", h.description, h.certified);
    }

    // 2. Diverse CEX clustering demo on an under-constrained handshake block.
    let mut h = Aig::new();
    let valid = h.input();
    let ready = h.input();
    let data = h.input();
    h.names.insert(var(valid), "bus.valid".into());
    h.names.insert(var(ready), "bus.ready".into());
    h.names.insert(var(data), "bus.data".into());
    let err = h.latch(Init::Zero);
    let viol = h.and(valid, ready ^ 1);
    let err_next = h.or(err, viol);
    h.set_next(err, err_next);
    h.bads.push(err);

    let (cluster, _) = cluster_diverse_cex(&h, 4, 12, informal_sat::best).expect("cluster CEX");
    println!("\n=== Diverse CEX Clustering ===");
    println!(
        "Depth: {:?}, sampled {} distinct CEXs (auto_applied={})",
        cluster.cex_depth, cluster.sampled_cex, cluster.auto_applied
    );
    for p in &cluster.proposals {
        println!(
            "  proposal: assume({})  [{}/{} CEXs]",
            p.expression, p.support_count, p.total_cex
        );
    }
}
