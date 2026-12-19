//! Phase-0 64-lane bit-parallel simulation sweep across all targets in a cluster.

use informal_aig::{is_neg, var, Aig, Init, Lit, Node};
use std::collections::HashMap;

/// Deterministic xorshift64* PRNG (zero external crate dependencies).
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
}

#[inline]
fn eval_lit(vals: &[u64], lit: Lit) -> u64 {
    let v = vals[var(lit) as usize];
    if is_neg(lit) {
        !v
    } else {
        v
    }
}

/// Simulate 64 randomized lanes in parallel for up to `cycles` steps on `g`,
/// returning a map `target_idx -> earliest_hit_depth` for every target in `targets`
/// observed reachable along a constraint-respecting trace.
pub fn sim_sweep_cluster(
    g: &Aig,
    targets: &[usize],
    cycles: usize,
    seed: u64,
) -> HashMap<usize, usize> {
    let mut hits: HashMap<usize, usize> = HashMap::new();
    if targets.is_empty() || cycles == 0 {
        return hits;
    }
    // Skip simulation if any latch has an arbitrary Init::Expr (handled cleanly by SAT/IC3).
    if g.latches.iter().any(|l| matches!(l.init, Init::Expr(_))) {
        return hits;
    }

    let mut rng = Rng::new(seed);
    let mut vals = vec![0u64; g.nodes.len()];
    let mut latch_vals: Vec<u64> = g
        .latches
        .iter()
        .map(|l| match l.init {
            Init::Zero => 0u64,
            Init::One => !0u64,
            Init::Free => rng.next_u64(),
            Init::Expr(_) => 0u64,
        })
        .collect();

    // Bitmask of lanes that have respected every invariant constraint up to the current cycle.
    let mut live_lanes: u64 = !0u64;
    let mut open: Vec<usize> = targets.to_vec();

    for depth in 0..cycles {
        if open.is_empty() || live_lanes == 0 {
            break;
        }
        vals[0] = 0;
        for &inp in &g.inputs {
            vals[var(inp) as usize] = rng.next_u64();
        }
        for (li, l) in g.latches.iter().enumerate() {
            vals[var(l.lit) as usize] = latch_vals[li];
        }
        for (vi, node) in g.nodes.iter().enumerate() {
            if let Node::And(a, b) = *node {
                vals[vi] = eval_lit(&vals, a) & eval_lit(&vals, b);
            }
        }
        for &c in &g.constraints {
            live_lanes &= eval_lit(&vals, c);
        }
        if live_lanes == 0 {
            break;
        }

        open.retain(|&tid| {
            let fired = eval_lit(&vals, g.bads[tid]) & live_lanes;
            if fired != 0 {
                hits.insert(tid, depth);
                false
            } else {
                true
            }
        });

        for (li, l) in g.latches.iter().enumerate() {
            latch_vals[li] = eval_lit(&vals, l.next);
        }
    }

    hits
}
