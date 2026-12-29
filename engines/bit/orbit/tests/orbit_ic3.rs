use informal_aig::{var, Aig, Init};
use informal_engine::{RunContext, Verdict};
use informal_orbit::{solve_orbit, OrbitConfig};
use informal_sat::{Mini, Sat};
use std::time::Duration;

/// Build an N-slot symmetric replicated design where each slot `i` has a 2-bit
/// one-hot pair `(slot[i].a, slot[i].b)` toggled by its own input `slot[i].en`
/// and bad output `slot[i].a & slot[i].b`.
/// When `break_slot0` is true, slot 0 gets a distinct behavior (asymmetric bug/perturbation).
fn build_replicated_slots(n: usize, break_slot0: bool) -> Aig {
    let mut g = Aig::new();
    for i in 0..n {
        let en = g.input();
        g.names.insert(var(en), format!("rob.slot[{i}].en"));

        let a_init = if break_slot0 && i == 0 {
            Init::Zero
        } else {
            Init::One
        };
        let a = g.latch(a_init);
        let b = g.latch(Init::Zero);
        g.names.insert(var(a), format!("rob.slot[{i}].a"));
        g.names.insert(var(b), format!("rob.slot[{i}].b"));

        let a_next = g.ite(en, b, a);
        let b_next = g.ite(en, a, b);
        g.set_next(a, a_next);
        g.set_next(b, b_next);

        let bad_i = g.and(a, b);
        g.bads.push(bad_i);
    }
    g
}

#[test]
fn orbit_ic3_verifies_symmetry_and_closes_8_slots_from_single_slot_orbit() {
    let g = build_replicated_slots(8, false);
    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(15));

    let out = solve_orbit(&g, &OrbitConfig::default(), sat, &ctx);
    assert_eq!(out.verdict, Verdict::Safe);
    assert_eq!(
        out.stats.verified_generators, 2,
        "both cyclic rotation and swap(0,1) must pass exact SAT automorphism verification"
    );
    assert_eq!(out.stats.rejected_generators, 0);
    assert_eq!(
        out.stats.seed_cubes, 1,
        "representative slot 0 needs only 1 clause"
    );
    assert_eq!(
        out.stats.projected_seed_cubes, 8,
        "orbit projection must expand 1 clause into all 8 slots immediately"
    );
    assert_eq!(out.stats.final_invariant_clauses, 8);
}

#[test]
fn orbit_ic3_rejects_broken_asymmetric_generators_and_stays_sound() {
    let g = build_replicated_slots(4, true);
    let sat = || Box::new(Mini::default()) as Box<dyn Sat>;
    let ctx = RunContext::new(Duration::from_secs(15));

    let out = solve_orbit(&g, &OrbitConfig::default(), sat, &ctx);
    assert_eq!(out.verdict, Verdict::Safe);
    assert_eq!(
        out.stats.verified_generators, 0,
        "asymmetric slot 0 must cause both rot and swap(0,1) to fail exactness verification"
    );
    assert_eq!(out.stats.rejected_generators, 2);
}
