# `Swarm` & `IC3-Sim` (`informal-swarm`)

**Paper Names:** `Swarm`, `IC3-Sim` · **CLI / Bench IDs:** `swarm`, `ic3-sim` · **Crate:** `informal-swarm` · **Spec:** [RFC-005](../../../docs/rfcs/RFC-005-ic3-sim.md)

`informal-swarm` combines bit-parallel 64-lane simulation fuzzing (`swarm`) with the **Bidirectional $R_{\text{sim}}$ Co-Loop (`IC3-Sim`)**:

1. **Sim → IC3:** Maintains a packed bit-parallel reachable-state bank (`RSimBank`) that rejects doomed generalization literal drops and false mined invariant candidates in nanoseconds via `u64` bitwise AND masks before SAT/Houdini runs.
2. **IC3 → Fuzzer:** Uses exported IC3 frontier proof obligations to score and steer 64-lane simulation rollouts toward deep corner states closest to `bad`.

## Quick Usage

```sh
cargo test -p informal-swarm
cargo run -p informal-swarm --example ic3_sim_demo
```

## Soundness & TCB

- $R_{\text{sim}}$ only prunes false candidates that intersect concrete reachable states; every kept lemma still passes exact SAT Houdini/IC3 relative induction and `informal_bmc::certify::check` (Certifaiger-compatible).
- Every counterexample found by `swarm` or `frontier_guided_search` is replayed bit-accurately on the un-preprocessed AIG (`aigsim` / `BtorSim`).
