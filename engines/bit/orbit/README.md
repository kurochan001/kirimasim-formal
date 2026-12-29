# `Orbit-IC3` (`informal-orbit`)

**Paper Name:** `Orbit-IC3` · **CLI / Bench ID:** `orbit` · **Crate:** `informal-orbit` · **Spec:** [RFC-001](../../../docs/rfcs/RFC-001-orbit-ic3.md)

`Orbit-IC3` exploits exact structural automorphisms $\sigma \in G$ of replicated hardware blocks (FIFOs, ROBs, CAMs, multi-channel DMAs, cache ways). Every candidate symmetry generator (from `svmeta/v1` or indexed latch names) is **formally verified on the AIG transition relation** before enabling orbit projection. When IC3 discovers an inductive lemma on one slot, `Orbit-IC3` projects its entire orbit $\{\sigma(c) \mid \sigma \in G\}$ across all $N$ slots in one step.

## Quick Usage

```sh
cargo test -p informal-orbit
cargo run -p informal-orbit --example orbit_demo
```

## Soundness & TCB

- Every generator $\sigma \in G$ must pass `verify_automorphism` (init preservation + SAT equivalence of next-state, constraint, and bad cones under $\sigma$). Broken/asymmetric generators are rejected cleanly.
- The final projected invariant is a plain set of AIG clauses verified on the un-preprocessed model via `informal_bmc::certify::check` and is **100% Certifaiger-compatible**.
