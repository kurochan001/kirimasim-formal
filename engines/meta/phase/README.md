# `PhaseFold` (`informal-phase`)

**Paper Name:** `PhaseFold` · **CLI / Bench ID:** `phase` · **Crate:** `informal-phase` · **Spec:** [RFC-004](../../../docs/rfcs/RFC-004-phase-fold.md)

`PhaseFold` eliminates two major temporal bottlenecks in hardware model checking:

1. **Symbolic Phase Splitting (`split.rs`):** Detects and formally verifies monotone absorbing boot/init registers (`init_done`: $0 \to 1$), proves bounded safety across transient Phase 0 ($0 \le t \le D$), constant-folds the absorbing phase register to `1` in Phase 1 steady state, and verifies the stitched proof on the original model.
2. **Generalized Period-$p$ Phase Folding (`fold.rs`):** Composes $p \in \{2, 3, 4\}$ consecutive transition steps into a single macro-step AIG (collapsing modulo-$p$ phase counters and multi-cycle TDM clocks) and verifies the resulting $p$-step inductive invariant directly on the unfolded original AIG.

## Quick Usage

```sh
cargo test -p informal-phase
cargo run -p informal-phase --example phase_demo
```

## Soundness & TCB

- Monotonicity ($r \implies r'$), exact Phase-0 completion depth $D$, Phase-0 bounded safety, and Phase-1 entry invariants are all formally verified via SAT on the un-preprocessed model.
- Period-$p$ folded proofs are verified directly on the original unfolded AIG via `verify_p_step_invariant` (initiation + $p$-step consecution + all $p$ substep safety checks).
