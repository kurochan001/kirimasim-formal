# `Orbit-IC3` Design Notes

## Architecture

- **`automorphism.rs`** — Discovers candidate slot-permutation generators from indexed AIG latch/input names (`scope[0]..scope[N-1]`) or `svmeta/v1` `SymmetryGroup`s, builds full `(input_perm, latch_perm)` bijections, and runs `verify_automorphism` via SAT over the AIG CNF encoding to prove $\sigma$ preserves $(I, T, C, B)$ exactly.
- **`orbit.rs`** — `OrbitProjector` expands any blocked-state cube $c$ under verified generators via BFS (with a configurable `max_orbit_size` cap) and canonicalizes cubes modulo $G$ ($\hat{c} = \min_{\sigma \in G} \sigma(c)$).
- **`solver.rs`** — `solve_orbit` verifies candidate generators, mines/proves slot-level inductive clauses, projects their orbits across all symmetric slots, seeds `Ic3::assume_invariant`, and certifies the complete projected invariant on the un-preprocessed AIG via `informal_bmc::certify::check`.

## Optimization Changelog

- **`v0.4.0-dev`:** Initial `informal-orbit` crate with SAT-backed exact AIG automorphism verification, BFS orbit projection & canonicalization, orbit-seeded IC3 driver, and asymmetric-perturbation rejection tests.
