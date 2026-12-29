# `Cone-IC3` Design Notes

## Pipeline

1. **COI Clustering (`cluster.rs`):** Computes backward latch-cone sets for every `bad` target in an `informal_aig::Aig` and groups targets greedily by Jaccard COI overlap `>= min_jaccard` (default `0.7`) up to `max_cluster_size` (default `64`).
2. **Phase-0 Shared Bit-Parallel Sim Sweep (`sim.rs`):** Simulates 64 randomized input lanes (`u64` bitwise AIG evaluation) over the shared transition relation while masking lanes that violate any invariant constraint, testing all active cluster targets on every cycle simultaneously.
3. **Phase-1 Shared-Invariant Multi-Property IC3 (`solver.rs`):** Because every target $b_j$ in a cluster shares the exact same `(I, T, C)` transition relation, any inductive invariant proved while closing target $b_i$ is sound for every sibling target $b_j$. `Cone-IC3` harvests proved inductive cubes into a cluster-level `shared_cubes` frontier and injects them via `Ic3::assume_invariant`, amortizing reachability work across the whole cluster.

## Optimization Changelog

- **`v0.3.0-dev`:** Initial `informal-cone` crate with Jaccard COI clustering, 64-lane constraint-aware bit-parallel sim sweep, shared-invariant IC3 solver, and certified integration tests.
