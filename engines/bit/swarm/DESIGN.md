# `Swarm` & `IC3-Sim` Design Notes

## Architecture

- **`swarm.rs`** — 64-lane stratified simulation bug hunter with novelty-guided frontier seeding and short-horizon SAT bridging.
- **`rsim.rs`** — Bidirectional $R_{\text{sim}}$ Co-Loop (`RFC-005`):
  - `RSimBank`: packed `u64` state blocks (64 constraint-respecting reachable states per block) with `O(|cube| * blocks)` nanosecond intersection queries (`intersects_cube`).
  - `mine_and_filter`: mines unit and pairwise latch candidates, drops >85–95% via `RSimBank` before calling `houdini`, and seeds `Ic3::assume_invariant`.
  - `frontier_guided_search`: scores simulated states by literal overlap with deep IC3 frontier proof obligations to steer fuzzing toward `bad`.

## Optimization Changelog

- **`v0.2.x`:** Initial 64-lane stratified swarm fuzzer (`swarm.rs`).
- **`v0.4.0-dev`:** Added `rsim.rs` (`RSimBank`, nanosecond candidate pruning, 1-shot mined Houdini seeding, and IC3 frontier-guided fuzzing).
