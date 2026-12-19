# `TaintSlice` Design Notes

## Algorithm

1. **Forward Dependency Graph (`analyze.rs`):** Builds node-to-consumer fanout edges plus sequential `Op::Next` feedback edges (`next_expr -> state_sid`) across the word-level `informal_ir::Model`.
2. **Exact Forward Closure:** BFS from all `taint_roots` (uninitialized states without `Op::Init`, explicit `secret_sids`, and explicit `free_taint_inputs`) computes `(tainted_nodes, tainted_states)`.
3. **Closure Audit (`verify_cone_closure`):** Checks that no untainted combinational node or untainted state's `next` / `init` depends on any tainted node.
4. **Selective 2-Copy Lowering (`slice.rs`):**
   - Emits all sorts and Copy-A lines unchanged.
   - Duplicates **only** nodes in `tainted_nodes` into Copy B (remapping tainted operands to their Copy-B IDs and untainted operands to their shared Copy-A IDs).
   - For taint-root states (`x_sources` / `secret_sids`), omits Copy-B initial equality constraints so Copy A and Copy B can diverge freely at the root; for non-root tainted states with `init`, copies the identical `init` expression to Copy B.
   - Emits `bad` properties `obs_A != obs_B` for each requested observation node `obs` (or statically marks `obs` trivially non-interfering when `obs ∉ tainted_nodes`).

## Optimization Changelog

- **`v0.3.0-dev`:** Initial `informal-taint` crate, closure soundness check, selective 2-copy Btor2 emitter, and differential equivalence test against naive full 2-copy self-composition on bit-level IC3/BMC.
