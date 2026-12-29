# `DiffRepair` Design Notes

## Pipeline

1. **Path-Keyed Capture (`format.rs`):** Converts proved IC3 cubes (blocked bad states over AIG latch literals) into canonical `SvInvariant` (`svinv/v1` JSON) using hierarchical latch names (`Aig::names` / `SvMeta::signals`).
2. **Cross-Revision Symbol Remapping (`repair.rs`):** Matches each `(signal_path, bit, negated)` literal onto the edited `Aig` regardless of latch renumbering, newly inserted flops, or reordered submodules. Clauses referencing deleted signals are cleanly dropped.
3. **Maximal-Inductive-Subset Filter (Houdini):** Runs `informal_bmc::invariant::houdini` on the mapped cubes over the edited AIG, keeping only the largest subset $C^*$ that holds at init and is self-inductive on the new transition relation.
4. **Instant Proof Check or IC3 Seeding:** Checks whether $C^*$ already implies safety on the edited model (`certify::check`); otherwise returns $C^*$ ready for `Ic3::assume_invariant(C*)` so IC3 only repairs the modified cone.

## Optimization Changelog

- **`v0.3.0-dev`:** Initial `informal-repair` crate (`svinv/v1` format, cross-revision latch remapper, Houdini subset filter, and end-to-end shifted-latch / broken-sibling repair tests).
