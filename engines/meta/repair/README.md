# `DiffRepair` (`informal-repair`)

**Paper Name:** `DiffRepair` · **CLI / Bench ID:** `repair` · **Crate:** `informal-repair` · **Spec:** [RFC-003](../../../docs/rfcs/RFC-003-diff-repair.md)

`DiffRepair` persists proven inductive invariants keyed by **canonical SystemVerilog hierarchical signal paths** (`svinv/v1`) instead of volatile AIG latch IDs. When RTL changes across commits, `DiffRepair` remaps stored clauses onto the edited netlist and runs a fast SAT Houdini fixpoint filter to retain the maximal inductive subset — seeding `IC3` (`Ic3::assume_invariant`) so only the diff cone needs re-proving.

## Quick Usage

```sh
cargo test -p informal-repair
cargo run -p informal-repair --example repair_demo
```

## Soundness & TCB

Stored invariants are **completely untrusted**. Every retained clause is proved inductive on the edited transition system by Houdini before seeding `IC3`, and the final proof passes full `informal_bmc::certify::check` and Certifaiger export on the un-preprocessed edited model.
