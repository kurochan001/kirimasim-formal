# `informal-cert` (TCB & Certificates)

Standalone Trusted Computing Base (TCB) certification and witness-export kernel ([RFC-000](../../../docs/rfcs/RFC-000-svmeta-and-engine-layout.md)).

## Responsibilities

- **`certify`:** Independent verification of `SAFE` invariants (1-inductive, $k$-inductive, folded, and circuit invariants) and `UNSAFE` counterexample replay on the **un-preprocessed** loaded `Aig`, using its own plain Tseitin encoding.
- **`certificate`:** Export of independently checkable proof witness circuits (**Certifaiger** binary `.aig` / ASCII `.aag`), bit-level counterexample witnesses (**`aigsim`**), word-level counterexample witnesses (**`BtorSim`**), and `.cert.json` summaries.

## TCB Boundary

`informal-cert` depends **only** on `engines/core/{aig,sat,ir,engine}` — never on any verification engine, preprocessor, Tcl, MCP, or session crate.
