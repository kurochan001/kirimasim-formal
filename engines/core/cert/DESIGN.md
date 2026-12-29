# `informal-cert` Design

Extracted from `engines/bit/bmc` per [RFC-000](../../../docs/rfcs/RFC-000-svmeta-and-engine-layout.md) so the Trusted Computing Base is isolated from every verification engine and fits cleanly within the `<= 850` LOC per-file hygiene ceiling with zero exemptions.

## Module Layout

| File | Responsibility |
| --- | --- |
| `src/certify/lift.rs` | Invariant clause/circuit lifting across `LatchMap` and equality clauses. |
| `src/certify/mod.rs` | Plain Tseitin encoder (`Enc`) and independent `check`, `check_circuit`, `check_kind`, and folded invariant checkers. |
| `src/certify/trace.rs` | Independent `check_unsafe`, `find_unsafe`, `Trace`, and bit-accurate `replay_unsafe` / `replay_unsafe_bad`. |
| `src/certificate/circuit.rs` | Certifaiger witness circuit construction (`witness_circuit`, `witness_file`, `witness_file_ascii`). |
| `src/certificate/mod.rs` | `aigsim` / `BtorSim` witness writers, `.cert.json` summaries, and directory export (`write`, `summaries`). |
