# `Cone-IC3` (`informal-cone`)

**Paper Name:** `Cone-IC3` · **CLI / Bench ID:** `cone` · **Crate:** `informal-cone` · **Spec:** [RFC-007](../../../docs/rfcs/RFC-007-cone-ic3-and-taint-slice.md)

`Cone-IC3` accelerates bulk multi-target reachability (`check_cov` / UNR) by clustering targets with high Cone-of-Influence (COI) overlap, retiring easy reachable covers in a single 64-lane bit-parallel simulation sweep, and sharing proved inductive invariants across sibling targets inside each cluster.

## Quick Usage

```sh
cargo test -p informal-cone
cargo run -p informal-cone --example cone_demo
```

## Soundness & TCB

Every `Unreachable` verdict is verified independently on the target's un-preprocessed model via `informal_bmc::certify::check` (and is directly Certifaiger-exportable). Every `Reachable` verdict is confirmed by concrete simulation/SAT witness on the target model.
