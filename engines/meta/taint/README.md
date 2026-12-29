# `TaintSlice` (`informal-taint`)

**Paper Name:** `TaintSlice` · **CLI / Bench ID:** `taint` · **Crate:** `informal-taint` · **Spec:** [RFC-007](../../../docs/rfcs/RFC-007-cone-ic3-and-taint-slice.md)

`TaintSlice` performs sound static forward taint/X-source reachability analysis on word-level Btor2 models (`informal-ir`) and constructs **selective 2-copy self-composition miters** for `check_xprop` and `check_spv`:

- Untainted flops and combinational gates (typically 85–95% of a design) are **shared as a single copy**.
- Only the statically forward-reachable cone $S_{\text{taint}}$ of X-sources or secret assets is duplicated into Copy B, preserving exact zero-pessimism 2-copy semantics at a fraction of the state-bit cost.

## Quick Usage

```sh
cargo test -p informal-taint
cargo run -p informal-taint --example taint_demo
```

## Soundness & TCB

Every selective 2-copy miter passes `verify_cone_closure` (confirming zero crossing edges from tainted nodes into shared nodes). Every observed output outside the static taint cone is structurally identical in both copies (`val_A == val_B` holds by construction); every observed output inside the taint cone is verified by InFormal's checked safety engines and Certifaiger/`aigsim`.
