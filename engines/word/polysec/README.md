# `informal-polysec` (`PolySEC`)

Computer-algebra (Gröbner-basis over $\mathbb{Z}_{2^w}$ and exact $\text{GF}(2)$ linear algebra) datapath equivalence checker ([RFC-008](../../../docs/rfcs/RFC-008-hotcut-and-polysec.md)).

## Overview

Bit-level SAT/IC3 equivalence checking blows up exponentially on 32-bit and 64-bit multipliers, fused MACs, partial-product trees, CRC generators, and ECC encoders. `PolySEC` operates directly on the algebraic structure of `Model` (Btor2) or `Aig` combinational cones:

- **Modular Arithmetic ($\mathbb{Z}_{2^w}$):** Reverse-topological Gröbner-basis rewriting of $S_{\text{spec}} - S_{\text{impl}} \pmod{2^w}$ using exact gate and word vanishing polynomials (`add`, `sub`, `mul`, `neg`, `inc`, `dec`, constant `sll`, `concat`, `ite`, boolean `and`/`or`/`xor`/`not`).
- **Linear / Coding Cones ($\text{GF}(2)$):** Exact affine $\text{GF}(2)$ reduction for parallel vs. serial CRC LFSRs, XOR trees, and ECC parity/syndrome networks.
- **Checkable Proof & Concrete CEX:** Equivalent proofs emit a replay-checkable algebraic rewrite trace (`PolyCertificate`); any non-zero remainder extracts a concrete bit-vector counterexample independently verified against the un-preprocessed spec and impl cones.

## Quick Example

```bash
cargo run -p informal-polysec --example polysec_demo
```
