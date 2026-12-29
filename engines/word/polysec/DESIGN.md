# `PolySEC` Design

Implements Section 2.2 of [RFC-008](../../../docs/rfcs/RFC-008-hotcut-and-polysec.md).

## Modules

| Module | Responsibility |
| --- | --- |
| `src/poly.rs` | Pure-Rust sparse multivariate polynomial engine over $\mathbb{Z}_{2^w}$ ($1 \le w \le 128$) with boolean idempotence ($x^2 = x$), reverse-topological substitution, concrete evaluation, and deterministic non-zero witness extraction. |
| `src/gf2.rs` | Exact $\text{GF}(2)$ affine-linear reducer for CRC LFSRs, XOR trees, and ECC syndrome/parity cones with 1-shot CEX extraction. |
| `src/sec.rs` | `check_btor2_miter`, `check_btor2_pair`, and `check_aig_word_miter`: automatic $\text{GF}(2)$ vs. $\mathbb{Z}_{2^w}$ dispatch, algebraic certificate emission and verification, concrete CEX replay against the original circuit, and sound `FallbackNeeded` signaling for unsupported non-polynomial cones. |

## Soundness Guarantees

- **Zero false equivalences:** Every rewrite rule is an exact ring identity in $\mathbb{Z}_{2^w}$ or $\text{GF}(2)$; unsupported operators immediately return `FallbackNeeded` rather than approximating.
- **Independent CEX verification:** Every `NotEquivalent` verdict replays the extracted bit-vector assignment on an independent concrete evaluator of the original Btor2/AIG cones and asserts `spec_val != impl_val`.
