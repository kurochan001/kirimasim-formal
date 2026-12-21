# `HotCut` Design

Implements Section 2.1 of [RFC-008](../../../docs/rfcs/RFC-008-hotcut-and-polysec.md).

## Modules

| Module | Responsibility |
| --- | --- |
| `src/hotcut.rs` | Aggregates latch-frequency histograms across CTI / blocked cubes and maps top-$k$ hot latches to canonical RTL signal names (`Aig::names`). |
| `src/cegis.rs` | Template-guided helper-invariant candidate generation over hot-cut latches, maximal-inductive-subset filtering (`informal_bmc::invariant::houdini`), independent init + 1-step consecution verification, and IC3 injection (`prove_with_hotcut`). |
| `src/cex_cluster.rs` | Iterative diverse CEX sampler (blocking prior primary-input trajectories), independent trace replay (`certify::replay_unsafe`), and common interface-violation clustering to propose missing `assume` clauses. |

## Soundness Guarantees

- Every synthesized helper lemma is proved inductive (init + consecution on the un-preprocessed AIG) before it can be injected into `Ic3::assume_invariant` or `LemmaHub`.
- Environment `assume` proposals from `cluster_diverse_cex` are strictly advisory (`auto_applied: false`) and never modify the model or constraints automatically.
