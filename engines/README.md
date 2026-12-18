# InFormal Engine Suite (`engines/`)

InFormal ships a modular, certificate-checked suite of **native Rust formal verification engines** covering bit-level safety, liveness, word-level SMT, RTL-guided abstraction, and multi-engine portfolio orchestration. Every engine obeys one Trusted Computing Base (TCB) contract:

> **Zero trusted shortcuts.** Every `SAFE` or `UNSAFE` claim is re-checked internally on the original, un-preprocessed loaded model before acceptance and exports an independently checkable witness (**Certifaiger + Kissat** for bit-level UNSAT, **`aigsim`** for bit-level SAT, **`BtorSim`** for word-level SAT).

---

## Naming Convention (Paper, CLI, and Rust Crates)

Every engine has a single, consistent **3-part identity** across academic papers, CLI/Tcl commands, and Cargo crates:

- **Paper Name:** Short, pronounceable name for tables and citations (`IC3`, `GLA`, `Orbit-IC3`, `Split-IC3`, `DiffRepair`, `PhaseFold`, `IC3-Sim`, `Pulse`, `Cone-IC3`, `TaintSlice`, `HotCut`, `PolySEC`).
- **CLI / Tcl / Benchmark ID:** Bare lowercase slug (`ic3`, `gla`, `orbit`, `split`, `repair`, `phase`, `ic3-sim`, `pulse`, `cone`, `taint`, `hotcut`, `polysec`). Legacy `informal-*` IDs remain supported as backward-compatible aliases.
- **Rust Crate Name:** Flat `informal-<short>` (`informal-ic3`, `informal-orbit`, `informal-split`, `informal-pulse`, ...), matching existing workspace crates with zero extra namespace noise.

---

## Engine Catalog

### Core Kernel (`engines/core/`)

| Component | Target Path | Crate Name | Role | Status |
| :--- | :--- | :--- | :--- | :--- |
| Model IR & Metadata | `engines/core/ir` | `informal-ir` | AIGER / Btor2 IR, structural features, `svmeta/v1` RTL-metadata sidecar | Implemented (migrating from `crates/informal-ir`) |
| AIG & Structural Prep | `engines/core/aig` | `informal-aig` | COI, rewrite, FRAIG, `scorr`, temporal decomposition, clock folding, L2S | Implemented (migrating from `crates/informal-aig`) |
| SAT & Proof Tracing | `engines/core/sat` | `informal-sat` | SAT trait, pure-Rust `Mini` CDCL, CaDiCaL C-FFI, Craig interpolator | Implemented (migrating from `crates/informal-sat`) |
| TCB & Certificates | `engines/core/cert` | `informal-cert` | Un-preprocessed invariant/k-ind/CEX checker + Certifaiger / `aigsim` / `BtorSim` export | Implemented in `crates/informal-bmc` (splitting per [RFC-000](../docs/rfcs/RFC-000-svmeta-and-engine-layout.md)) |
| Engine Trait & Hub | `engines/core/engine` | `informal-engine` | `Engine` trait, `LemmaHub`, portfolio orchestration, `--isolate` JSON-line protocol | Implemented (migrating from `crates/informal-engine`) |

### Bit-Level Engines (`engines/bit/`)

| Paper Name | CLI / Bench ID | Crate Name | Target Path | Algorithm & Strengths | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **BMC** / **BMC-S** | `bmc`, `bmc-s10`, `bmc-s65` | `informal-bmc` | `engines/bit/bmc` | Incremental & strided CDCL unrolling; shallow and deep falsification / covers | Implemented |
| **kInd** / **kInd+** | `kind`, `kind-inv` | `informal-kind` | `engines/bit/kind` | $k$-induction with stutter-collapsed `k=1` certs & Houdini/IC3 strengthening | Implemented (in `crates/informal-bmc`) |
| **IC3** / **IC3-MT** | `ic3`, `ic3-mt` | `informal-ic3` | `engines/bit/ic3` | Single- & multi-threaded IC3/PDR with EXCTG, Bloom subsumption, `LemmaHub` | Implemented (core in `crates/informal-bmc`) |
| **GLA** / **IC3-INN** | `gla`, `ic3-inn` | `informal-gla` | `engines/bit/gla` | Gate-Level Abstraction CEGAR & internal-signal IC3 with circuit invariants | Implemented (in `crates/informal-ic3`) |
| **IMC** | `imc` | `informal-imc` | `engines/bit/imc` | Native Craig interpolation backed by CaDiCaL proof tracing | Implemented |
| **FCAR** / **BCAR** | `fcar`, `bcar` | `informal-car` | `engines/bit/car` | Forward and Backward Complementary Approximate Reachability | Implemented |
| **BDD** | `bdd` | `informal-bdd` | `engines/bit/bdd` | Zero-dependency pure-Rust complemented-edge ROBDD exact reachability | Implemented |
| **kLive** / **RLive** | `klive`, `rlive` | `informal-liveness` | `engines/bit/live` | $k$-liveness & SCC-guided RLive for `s_eventually` / `s_until` | Implemented |
| **Swarm** / **IC3-Sim** | `swarm`, `ic3-sim` | `informal-swarm` | `engines/bit/swarm` | Bit-parallel simulation fuzzer + bidirectional $R_{\text{sim}}$ ↔ IC3 co-loop | `swarm` implemented; `ic3-sim` planned ([RFC-005](../docs/rfcs/RFC-005-ic3-sim.md)) |
| **Orbit-IC3** | `orbit` | `informal-orbit` | `engines/bit/orbit` | Symmetry-quotiented / orbit-projecting IC3 using `svmeta/v1` automorphisms | Planned `v0.4.0` ([RFC-001](../docs/rfcs/RFC-001-orbit-ic3.md)) |
| **Cone-IC3** | `cone` | `informal-cone` | `engines/bit/cone` | COI-clustered multi-property IC3 for bulk COV / UNR reachability | Planned `v0.3.0` ([RFC-007](../docs/rfcs/RFC-007-cone-ic3-and-taint-slice.md)) |

### Word-Level, Hybrid & Algebraic Engines (`engines/word/`)

| Paper Name | CLI / Bench ID | Crate Name | Target Path | Algorithm & Strengths | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **WSMT** | `wbmc`, `wkind`, `ic3sa` | `informal-bitwuzla` | `engines/word/wsmt` | Bitwuzla word-level BMC, $k$-induction, and IC3SA w/ prophecy over `Sort::Array` | Implemented |
| **Split-IC3** | `split` | `informal-split` | `engines/word/split` | Coupled control-bit IC3 + lazy word-level Bitwuzla relational predicate synthesis | Planned `v0.5.0` ([RFC-002](../docs/rfcs/RFC-002-split-ic3.md)) |
| **PolySEC** | `polysec` | `informal-polysec` | `engines/word/polysec` | Computer-algebra (Gröbner-basis) datapath SEC for multipliers, MACs, ECC, CRC | Planned `v0.5.0` ([RFC-008](../docs/rfcs/RFC-008-hotcut-and-polysec.md)) |

### Meta-Engines, Abstraction & Synthesis (`engines/meta/`)

| Paper Name | CLI / Bench ID | Crate Name | Target Path | Algorithm & Strengths | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Pulse** | `pulse` | `informal-pulse` | `engines/meta/pulse` | Online progress-telemetry portfolio controller (dynamic worker suspension & core reallocation) | Planned `v0.3.0` ([RFC-006](../docs/rfcs/RFC-006-pulse.md)) |
| **TaintSlice** | `taint` | `informal-taint` | `engines/meta/taint` | Static forward taint/X-source cone slicer for X-Prop and SPV | Planned `v0.3.0` ([RFC-007](../docs/rfcs/RFC-007-cone-ic3-and-taint-slice.md)) |
| **DiffRepair** | `repair` | `informal-repair` | `engines/meta/repair` | Semantic-diff invariant repair across RTL commits via canonical SV signal paths | Planned `v0.3.0` ([RFC-003](../docs/rfcs/RFC-003-diff-repair.md)) |
| **PhaseFold** | `phase` | `informal-phase` | `engines/meta/phase` | Automated symbolic phase splitting (reset/boot/steady-state) & period-$p$ folding | Planned `v0.4.0` ([RFC-004](../docs/rfcs/RFC-004-phase-fold.md)) |
| **HotCut** | `hotcut` | `informal-hotcut` | `engines/meta/hotcut` | CTI hot-cut CEGIS helper-lemma synthesis & diverse CEX clustering for env debug | Planned `v0.5.0` ([RFC-008](../docs/rfcs/RFC-008-hotcut-and-polysec.md)) |
| **ExtBridge** | `ext` | `informal-engines-ext` | `engines/meta/ext` | Subprocess plugin runner for rIC3, ABC, Pono, AVR, Avy, BtorMC (`config/engines.toml`) | Implemented |

---

## Per-Engine Directory Contract

Every engine crate under `engines/<family>/<short>/` maintains a uniform layout so external tool authors can inspect, embed, optimize, and benchmark any engine independently:

```text
engines/<family>/<short>/
├── Cargo.toml         # Depends only on engines/core/* (never on Tcl, MCP, UI, or session)
├── README.md          # Algorithm summary, paper reference, CLI/knobs, TCB/certificate status
├── DESIGN.md          # Architecture, data structures, versioned optimization log
├── BENCHMARKS.md      # Exact reproduction commands & versioned HWMCC / SV result tables
├── src/               # Implementation (<= 850 LOC per .rs file per scripts/hygiene.sh)
├── tests/             # Unit + Certifaiger / aigsim / BtorSim verified integration tests
└── examples/          # Minimal standalone Rust driver over .aig / .btor2 (+ optional .svmeta.json)
```

---

## Using or Benchmarking These Engines in Your Own Tool

- **CLI / Language-Agnostic:** Run any single engine or portfolio on standard `.aig`, `.aag`, or `.btor2` models with machine-checked certificates and JSON telemetry — see [BENCHMARKING.md](BENCHMARKING.md).
- **RTL-Guided Metadata (`svmeta/v1`):** Export `(model.btor2, model.aig, model.svmeta.json)` from SystemVerilog via `svlang` + `informal lower` so competing solvers can evaluate on identical structural hints ([RFC-000](../docs/rfcs/RFC-000-svmeta-and-engine-layout.md)).
- **Rust Library:** Implement `informal_engine::Engine` (or depend directly on an individual `informal-<short>` crate) to inherit InFormal's AIG prep, `LemmaHub`, `Pulse` telemetry, and TCB certifier.
