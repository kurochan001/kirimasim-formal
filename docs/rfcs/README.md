# Engine RFCs & Roadmap

This directory specifies InFormal's **next-generation formal verification engine architecture** — moving from flat bit-level model checking to an open, modular, certificate-checked suite of **RTL-guided bit-level, word-level, algebraic, and meta-scheduling engines** built on `svlang` + `informal`.

Every RFC is designed to be:
- **Sound by construction and independently certifiable** (re-checked on the un-preprocessed loaded model; Certifaiger / `aigsim` / `BtorSim` compatible).
- **Modular and reusable** under the `engines/` workspace layout (`informal-<short>` crates, bare paper/CLI IDs, `<= 850` LOC per `.rs` file).
- **Reproducibly benchmarkable** by external formal verification researchers via the open `svmeta/v1` metadata sidecar and standard CLI/JSON-line harness ([engines/BENCHMARKING.md](https://github.com/mayurkubavat/informal/blob/main/engines/BENCHMARKING.md)).

---

## RFC Index & Release Trains

| RFC | Engine(s) | Crate(s) | CLI ID(s) | Target Release | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [RFC-000](RFC-000-svmeta-and-engine-layout.md) | `svmeta/v1` & `engines/` Layout | `informal-{ir,cert,kind}` + `sv-netlist::svmeta` | — | `v0.3.0` (Foundation) | Implemented (`engines/`, `informal-cert`, `informal-kind`, `svmeta/v1`, `engines/harness/`) |
| [RFC-006](RFC-006-pulse.md) | **Pulse** (Online Telemetry Controller) | `informal-pulse` | `pulse` | `v0.3.0` | Implemented (`v0.3.0-dev`) |
| [RFC-007](RFC-007-cone-ic3-and-taint-slice.md) | **Cone-IC3** & **TaintSlice** | `informal-cone`, `informal-taint` | `cone`, `taint` | `v0.3.0` | Implemented (`v0.3.0-dev`) |
| [RFC-003](RFC-003-diff-repair.md) | **DiffRepair** (Semantic-Diff Inv Seeding) | `informal-repair` | `repair` | `v0.3.0` | Implemented (`v0.3.0-dev`) |
| [RFC-001](RFC-001-orbit-ic3.md) | **Orbit-IC3** (Symmetry-Quotiented IC3) | `informal-orbit` | `orbit` | `v0.4.0` | Implemented (`v0.4.0-dev`) |
| [RFC-005](RFC-005-ic3-sim.md) | **IC3-Sim** (Bidirectional $R_{\text{sim}}$ Co-Loop) | `informal-swarm` | `ic3-sim` | `v0.4.0` | Implemented (`v0.4.0-dev`) |
| [RFC-004](RFC-004-phase-fold.md) | **PhaseFold** (Phase Split & Period-$p$ Fold) | `informal-phase` | `phase` | `v0.4.0` | Implemented (`v0.4.0-dev`) |
| [RFC-002](RFC-002-split-ic3.md) | **Split-IC3** (Control-Bit / Word-Datapath IC3) | `informal-split` | `split` | `v0.5.0` | Implemented (`v0.5.0-dev`) |
| [RFC-008](RFC-008-hotcut-and-polysec.md) | **HotCut** (CEGIS/CEX Cluster) & **PolySEC** | `informal-hotcut`, `informal-polysec` | `hotcut`, `polysec` | `v0.5.0` | Implemented (`v0.5.0-dev`) |

---

## Release Train Strategy

1. **`v0.3.0` — Highest-ROI Real-World Wins:**
   - Refactor existing engines into `engines/` (`RFC-000`), ship `svmeta/v1` core signal/taint metadata in `svlang`, and land **Pulse** (`#6`), **TaintSlice** (`#7a`), **Cone-IC3** (`#7b`), and **DiffRepair** (`#3`).
   - Targets immediate gains on HWMCC VBS-vs-portfolio gap (`+9` models in `v0.2.1` telemetry) and 5–50x speedups on Formal Apps (COV/UNR, X-Prop, SPV) and CI regressions.
2. **`v0.4.0` — Server-IP FPV Breakthroughs:**
   - Extend `svmeta/v1` in `svlang` with exact generate/array automorphisms and monotone phase registers; land **Orbit-IC3** (`#1`), **IC3-Sim** (`#5`), and **PhaseFold** (`#4`).
   - Targets replicated queues/ROBs/DMAs, deep protocol bug hunting, and boot/reset-heavy SoC blocks.
3. **`v0.5.0` — Frontier Co-Proving & Algebraic SEC:**
   - Land **Split-IC3** (`#2`), **HotCut** (`#8a`), and **PolySEC** (`#8b`), plus the complete arXiv reproducibility artifact (`engines/harness/`).

---

## Definition of Done for Every Engine PR

An RFC moves from `Proposed` to `Implemented` only when all five requirements land together:

1. **Clean crate layout:** Lives under `engines/<family>/<short>/` with `README.md`, `DESIGN.md`, `BENCHMARKS.md`, `examples/`, and every `.rs` file `<= 850` LOC (`scripts/hygiene.sh`).
2. **TCB & Certificate check:** Every `SAFE`/`UNSAFE` passes un-preprocessed verification and independent certificate checks (`Certifaiger` / `aigsim` / `BtorSim`).
3. **Auto-synced reference docs:** CLI / Tcl / MCP surfaces update `docs/reference/*` and `llms.txt` cleanly via `informal docgen --check`.
4. **Full local & CI gate:** `scripts/check.sh` ends with `GATE: PASS` (`hygiene`, `fmt`, `clippy -D warnings`, `nextest`, witness replay, certificates, docs, examples, UI).
5. **Reproducible A/B delta:** Before/after solved count, PAR-2, or app wall-clock speedup recorded in the engine's `BENCHMARKS.md` with `0` contradicting verdicts and `0` rejected certificates.
