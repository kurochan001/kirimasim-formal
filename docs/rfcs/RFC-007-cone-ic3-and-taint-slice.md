# RFC-007: `Cone-IC3` (Multi-Property COI-Clustered IC3) & `TaintSlice` (Static Taint-Cone Slicer)

- **Status:** Implemented (`v0.3.0-dev`, `engines/bit/cone/` + `engines/meta/taint/`)
- **Target Release:** `v0.3.0`
- **Crates / Paths:** `informal-cone` (`engines/bit/cone/`), `informal-taint` (`engines/meta/taint/`)
- **CLI / Paper IDs:** `cone` (`Cone-IC3`), `taint` (`TaintSlice`)
- **Depends on:** [RFC-000](RFC-000-svmeta-and-engine-layout.md) (`svmeta/v1` taint roots), `informal-ic3`, `informal-session` (`cov`, `xprop`, `spv`)

---

## 1. Problem Statement

Formal Apps currently leave 10–50x performance on the table because they compile every property into an isolated single-target problem:

1. **COV / UNR (`check_cov`):** A medium RTL block easily generates 500–2,000 branch/toggle cover targets. Launching an independent AIG prep + SAT solver + IC3 frame stack per target repeats the same reachability analysis hundreds of times.
2. **X-Prop (`check_xprop`) & SPV (`check_spv`):** Exact 2-copy self-composition eliminates X-pessimism, but naively duplicating the entire design doubles every flop and combinational cone — even when only 5–15% of flops are statically reachable from an X-source or secret asset.

---

## 2. Design

### 2.1 `Cone-IC3` — COI-Clustered Multi-Property IC3 (`informal-cone`)
1. **COI clustering:** Compute latch-cone bitsets for all open cover/UNR targets in `check_cov` and group targets into clusters with Jaccard COI overlap `> 0.7` (capped at `K_max = 64` targets per cluster).
2. **Phase 0 bulk witness sweep:** Run fast bit-parallel simulation (`informal-swarm`) and shared single-unroll BMC over the cluster transition relation, evaluating **all targets simultaneously** on every reached state — retiring the 70–85% easy reachable covers in milliseconds.
3. **Shared-frame multi-property IC3:** Load one shared transition relation $T$ and one shared IC3 frame stack $F_0, F_1, \dots$ for all remaining targets $\{b_1, \dots, b_m\}$ in the cluster:
   - Maintain an active target mask; block CTIs for every active $b_j$ inside the same frame hierarchy so every learned inductive lemma benefits all sibling targets.
   - As soon as $b_j$ is witnessed reachable (`covered`) or proved inductive (`unreachable` at frame $F_k$ where $F_k = F_{k+1}$), retire $b_j$ immediately and emit its individual witness/certificate.

### 2.2 `TaintSlice` — Static Forward Taint-Cone Slicer (`informal-taint`)
1. **Forward reachability on `sv-netlist`:** Starting from `svmeta/v1` taint roots (uninitialized flops, black-box outputs, `X`-assignments for `check_xprop`; declared secret assets/ports for `check_spv`), compute the exact static forward-reachable set of registers $S_{\text{taint}}$ and gates $G_{\text{taint}}$ that can *possibly* differ between Copy A and Copy B.
2. **Selective dual-rail / 2-copy lowering:**
   - **Outside $S_{\text{taint}}$ (typically 85–95% of the chip):** Share a **single copy** of every flop and combinational gate (structurally identical in both copies, so `val_A == val_B` holds by construction!).
   - **Inside $S_{\text{taint}}$:** Instantiate exact 2-copy miter / dual-rail logic only on the tainted slice, keeping exact non-pessimistic 2-copy semantics at a fraction of the state-bit cost.

---

## 3. Soundness & Certification

- **`Cone-IC3`:** Every `covered` target emits an independently replayed trace (`aigsim` / `BtorSim`); every `unreachable` target extracts its supporting inductive invariant (a subset of shared $F_k$) and verifies it on the target's individual un-preprocessed model (`informal-cert` / Certifaiger).
- **`TaintSlice`:** Static forward cone closure is a **sound over-approximation** of dynamic 2-copy divergence: any flop outside the static forward cone of all taint/X sources has identical reset and identical fan-in in both copies, so `s_A == s_B` is an exact structural theorem. We also run a fast structural invariance sanity check verifying zero crossing edges from $G_{\text{taint}}$ into untainted cones.

---

## 4. Verification & Benchmark Exit Criteria

1. Differential equivalence test on all existing `check_cov`, `check_xprop`, and `check_spv` test suites: `Cone-IC3` and `TaintSlice` must agree `100%` with the baseline single-property / full-2-copy implementations (zero false reachable, zero false unreachable, zero missed X/taint leaks).
2. **Targets:**
   - `Cone-IC3`: `>= 5x` wall-clock speedup on 200+ target block-level UNR benchmarks.
   - `TaintSlice`: `>= 3x` state-bit reduction and `>= 5x` proof speedup on localized X-Prop / SPV benchmarks (e.g., crypto key-isolation and uninit-SRAM X-Prop).
