# RFC-005: `IC3-Sim` — Bidirectional $R_{\text{sim}}$ Co-Loop (Sim-Fuzzing ↔ IC3)

- **Status:** Implemented (`v0.4.0-dev`, `engines/bit/swarm/src/rsim.rs`)
- **Target Release:** `v0.4.0`
- **Crate / Path:** `informal-swarm` (`engines/bit/swarm/`) + hooks in `informal-ic3`
- **CLI / Paper ID:** `ic3-sim` (`IC3-Sim`)
- **Depends on:** [RFC-000](RFC-000-svmeta-and-engine-layout.md) (`informal-ic3`, `informal-swarm`, `LemmaHub`)

---

## 1. Problem Statement

On complex bus and coherence protocols (AXI, CHI, PCIe, CXL), IC3 spends a substantial fraction of its SAT budget inside cube generalization (`MIC` / `CTG`) trying to drop literals whose removal produces a clause contradicted by **already-known reachable states**. Conversely, pure simulation and random fuzzing (`informal-swarm`) struggle to steer toward deep corner bugs (500+ cycles) because they lack backward guidance from the safety property.

---

## 2. Design

Maintain a shared, lock-free bit-parallel **Reachable State Bank ($R_{\text{sim}}$)** (packed `u64` SIMD bit-slices: 64 concrete reachable states evaluated per bitwise word op) connecting `informal-swarm` and `informal-ic3` bidirectionally:

### 2.1 Sim → IC3: Nanosecond Generalization Filter & 1-Shot Mined Houdini
- **Seed sources:** Populate $R_{\text{sim}}$ continuously from:
  1. `informal-swarm` bit-parallel simulation rollouts (respecting all invariant constraints),
  2. Any BMC prefixes or user-supplied VCD/FST regression traces (`--seed-trace <file.vcd|fst>`).
- **Zero-SAT literal-drop rejection:** Before invoking the SAT solver during `MIC` literal dropping on candidate clause $c \setminus \{\ell\}$, test whether $\neg(c \setminus \{\ell\})$ intersects any state in $R_{\text{sim}}$ using packed `u64` bitwise AND masks. Any hit proves $c \setminus \{\ell\}$ is **definitely NOT an invariant** in nanoseconds — skipping the doomed SAT call completely.
- **1-shot parallel Houdini pre-pass:** Filter mined candidate RTL invariants (`one-hot`, `mutex`, equality, range bounds) against $R_{\text{sim}}$ first (eliminating >90% of false candidates without SAT), then run a fast parallel Houdini pass before IC3 starts.

### 2.2 IC3 → Fuzzer: Deep Proof-Obligation Seeding
- Export IC3's deepest unblocked proof-obligation chains (states closest to `bad` at frontier frame $F_k$) to `informal-swarm` as target checkpoints.
- `informal-swarm` prioritizes mutating input sequences whose states maximize Hamming / latch-cone similarity to exported IC3 frontier cubes, unlocking deep 500+ cycle counterexamples beyond BMC's unrolling limit.

---

## 3. Soundness & Certification

- **Sim → IC3:** $R_{\text{sim}}$ only **rejects** overly-aggressive literal drops (making clauses slightly stronger/more conservative before SAT confirms relative induction). Every accepted clause still passes the exact IC3 SAT relative-induction check, and the final invariant is verified on the un-preprocessed model and exported to Certifaiger.
- **IC3 → Swarm:** Every candidate counterexample found by `informal-swarm` is replayed bit-accurately from $I$ on the un-preprocessed model (`aigsim` / `BtorSim`) before reporting `UNSAFE`.

---

## 4. Verification & Benchmark Exit Criteria

1. Unit tests verifying bit-parallel $R_{\text{sim}}$ intersection matches exact state-by-state evaluation and never rejects a valid invariant literal drop on unreachable states.
2. Measure SAT call reduction (`mic_sat_calls`, `mic_rsim_pruned`) and wall-clock speedup on HWMCC'24+'25 IC3-hard models and protocol SV benchmarks (AXI/FIFO/coherence).
3. **Target:** `>= 25%` reduction in IC3 generalization SAT calls on protocol-heavy designs and new deep-CEX solves on HWMCC unsafe models.
