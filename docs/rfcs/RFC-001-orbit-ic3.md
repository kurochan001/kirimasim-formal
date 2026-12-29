# RFC-001: `Orbit-IC3` — Symmetry-Quotiented / Orbit-Projecting IC3

- **Status:** Implemented (`v0.4.0-dev`, `engines/bit/orbit/`)
- **Target Release:** `v0.4.0`
- **Crate / Path:** `informal-orbit` (`engines/bit/orbit/`)
- **CLI / Paper ID:** `orbit` (`Orbit-IC3`)
- **Depends on:** [RFC-000](RFC-000-svmeta-and-engine-layout.md) (`svmeta/v1` symmetry generators, `informal-ic3`, `informal-engine::LemmaHub`)

---

## 1. Problem Statement

Server IP blocks (32–128 entry ROBs, reservation stations, CAMs, credit FIFOs, multi-channel DMA engines, cache ways) consist of $N$ structurally identical replicated slots. Bit-level IC3 has no awareness of this symmetry: it re-discovers and generalizes the exact same inductive clause $N$ times — or blows up quadratically on $\binom{N}{2}$ mutual-exclusion / priority-ordering pairs. Commercial formal tools push this onto manual user symmetry-reduction scripts.

---

## 2. Design

### 2.1 Automorphism Extraction (`svlang` → `svmeta/v1`)
- Extract candidate permutation generators $\sigma \in G$ directly from `sv-netlist` generate-for loops and unpacked array dimensions before bit-blasting, mapping each slot permutation to a latch/input permutation on the bit-blasted AIG.
- **Exactness verification gate (zero trust in front end):** Before enabling orbit projection, verify on the simplified AIG that each generator $\sigma$ is an exact structural automorphism of $(I, T, P)$ (initial state, transition cones, constraints, and bad output modulo canonical AIG structural hashing). Discard any generator that fails (e.g., due to a broken lane-0 asymmetry).

### 2.2 Orbit Projector & Canonical Proof Obligations
- Attach an `OrbitProjector` to `informal-ic3` (`ic3-mt`) and `LemmaHub`:
  1. **Orbit broadcast on generalization:** Whenever IC3 learns a relatively inductive clause $c$ at frame $F_i$, project its group orbit $\{\sigma(c) \mid \sigma \in G\}$ (capped by a configurable orbit-size guard for large $S_N$ subgroups, or factored lazily for pairwise clauses) into $F_i$ and `LemmaHub`.
  2. **Canonical obligation pruning:** Map each incoming CTI cube $s$ to a canonical orbit representative $\hat{s} = \min_{\sigma \in G} \sigma(s)$ (lexicographic over slot-index bit vectors). If $\hat{s}$ is already blocked or queued at frame $\ge i$, reuse its blocking orbit directly without redundant SAT generalization.
  3. **Pairwise/cyclic subgroup support:** Support both cyclic shift groups $C_N$ (ring buffers / circular FIFOs with wrap pointers) and full symmetric groups $S_N$ (CAMs / tag-indexed ROBs / unordered pools).

---

## 3. Soundness & Certification

- Because every generator $\sigma$ is verified to preserve $(I, T, P)$ on the AIG, if $F_{i-1} \wedge T \implies c'$, then $F_{i-1} \wedge T \implies \sigma(c)'$ holds mathematically whenever $F_{i-1}$ is $G$-invariant.
- **TCB guarantee:** Even with orbit projection, the final invariant $F_\infty$ is a plain set of AIG clauses. `informal-cert` verifies the full projected invariant on the un-preprocessed loaded AIG and emits a standard **100% Certifaiger-compatible** witness circuit with zero changes to external checkers.

---

## 4. Verification & Benchmark Exit Criteria

1. Unit tests verifying exact automorphism detection and rejection of asymmetric perturbations (e.g., lane 0 has a special reset or sticky error bit).
2. Parameterized SV benchmark suite: $N \in \{4, 8, 16, 32, 64\}$ circular FIFO, CAM, multi-channel arbiter, and simplified ROB safety properties.
3. **Target:** Near-constant SAT generalization calls as $N$ scales from 8 to 32 (5–20x speedup over `ic3-mt` at $N \ge 16$), with `0` Certifaiger rejections and `0` regressions when $G = \{e\}$.
