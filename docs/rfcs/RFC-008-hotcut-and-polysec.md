# RFC-008: `HotCut` (CEGIS Helper-Lemma Synthesis & Diverse CEX Clustering) & `PolySEC` (Algebraic Datapath SEC)

- **Status:** Implemented (`v0.5.0-dev`)
- **Target Release:** `v0.5.0`
- **Crates / Paths:** `informal-hotcut` (`engines/meta/hotcut/`), `informal-polysec` (`engines/word/polysec/`)
- **CLI / Paper IDs:** `hotcut` (`HotCut`), `polysec` (`PolySEC`)
- **Depends on:** [RFC-000](RFC-000-svmeta-and-engine-layout.md) (`svmeta/v1`), `informal-ic3`, `informal-debug`, `informal-session::sec`, `informal-mcp`

---

## 1. Problem Statement

Two distinct failure modes dominate real-world server IP formal signoff:

1. **Human-in-the-loop convergence & over-constrained/under-constrained environments:** On complex SoC blocks, ~70% of non-converging proofs stall not because of raw SAT throughput, but because of 1–2 missing helper invariants (or missing interface `assume`s that flood engineers with repetitive spurious CEXs).
2. **Bit-blasted arithmetic/coding cones in SEC (`check_sec`):** Multipliers, fused MACs, CRC generators, and ECC encoders/decoders cause exponential blowup in bit-level SAT/IC3 equivalence checking, even when the two RTL implementations are algebraically identical over $\mathbb{Z}_{2^w}$ or $\text{GF}(2)[x]$.

---

## 2. Design

### 2.1 `HotCut` — Hot-Cut CEGIS & Diverse CEX Clustering (`informal-hotcut`)
- **CTI Hot-Cut Ranking:** When `ic3-mt` stalls (`Pulse` detects stalled frame velocity), aggregate the latch-frequency histogram across recurring blocked CTI cubes, map top latches back to canonical `svlang` RTL expressions via `svmeta/v1`, and identify the minimal cut of internal RTL signals (the **hot cut**, typically 3–10 registers).
- **Template-Guided Helper Synthesis:** Synthesize candidate SVA invariants over hot-cut expressions (`one-hot`, `mutex`, implication `a -> b`, pointer-count equality, FSM state-to-counter correlation), validate each candidate with zero-side-effect `proposal_validate` (proving it inductive without mutating session state), and inject proven lemmas into `LemmaHub` (and surface them cleanly in MCP/Workbench Proposals).
- **Diverse CEX Clustering for Environment Debug:** When a property fails with a spurious interface CEX, sample 10–20 *diverse* counterexamples (blocking prior primary-input assignment signatures across BMC calls), intersect their active interface-port predicates (`valid && !ready`, illegal opcodes, back-to-back reset), and extract the minimal common interface violation to propose concrete missing `assume` clauses.

### 2.2 `PolySEC` — Computer-Algebra (Gröbner-Basis) Datapath SEC (`informal-polysec`)
- **Arithmetic / GF(2) Cone Extraction:** Inspect the `sv-netlist` miter inside `crates/informal-session/src/sec.rs` to isolate combinational or retimed datapath sub-cones composed of multipliers, adders, subtractors, partial-product trees, CRC LFSRs, and ECC syndromes.
- **Polynomial Reduction Engine:**
  - **Integer / modular arithmetic cones ($\mathbb{Z}_{2^w}$):** Encode gate/word cones as a reverse-topological polynomial system (vanishing ideal of bit-level/word-level gates) and reduce the miter specification polynomial $S_{\text{spec}} - S_{\text{impl}} \pmod{2^w}$ via backwards rewriting / Gröbner-basis reduction.
  - **Linear / coding cones ($\text{GF}(2)$):** Reduce CRC/ECC miter outputs via exact $\text{GF}(2)$ linear algebra / polynomial division.
- **Hybrid Fallback:** Any residual non-arithmetic control miter is handed back to standard `check_sec` (`ic3-mt` / `kind` / `wbmc`), using `PolySEC` equivalence results as verified internal cutpoints.

---

## 3. Soundness & Certification

- **`HotCut`:** Every synthesized helper invariant is proved inductive by `informal-cert` before injection into `LemmaHub`; proposed environment `assume`s are **never auto-applied** without explicit user/policy approval (Proposal workflow in `informal-mcp` and Desktop Workbench).
- **`PolySEC`:**
  - Emits a checkable algebraic proof certificate (PAC — Practical Algebraic Calculus proof trace verified by an independent checker, or step-by-step gate-rewriting certificate checked inside `informal-cert`) for every `SAFE` arithmetic cutpoint.
  - Any non-zero remainder directly extracts a concrete bit-vector counterexample replayed on the un-preprocessed miter (`aigsim` / `BtorSim`).

---

## 4. Verification & Benchmark Exit Criteria

1. **`HotCut`:** Benchmark on stalled SV FIFO/arbiter/protocol proofs and deliberately under-constrained bus designs (missing valid/ready stability assumes); confirm `>= 80%` precision on top-3 proposed helper lemmas / assumes with `0` unsound injections.
2. **`PolySEC`:** Benchmark on 16/32/64-bit Booth vs. Wallace-tree multipliers, fused MACs, and CRC-32/ECC-SECDED miter pairs where bit-level SAT times out (`> 300 s`).
3. **Target:** Solve 32-bit and 64-bit multiplier/CRC SEC miters in `< 5 s` with `0` false equivalences (verified against mutated/buggy multipliers where `PolySEC` must return a concrete verified CEX).
