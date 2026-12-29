# RFC-004: `PhaseFold` — Automated Symbolic Phase Splitting & Period-$p$ Folding

- **Status:** Implemented (`v0.4.0-dev`, `engines/meta/phase/`)
- **Target Release:** `v0.4.0`
- **Crate / Path:** `informal-phase` (`engines/meta/phase/`)
- **CLI / Paper ID:** `phase` (`PhaseFold`)
- **Depends on:** [RFC-000](RFC-000-svmeta-and-engine-layout.md) (`svmeta/v1` phase hints), `informal-aig`, `informal-cert`

---

## 1. Problem Statement

Two related temporal bottlenecks stall bit-level IC3 on real hardware:
1. **Transient boot/init phases:** Server IP blocks frequently spend 10–64 cycles in reset synchronizers, SRAM zero-scrubbing, or PLL/link-training init before entering steady state. IC3 wastes frames $F_0 \dots F_D$ blocking transient states that can never recur once `init_done == 1`.
2. **Multi-phase / stall-gated clocks:** Period-2 toggle-clock folding (`fold_clock` in `informal-aig`) already delivered `+13` HWMCC solves and `-8,345 s` PAR-2, but many RTL designs use period-$p$ ($p \in \{3, 4, 8\}$) phase counters, multi-cycle TDM slots, or clock-enable strobes.

---

## 2. Design

### 2.1 Symbolic Phase Splitting (Phase 0 BMC + Phase 1 Steady-State IC3)
1. **Candidate detection:** Combine `svmeta/v1` phase hints with structural AIG analysis to find sticky/monotone registers $r$ initialized to `0` where `r == 1` is absorbing ($r \implies r'$) and reachable within a bounded depth $D \le D_{\max}$ (default $D_{\max} = 64$).
2. **Exact completion check:** Prove via SAT/BMC that:
   - Safety holds for all steps $0 \le t \le D$ (`Phase 0`), and
   - Either $r$ is guaranteed `1` by step $D$ (exact phase boundary) or split cleanly on the transition edge $\neg r \wedge r'$.
3. **Steady-state reduction (`Phase 1`):** Constant-fold $r = 1$ (and all implied dead init counters/muxes) in the transition system, over-approximating the entry state at $r = 1$ via a proved Phase-0 reachable summary (or exact symbolic image when compact), and run `ic3-mt` / `kind` on the dramatically smaller steady-state cone.

### 2.2 Generalized Period-$p$ Phase Folding
- Generalize `informal_aig::passes::phase_abs` from period-2 toggle latches to periodic phase rings / modulo-$p$ counters ($p \in \{2, 3, 4\}$) and constant-stride clock enables:
  - Compose $p$ transition steps into one macro-step AIG with per-substep safety/constraint checks folded into the macro bad output.
  - Emit a certified **$p$-step phase-witness circuit** (`p_step_witness_circuit` in `informal-cert`) using a $\lceil \log_2 p \rceil$-bit phase counter latch so Certifaiger validates the proof directly on the original unfolded AIGER model.

---

## 3. Soundness & Certification

- **Phase splitting:** If Phase 0 fails, replay and report the exact concrete `UNSAFE` trace. If Phase 0 and Phase 1 both succeed, stitch the Phase-0 bounded-unroll witness and Phase-1 inductive invariant into a single certified witness on the original model (bounded prefix + steady-state invariant circuit).
- **Period-$p$ folding:** Every folded proof exports a $p$-step Certifaiger witness checked on the unfolded loaded AIG; if `require_cert = true` and witness generation fails, fall back cleanly to unfolded solving.

---

## 4. Verification & Benchmark Exit Criteria

1. Certifaiger test suite covering $p \in \{2, 3, 4\}$ folded circuits and boot-init split models (`0` rejected certificates).
2. Benchmark on HWMCC'24+'25 (measuring additional solves beyond period-2 `fold_clock`) + synthetic & real RTL blocks with 16–64 cycle SRAM scrub / reset-sync sequences.
3. **Target:** `>= 5` additional HWMCC solves over period-2 folding and `>= 5x` speedup on boot/init-heavy SV blocks.
