# RFC-002: `Split-IC3` — Coupled Control-Bit / Datapath-Word Co-Proving IC3

- **Status:** Implemented (`v0.5.0-dev`)
- **Target Release:** `v0.5.0`
- **Crate / Path:** `informal-split` (`engines/word/split/`)
- **CLI / Paper ID:** `split` (`Split-IC3`)
- **Depends on:** [RFC-000](RFC-000-svmeta-and-engine-layout.md) (`svmeta/v1` control/datapath partitions), `informal-ic3`, `informal-bitwuzla`

---

## 1. Problem Statement

Bit-level IC3 excels on dense control FSMs (handshake protocols, arbiters, coherence controllers) but stalls on wide pointers, credit accumulators, ALUs, and memories. Word-level SMT IC3 (`ic3sa` over Bitwuzla) handles wide datapaths cleanly but is 50–100x slower on bit-sliced control logic. Running them as separate blind racers fails whenever a property couples **both** complex control FSMs and wide arithmetic/pointer invariants (e.g., `wr_ptr - rd_ptr == count` driving a multi-stage stall FSM).

---

## 2. Design

### 2.1 Automatic Control / Datapath Partitioning (`svmeta/v1`)
- Classify state elements in `sv-netlist` into:
  - **Control state $S_c$:** 1-bit flags, enum FSMs, valid/ready handshakes, small mux selects.
  - **Datapath state $S_d$:** wide bit-vectors ($\ge 8$ bits) feeding adders, subtractors, comparators, shifters, or memory arrays.
  - **Interface predicates $P_{\text{rel}}$:** existing RTL comparator wires bridging $S_d \to S_c$ (`wr_ptr == rd_ptr`, `cnt == 0`, `addr_a == addr_b`).

### 2.2 Lazy Word-Level Refinement Loop
1. **Bit-level control abstraction:** Replace $S_d$ cones with abstract free inputs while preserving $S_c$ bit-accurately and exposing the interface predicate wires $P_{\text{rel}}$. Run `informal-ic3` on this compact control abstraction.
2. **Spurious datapath CTI detection:** Whenever bit-level IC3 reaches frame 0 with a candidate counterexample trace $\pi_c$ over $(S_c, P_{\text{rel}})$, query **Bitwuzla** (`informal-bitwuzla`) at word level to check whether $\pi_c$ is feasible on the concrete datapath transition relation $T_d$.
   - If **SAT:** reconstruct the concrete full trace and verify/report `UNSAFE` (`BtorSim` / `aigsim`).
   - If **UNSAT:** extract a word-level UNSAT core / relational interpolant over $S_d$ (prioritizing RTL-native arithmetic templates: difference bounds `a - b == c`, range bounds, equality, congruence, array read-over-write axioms).
3. **Predicate injection:** Bit-blast only the newly synthesized relational predicate (or add it as a tracked predicate wire + auxiliary bit-level constraint) and resume bit-level IC3 incrementally without discarding valid control frames.

---

## 3. Soundness & Certification

- Abstracting $S_d$ is a sound over-approximation: every `SAFE` proof on the abstracted control+predicate model implies `SAFE` on the concrete design.
- Every synthesized relational predicate is proved inductive (either via Bitwuzla word-level induction or directly inside the bit-level invariant) and compiled into the final witness checked on the un-preprocessed model.
- Counterexamples are always concretized and replayed on the full un-abstracted Btor2/AIGER model before reporting `UNSAFE`.

---

## 4. Verification & Benchmark Exit Criteria

1. Regression suite of coupled control+datapath designs: parameterized wide-pointer FIFOs (16–64 bit), credit-based flow-control links, out-of-order scoreboards, and pipelined forwarding units.
2. **Target:** Close wide-pointer/credit properties where both standalone bit-level `ic3-mt` and standalone word-level `ic3sa` time out at 300 s, with `0` unsound verdicts and `100%` replay-verified witnesses.
