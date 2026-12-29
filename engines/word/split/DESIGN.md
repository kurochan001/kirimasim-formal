# `Split-IC3` Design

Implements [RFC-002](../../../docs/rfcs/RFC-002-split-ic3.md).

## Architecture

| Module | Responsibility |
| --- | --- |
| `src/partition.rs` | Automatic `S_c` / `S_d` / `P_rel` partitioning (via `svmeta/v1` `extract_from_btor2`) and sound abstract Btor2 model construction. |
| `src/refine.rs` | Concrete CEX feasibility checking, template-guided relational predicate synthesis (`a == b`, `a - b == c`, control-predicate couplings, range bounds), and inductive soundness verification on the concrete model. |
| `src/solver.rs` | `solve_split_ic3` CEGAR loop coupling bit-level IC3 (`informal-bmc::ic3::Ic3`), lazy predicate injection, selective cone concretization fallback, and replay certification. |

## Refinement Pipeline

1. **Partition**: Classify each `Op::State` into `control_sids` or `datapath_sids`, and discover every comparator (`eq`, `neq`, `ult`, `ulte`, `ugt`, `ugte`) touching `datapath_sids` as an interface predicate wire.
2. **Abstract**: Build a compact Btor2 model keeping `control_sids` exact while turning `interface_preds` (and any unabstracted `datapath_sids` references) into fresh free inputs, constrained only by already-proved relational axioms.
3. **Solve Abstract**: Run bit-level `Ic3` on the abstract AIG.
   - If `Safe`: certify abstract invariant (`certify::check`) and return `Safe` (sound because every injected axiom was proved inductive on the concrete model).
   - If `Unsafe` at depth $k$: extract abstract trace and test feasibility on the concrete model.
4. **Concretize / Refine**:
   - If concrete model is `SAT` at depth $k$: replay-verify with `certify::replay_unsafe` and return `Unsafe { depth: Some(k) }`.
   - If concrete model is `UNSAT` (spurious datapath CEX):
     1. Synthesize candidate relational invariants over `(S_c, P_rel, S_d)` (init axioms, control-predicate equivalences/implications, predicate-predicate relations, and word-level difference invariants `a - b == c`).
     2. Prove each candidate inductively on the concrete model (init + consecution).
     3. Inject proved relational predicates into the abstract model; if no new template rules out the spurious CEX, concretize one datapath state cone involved in the spurious predicate to guarantee termination on finite bit-vectors.
