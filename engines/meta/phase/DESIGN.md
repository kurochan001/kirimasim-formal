# `PhaseFold` Design Notes

## Architecture

- **`split.rs`** —
  - `detect_monotone_latches`: checks every `Init::Zero` latch for absorbing monotonicity ($r \wedge \neg r' \equiv \bot$) via SAT over `Unroll`.
  - `find_completion_depth`: finds the earliest depth $D \le D_{\max}$ where `init & T^D & !r_D` is UNSAT.
  - `solve_phase_split`: verifies Phase-0 bounded safety ($0 \le t \le D$), computes proved constant entry states at $t = D$ (over-approximating non-constant latches with `Init::Free`), proves Phase-1 steady-state safety via `Ic3`, and verifies the stitched invariant directly on the original AIG.
- **`fold.rs`** —
  - `fold_p_steps`: builds a $p$-step macro transition AIG with per-substep `bad` disjunction and `constraint` conjunction.
  - `verify_p_step_invariant`: checks $I(s_0) \implies \text{Inv}(s_0)$, $\text{Inv}(s_0) \wedge T^p \implies \text{Inv}(s_p)$, and $\text{Inv}(s_0) \wedge T^k \implies \neg \text{Bad}(s_k)$ for all $0 \le k < p$ on the original unfolded AIG.
  - `solve_period_p`: folds, runs `Ic3`, and certifies via `verify_p_step_invariant`.

## Optimization Changelog

- **`v0.4.0-dev`:** Initial `informal-phase` crate with SAT-verified monotone phase splitting and generalized period-$p$ ($p \ge 2$) folding + $p$-step unfolded verification.
