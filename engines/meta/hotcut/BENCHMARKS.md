# `HotCut` Benchmarks

Follows [engines/BENCHMARKING.md](../../BENCHMARKING.md).

## Evaluation Suites

1. **Helper-Lemma Synthesis:** Stalled FSM, arbiter, and FIFO safety properties where 1–3 pairwise mutex/implication invariants close IC3 immediately.
2. **Environment Assumption Recovery:** Under-constrained valid/ready handshake and illegal-opcode bus designs where `cluster_diverse_cex` must recover the exact missing interface `assume` in the top-3 proposals.

## Metrics

- `hot_cut_size`: Number of latches selected by CTI frequency ranking.
- `synthesized_helpers`: Number of independently certified inductive helper clauses.
- `diverse_cex_sampled`: Number of distinct replay-verified CEX trajectories collected.
- `top3_precision`: Fraction of ground-truth missing assumptions appearing in top-3 proposals.
