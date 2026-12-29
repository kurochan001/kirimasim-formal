# `Split-IC3` Benchmarks

Follows [engines/BENCHMARKING.md](../../BENCHMARKING.md).

## Target Benchmark Families

1. **Wide-Pointer FIFOs (16/32/64-bit):** Coupled `empty`/`full` control FSMs with `wr_ptr - rd_ptr == cnt` invariants.
2. **Credit-Based Flow-Control Links:** Valid/ready handshake FSMs coupled to wide credit accumulators.
3. **Pipelined Forwarding / Scoreboard Units:** Control stall/flush logic bridged to wide tag comparators (`rd_tag == wr_tag`).

## Reported Metrics

- `control_states` / `datapath_states` / `interface_preds`: Partition statistics.
- `refinement_rounds`: Number of spurious datapath CEXs refined before convergence.
- `proved_predicates`: Count and descriptions of inductively proved relational predicates injected into the control abstraction.
- `concretized_states`: Number of datapath states pulled back into the concrete cone (ideally `0`).
- `certified`: Whether the final verdict passed independent `certify::check` / `certify::replay_unsafe`.
