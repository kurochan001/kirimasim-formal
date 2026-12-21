# `informal-split` (`Split-IC3`)

Coupled control-bit / datapath-word co-proving IC3 ([RFC-002](../../../docs/rfcs/RFC-002-split-ic3.md)).

## Overview

`Split-IC3` partitions a word-level Btor2 transition system into:

- **Control state $S_c$**: 1-bit flags, FSM encodings, handshake states, and narrow control registers.
- **Datapath state $S_d$**: wide bit-vectors ($\ge 8$ bits), pointers, counters, and arithmetic cones.
- **Interface predicates $P_{\text{rel}}$**: RTL-native comparator wires bridging $S_d \to S_c$ (`wr_ptr == rd_ptr`, `cnt == 0`, `addr_a < limit`).

`Split-IC3` abstracts $S_d$ into sound over-approximating interface inputs, runs bit-level IC3 on the compact control abstraction, and lazily checks candidate counterexamples on the concrete word-level model. Whenever a counterexample is spurious, `Split-IC3` synthesizes and **inductively proves** missing relational predicates (`a == b`, `a - b == c`, `ctrl <-> pred`, `pred_i <-> pred_j`, range bounds, or 1-step transition axioms) and injects them back into the control abstraction.

## Quick Example

```bash
cargo run -p informal-split --example split_demo
```

## Soundness

- Abstracting $S_d$ is a sound over-approximation: every `Safe` verdict on the refined control abstraction implies `Safe` on the concrete model.
- Every synthesized relational predicate is independently proved inductive on the concrete model before injection.
- Every `Unsafe` verdict is concretized and replay-verified on the un-abstracted concrete AIG (`certify::replay_unsafe`).
