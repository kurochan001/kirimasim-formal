# `PolySEC` Benchmarks

Follows [engines/BENCHMARKING.md](../../BENCHMARKING.md).

## Target Benchmark Families

1. **Wide Multipliers & Fused MACs (16/32/64-bit):** Distributed vs. factored MACs (`(a + b) * c + d` vs `a*c + b*c + d`), Karatsuba/Booth partial-product rearrangements, and shift-add multipliers.
2. **Bit-Level Arithmetic Miter Cones:** Ripple-carry vs. Kogge-Stone/carry-lookahead adders and bit-blasted multipliers reduced directly from AIGs via $\sum 2^i s_i - \sum 2^i t_i \pmod{2^w}$.
3. **CRC & ECC Coding Cones:** Parallel vs. unrolled serial CRC-32 and Hamming/SECDED parity trees over $\text{GF}(2)$.
4. **Bug-Injected Mutants:** 1-bit multiplier and CRC mutations verifying `0` false equivalences and 100% concrete replay-verified CEXs.

## Metrics

- `domain`: `Gf2` or `ZMod2W { width }`.
- `rewrite_steps`: Number of reverse-topological polynomial reduction steps.
- `peak_terms`: Maximum monomial count during reduction.
- `certificate_verified` / `cex_verified`: Independent soundness check flags.
