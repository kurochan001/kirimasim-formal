# `Cone-IC3` Benchmarks

## Reproduction

```sh
cargo test -p informal-cone
cargo run -p informal-cone --example cone_demo
```

## Target Metrics (`RFC-007`)

| Metric | Baseline (1-by-1 single-target) | `Cone-IC3` Target |
| :--- | :---: | :---: |
| Easy reachable covers retired before SAT | `0%` | `70% – 85%` (Phase-0 64-lane sim) |
| Wall-clock speedup on 200+ target block UNR | `1.0x` | `>= 5x` (`0` verdict discrepancies) |
