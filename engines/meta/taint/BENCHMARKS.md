# `TaintSlice` Benchmarks

## Reproduction & Differential Verification

```sh
cargo test -p informal-taint
cargo run -p informal-taint --example taint_demo
```

## Target Metrics (`RFC-007`)

| Metric | Baseline (Full 2-Copy) | `TaintSlice` Target |
| :--- | :---: | :---: |
| State-bit inflation on localized X/secret cones | `2.00x` | `1.05x – 1.25x` (`>= 3x` fewer added bits) |
| Equivalence agreement with full 2-copy | Reference | `100%` (`0` false safe / `0` false unsafe) |
