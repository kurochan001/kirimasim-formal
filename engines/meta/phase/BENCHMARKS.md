# `PhaseFold` Benchmarks

## Reproduction

```sh
cargo test -p informal-phase
cargo run -p informal-phase --example phase_demo
```

## Target Metrics (`RFC-004`)

| Metric | Baseline (`ic3-mt` + period-2 `fold_clock`) | `PhaseFold` Target |
| :--- | :---: | :---: |
| Boot/scrub-heavy RTL proofs (16–64 cycle init) | `1.0x` | `>= 5x` speedup |
| Period-$p$ ($p \in \{3, 4\}$) HWMCC / TDM models | Unfolded | Certified $p$-step proof (`0` rejections) |
