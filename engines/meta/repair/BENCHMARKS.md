# `DiffRepair` Benchmarks

## Reproduction

```sh
cargo test -p informal-repair
cargo run -p informal-repair --example repair_demo
```

## Target Metrics (`RFC-003`)

| Metric | Cold `ic3-mt` | `DiffRepair` Target |
| :--- | :---: | :---: |
| Clause retention across localized RTL edits | `0%` | `>= 80%` |
| Median proof-time speedup on PR regressions | `1.0x` | `>= 3x` (`0` unsound verdicts) |
