# `Swarm` & `IC3-Sim` Benchmarks

## Reproduction

```sh
cargo test -p informal-swarm
cargo run -p informal-swarm --example ic3_sim_demo
```

## Target Metrics (`RFC-005`)

| Metric | Baseline (`ic3-mt`) | `IC3-Sim` Target |
| :--- | :---: | :---: |
| False mined invariants pruned before SAT | `0%` | `>= 85%` via bit-parallel `RSimBank` |
| IC3 generalization SAT call reduction on protocols | `0%` | `>= 25%` (`0` Certifaiger rejections) |
