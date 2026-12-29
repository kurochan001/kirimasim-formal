# `Orbit-IC3` Benchmarks

## Reproduction

```sh
cargo test -p informal-orbit
cargo run -p informal-orbit --example orbit_demo
```

## Target Metrics (`RFC-001`)

| Metric | Baseline (`ic3-mt`) | `Orbit-IC3` Target |
| :--- | :---: | :---: |
| SAT generalizations across $N$-slot symmetric IP | $O(N)$ or $O(N^2)$ | $O(1)$ per orbit class |
| Speedup on $N \ge 16$ FIFO/CAM/ROB safety | `1.0x` | `5x – 20x` (`0` Certifaiger rejections) |
