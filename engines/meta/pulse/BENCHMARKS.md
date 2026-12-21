# `Pulse` Benchmarks

## Baseline Target (`v0.2.1`, 649 HWMCC'24 + HWMCC'25 Models, 300 s / 14 GB)

| Configuration | Solved / 649 | Notes |
| :--- | ---: | :--- |
| `v0.2.1` static `inhouse` | 434 | Static staged waves (`learned.rs`) |
| `v0.2.1` static `core6p2` | 432 | Lean 6-engine core + delayed `gla`/`imc` |
| Virtual Best (`inhouse` + `core6` + `core6p2`) | 443 | `+9` models lost to static schedule contention |
| `v0.3.0` `Pulse` (`INFORMAL_PULSE=1`) | *Pending full Linux campaign* | Target: `>= 439/649`, `-20%` peak RSS, `0` OOMs |

## Reproduction Command

```sh
# Compare static schedule vs. Pulse online controller on the HWMCC sample or full suite
INFORMAL_PULSE=0 scripts/inhouse_sample.sh
INFORMAL_PULSE=1 INFORMAL_PULSE_TRACE=1 scripts/inhouse_sample.sh
```
