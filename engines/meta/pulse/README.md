# `Pulse` (`informal-pulse`)

**Paper Name:** `Pulse` · **CLI / Bench ID:** `pulse` · **Crate:** `informal-pulse` · **Spec:** [RFC-006](../../../docs/rfcs/RFC-006-pulse.md)

`Pulse` is an online progress-telemetry portfolio controller that replaces fixed wave timers with closed-loop scheduling over live solver progress (IC3 frame velocity, active obligations, BMC depth) and memory-slope telemetry.

## Quick Usage

- **In InFormal portfolios:** set `INFORMAL_PULSE=1` (and optionally `INFORMAL_PULSE_TRACE=1` to emit deterministic JSONL scheduling traces).
- **As a standalone Rust crate:** depend on `informal-pulse` (`engines/meta/pulse`) and drive `PulseController::tick(now_ms, max_slots)` from your own solver harness (see `examples/pulse_sim.rs`).

```sh
cargo run -p informal-pulse --example pulse_sim
cargo test -p informal-pulse
```

## Soundness & TCB

`Pulse` only schedules, cancels, and promotes engine workers. It has **zero Trusted Computing Base (TCB) impact** — every winning verdict is still verified on the un-preprocessed model and exported to Certifaiger / `aigsim` / `BtorSim`.
