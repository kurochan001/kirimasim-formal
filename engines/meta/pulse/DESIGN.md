# `Pulse` Design Notes

## Architecture

- **`telemetry.rs`** — `EngineRole` classifier (`Primary`, `Secondary`, `Specialist`, `BugHunter`) and `WorkerTelemetry` tracker (monotonic progress bound, obligation watermarks, exponentially smoothed RSS slope in MB/s, and stall duration).
- **`controller.rs`** — `PulsePolicy` configuration, `PulseAction` (`Suspend`, `PromoteReserve`), deterministic `PulseEvent` trace records, and `PulseController::tick(now_ms, max_slots)`.

## Control Rules (Evaluated Per Tick)

1. **Projected OOM Guard:** If `mem_budget_mb` is configured and a worker's projected RSS at `now + oom_horizon_secs` (or aggregate portfolio RSS) breaches budget, suspend the highest-slope ballooning worker first (preferring non-primary workers when multiple are growing) before the OS/cgroup kills healthy provers.
2. **Niche Zero-Progress Retirement:** Any active `Specialist` (`gla`, `imc`, `car`, `bcar`, `bdd`, `ic3-inn`) that makes zero bound progress past `niche_probe_ms` is suspended so its CPU slots return to the pool.
3. **Primary-Stall Escalation:** When a `Primary` prover (`ic3-mt`, `ic3`) stalls for `>= primary_stall_ms` or hits `obligations >= obligation_blowup`, promote the next reserve specialist that fits within `max_slots` immediately instead of waiting for a fixed static delay.

## Optimization Changelog

- **`v0.3.0-dev`:** Initial `informal-pulse` crate, deterministic replay trace (`INFORMAL_PULSE_TRACE=1`), unit tests, standalone simulation example, and opt-in wiring into `informal-engine::portfolio::run_scheduled`.
