//! Minimal standalone simulation showing how any formal tool drives `informal-pulse`.

use informal_pulse::{PulseController, PulsePolicy};

fn main() {
    let mut pulse = PulseController::new(PulsePolicy {
        mem_budget_mb: Some(4_096.0),
        niche_probe_ms: 5_000,
        primary_stall_ms: 10_000,
        trace_enabled: true,
        ..PulsePolicy::default()
    });

    pulse.register_active("ic3-mt", 4, 0);
    pulse.register_active("bdd", 1, 0);
    pulse.register_reserve("gla", 1);

    for t_ms in (1_000..=12_000).step_by(1_000) {
        if t_ms <= 2_000 {
            pulse.record_progress("ic3-mt", t_ms, Some((t_ms / 1_000) as u32), Some(32));
        }
        let actions = pulse.tick(t_ms, 5);
        for act in actions {
            println!("t={t_ms}ms -> {act:?}");
        }
    }
    println!("\nJSONL trace:\n{}", pulse.to_jsonl());
}
