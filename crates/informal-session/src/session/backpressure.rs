//! RSS-aware backpressure admission gate for parallel multi-property proving.
//!
//! When a process-wide memory budget (`set_prove_max_memory`) is active and
//! live usage reaches or exceeds 65% of the budget, [`AdmissionGate`] holds
//! back new concurrent property workers until an in-flight worker finishes (or
//! memory drops below the threshold), while always admitting at least one
//! worker (`in_flight == 0`) so forward progress is guaranteed.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

/// Memory-pressure backpressure threshold percentage (65% of configured budget).
pub(super) const BACKPRESSURE_PCT: u128 = 65;

/// Resolve `(concurrent_property_workers, per_property_portfolio_slot_cap)`
/// for a batch of `count` properties without oversubscribing host CPU cores.
/// In `auto` mode (`prove_parallel == 0`), liveness batches are capped to at
/// most 2 concurrent workers to prevent simultaneous `l2s` memory spikes.
pub(super) fn effective_parallel_workers(
    prove_parallel: usize,
    count: usize,
    has_liveness: bool,
) -> (usize, Option<usize>) {
    if count <= 1 || prove_parallel == 1 {
        return (1, None);
    }
    let cores = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(1);
    let host_slots = informal_engine::ScheduleConfig::default_for_host().max_slots;
    let effective_budget = if host_slots == 0 {
        cores.max(1)
    } else {
        host_slots
    };
    let workers = if prove_parallel == 0 {
        if cores <= 1 {
            1
        } else {
            let w = (effective_budget / 2).clamp(1, 4).min(count);
            if has_liveness {
                w.min(2)
            } else {
                w
            }
        }
    } else {
        prove_parallel.min(count).max(1)
    };
    if workers <= 1 {
        (1, None)
    } else {
        (workers, Some((effective_budget / workers).max(1)))
    }
}

pub(super) fn budget_for(batch_deadline: Option<Instant>, cap: Duration) -> Option<Duration> {
    match batch_deadline {
        None => Some(cap),
        Some(dl) => {
            let rem = dl.saturating_duration_since(Instant::now());
            (!rem.is_zero()).then(|| cap.min(rem))
        }
    }
}

/// Admission gate limiting concurrent target launches under memory pressure.
pub(super) struct AdmissionGate {
    in_flight: Mutex<usize>,
    cv: Condvar,
}

impl AdmissionGate {
    pub(super) fn new() -> Self {
        Self {
            in_flight: Mutex::new(0),
            cv: Condvar::new(),
        }
    }

    /// Acquire a dispatch permit using the live process memory reading.
    /// Returns `None` if `stop` is asserted or `batch_deadline` expires while waiting.
    pub(super) fn acquire<'a>(
        &'a self,
        stop: &AtomicBool,
        batch_deadline: Option<Instant>,
    ) -> Option<AdmissionPermit<'a>> {
        self.acquire_with(stop, batch_deadline, rss_pressure_high)
    }

    fn acquire_with<'a>(
        &'a self,
        stop: &AtomicBool,
        batch_deadline: Option<Instant>,
        is_high: impl Fn() -> bool,
    ) -> Option<AdmissionPermit<'a>> {
        let mut active = self.in_flight.lock().unwrap_or_else(|p| p.into_inner());
        loop {
            if stop.load(Ordering::SeqCst) || batch_deadline.is_some_and(|dl| Instant::now() >= dl)
            {
                return None;
            }
            if *active == 0 || !is_high() {
                *active += 1;
                return Some(AdmissionPermit { gate: self });
            }
            let (guard, _) = self
                .cv
                .wait_timeout(active, Duration::from_millis(25))
                .unwrap_or_else(|p| p.into_inner());
            active = guard;
        }
    }
}

/// RAII permit decremented automatically when a parallel property worker finishes.
pub(super) struct AdmissionPermit<'a> {
    gate: &'a AdmissionGate,
}

impl Drop for AdmissionPermit<'_> {
    fn drop(&mut self) {
        let mut active = self
            .gate
            .in_flight
            .lock()
            .unwrap_or_else(|p| p.into_inner());
        *active = active.saturating_sub(1);
        self.gate.cv.notify_all();
    }
}

pub(super) fn rss_pressure_high() -> bool {
    rss_pressure_exceeds(
        informal_engine::memory::usage_bytes(),
        informal_engine::memory::budget(),
    )
}

/// Pure threshold check: true when `budget > 0` and `usage >= 65% of budget`.
pub(super) fn rss_pressure_exceeds(usage: Option<u64>, budget: u64) -> bool {
    if budget == 0 {
        return false;
    }
    let Some(u) = usage else {
        return false;
    };
    u128::from(u) * 100 >= u128::from(budget) * BACKPRESSURE_PCT
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use std::sync::Arc;

    #[test]
    fn threshold_triggers_at_65_percent_of_active_budget() {
        assert!(!rss_pressure_exceeds(Some(u64::MAX), 0));
        assert!(!rss_pressure_exceeds(None, 1000));
        assert!(!rss_pressure_exceeds(Some(649), 1000));
        assert!(rss_pressure_exceeds(Some(650), 1000));
        assert!(rss_pressure_exceeds(Some(900), 1000));
    }

    #[test]
    fn auto_liveness_workers_capped_at_two() {
        let (live_w, _) = effective_parallel_workers(0, 10, true);
        assert!(
            live_w <= 2,
            "auto liveness workers must be <= 2, got {live_w}"
        );
        let (seq_w, seq_slots) = effective_parallel_workers(1, 10, true);
        assert_eq!((seq_w, seq_slots), (1, None));
        let (explicit_w, _) = effective_parallel_workers(3, 10, true);
        assert_eq!(explicit_w, 3);
    }

    #[test]
    fn gate_serializes_under_pressure_while_preserving_forward_progress() {
        let gate = Arc::new(AdmissionGate::new());
        let stop = Arc::new(AtomicBool::new(false));
        let concurrent = Arc::new(AtomicUsize::new(0));
        let peak = Arc::new(AtomicUsize::new(0));

        // Always report high memory pressure: workers must still complete one at a time.
        std::thread::scope(|sc| {
            for _ in 0..4 {
                let g = gate.clone();
                let st = stop.clone();
                let c = concurrent.clone();
                let p = peak.clone();
                sc.spawn(move || {
                    let _permit = g.acquire_with(&st, None, || true).expect("admitted");
                    let cur = c.fetch_add(1, Ordering::SeqCst) + 1;
                    p.fetch_max(cur, Ordering::SeqCst);
                    std::thread::sleep(Duration::from_millis(15));
                    c.fetch_sub(1, Ordering::SeqCst);
                });
            }
        });
        assert_eq!(peak.load(Ordering::SeqCst), 1);
    }
}
