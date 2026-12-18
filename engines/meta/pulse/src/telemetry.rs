//! Per-worker progress and resource telemetry primitives for `Pulse`.

use serde::{Deserialize, Serialize};

/// Scheduling role used by [`crate::PulseController`] to prioritize retention
/// and escalation decisions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EngineRole {
    /// Core unbounded safety workhorses (`ic3-mt`, `ic3`, `orbit`, `split`).
    Primary,
    /// Complementary provers (`kind`, `kind-ic3`, `wkind`).
    Secondary,
    /// High-variance specialists (`gla`, `imc`, `car`, `bcar`, `bdd`, `ic3-inn`, `ic3sa`).
    Specialist,
    /// Bounded bug hunters and fuzzers (`bmc`, `bmc-10`, `bmc-65`, `swarm`, `wbmc`).
    BugHunter,
}

impl EngineRole {
    /// Classify an engine name (supports both bare IDs and legacy `informal-*` names).
    pub fn classify(name: &str) -> Self {
        let bare = name.strip_prefix("informal-").unwrap_or(name);
        match bare {
            "ic3-mt" | "ic3" | "ic3-cadical" | "orbit" | "split" | "cone" => Self::Primary,
            "kind" | "kind-ic3" | "kind-inv" | "wkind" | "klive" | "rlive" => Self::Secondary,
            "bmc" | "bmc-10" | "bmc-65" | "bmc-s10" | "bmc-s65" | "swarm" | "ic3-sim" | "wbmc" => {
                Self::BugHunter
            }
            _ => Self::Specialist,
        }
    }
}

/// Live progress and memory telemetry tracked for one portfolio worker.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct WorkerTelemetry {
    pub engine: String,
    pub role: EngineRole,
    pub slots: usize,
    pub started_ms: u64,
    pub last_progress_ms: u64,
    pub bound: u32,
    pub progressed: bool,
    pub obligations: u32,
    pub rss_mb: f64,
    pub last_rss_ms: u64,
    /// Exponentially smoothed memory growth rate (MB/s).
    pub rss_slope_mb_per_sec: f64,
    pub active: bool,
    pub suspended: bool,
}

impl WorkerTelemetry {
    /// Create initial telemetry when a worker starts at `now_ms`.
    pub fn new(engine: impl Into<String>, slots: usize, now_ms: u64) -> Self {
        let engine = engine.into();
        let role = EngineRole::classify(&engine);
        Self {
            engine,
            role,
            slots: slots.max(1),
            started_ms: now_ms,
            last_progress_ms: now_ms,
            bound: 0,
            progressed: false,
            obligations: 0,
            rss_mb: 0.0,
            last_rss_ms: now_ms,
            rss_slope_mb_per_sec: 0.0,
            active: true,
            suspended: false,
        }
    }

    /// Record a new progress heartbeat (`bound` = IC3 frame / BMC depth).
    pub fn record_progress(&mut self, now_ms: u64, bound: Option<u32>, obligations: Option<u32>) {
        if let Some(b) = bound {
            if !self.progressed || b > self.bound {
                self.bound = b;
                self.progressed = true;
                self.last_progress_ms = now_ms;
            }
        }
        if let Some(ob) = obligations {
            self.obligations = ob;
        }
    }

    /// Record a new RSS sample (in MB) and update the smoothed growth slope.
    pub fn record_rss(&mut self, now_ms: u64, rss_mb: f64) {
        if now_ms > self.last_rss_ms && self.rss_mb > 0.0 {
            let dt_secs = (now_ms - self.last_rss_ms) as f64 / 1000.0;
            let inst_slope = (rss_mb - self.rss_mb) / dt_secs;
            // Smooth with alpha = 0.5 to avoid single-tick GC/allocation jitter.
            self.rss_slope_mb_per_sec = if self.rss_slope_mb_per_sec == 0.0 {
                inst_slope
            } else {
                0.5 * inst_slope + 0.5 * self.rss_slope_mb_per_sec
            };
        }
        self.rss_mb = rss_mb;
        self.last_rss_ms = now_ms;
    }

    /// Milliseconds elapsed since the last monotonic progress update.
    pub fn stalled_ms(&self, now_ms: u64) -> u64 {
        now_ms.saturating_sub(self.last_progress_ms)
    }

    /// Projected RSS (in MB) `horizon_secs` from now using non-negative growth slope.
    pub fn projected_rss_mb(&self, horizon_secs: f64) -> f64 {
        self.rss_mb + self.rss_slope_mb_per_sec.max(0.0) * horizon_secs.max(0.0)
    }
}
