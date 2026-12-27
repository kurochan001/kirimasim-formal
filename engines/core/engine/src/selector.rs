//! Declarative, capability-driven portfolio routing over Btor2 and AIGER model features.
//!
//! Engines declare their domain, algorithmic kind, array/liveness support,
//! effort floor, state-bit ceiling, and multi-worker / deep-step properties via
//! [`crate::Capabilities`]. Routing decisions inspect only those capabilities
//! and [`informal_ir::Features`] — never hardcoded engine names — so new engines
//! participate automatically when registered.

pub use crate::learned::PortfolioPlan;
use crate::learned::{self, base_priority, wave1_delay};
use crate::portfolio::{self, ScheduleConfig, ScheduledEngine};
use crate::{Effort, Engine, EngineDomain, EngineKind, ModelFormat};
use informal_ir::Features;
use std::collections::HashSet;
use std::io::Read;
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

/// Select the eligible subset of `engines` for `btor_text` at [`Effort::Standard`].
pub fn select_for_btor(
    engines: &[Arc<dyn Engine>],
    btor_text: &str,
    explicit_filter: bool,
) -> Vec<Arc<dyn Engine>> {
    select_for_btor_with_effort(engines, btor_text, explicit_filter, Effort::Standard)
}

/// Select the eligible subset of `engines` for `btor_text` at `effort`.
pub fn select_for_btor_with_effort(
    engines: &[Arc<dyn Engine>],
    btor_text: &str,
    explicit_filter: bool,
    effort: Effort,
) -> Vec<Arc<dyn Engine>> {
    let Ok(m) = informal_ir::parse(btor_text) else {
        return engines.to_vec();
    };
    let f = Features::of(&m);
    select_for_features(engines, &f, explicit_filter, effort)
}

/// Extract structural [`Features`] from the header line of an AIGER file
/// (`aag`/`aig M I L O A [B C J F]`). Every latch is 1 state bit; outputs count
/// as bad states when no AIGER 1.9 bad section is present.
pub fn aiger_features(bytes: &[u8]) -> Option<Features> {
    let end = bytes
        .iter()
        .position(|&b| b == b'\n')
        .unwrap_or(bytes.len());
    let head = std::str::from_utf8(&bytes[..end])
        .ok()?
        .trim_end_matches('\r');
    let mut it = head.split_whitespace();
    if !matches!(it.next()?, "aag" | "aig") {
        return None;
    }
    let n: Vec<usize> = it.map(|x| x.parse().ok()).collect::<Option<_>>()?;
    let at = |i: usize| n.get(i).copied().unwrap_or(0);
    let (inputs, latches, outputs, ands) = (at(1), at(2), at(3), at(4));
    let bad = if at(5) > 0 { at(5) } else { outputs };
    Some(Features {
        nodes: inputs + latches + ands,
        inputs,
        states: latches,
        state_bits: latches as u64,
        bad,
        constraints: at(6),
        justice: at(7),
        fair: at(8),
        max_width: 1,
        ..Default::default()
    })
}

/// Select the eligible subset of `engines` for AIGER `bytes` (header prefix is
/// sufficient) at `effort`.
pub fn select_for_aiger_bytes(
    engines: &[Arc<dyn Engine>],
    bytes: &[u8],
    explicit_filter: bool,
    effort: Effort,
) -> Vec<Arc<dyn Engine>> {
    let Some(f) = aiger_features(bytes) else {
        return engines.to_vec();
    };
    select_for_features(engines, &f, explicit_filter, effort)
}

/// Format-aware structural routing for any Btor2 or AIGER model file on disk.
///
/// Filters to engines supporting `format`, extracts features (reading only the
/// header line for AIGER models), and applies [`select_for_features`].
pub fn select_for_model(
    engines: &[Arc<dyn Engine>],
    path: &Path,
    format: ModelFormat,
    explicit_filter: bool,
    effort: Effort,
) -> Vec<Arc<dyn Engine>> {
    let fmt_ok: Vec<_> = engines
        .iter()
        .filter(|e| e.capabilities().formats.contains(&format))
        .cloned()
        .collect();
    if fmt_ok.is_empty() {
        return Vec::new();
    }
    match format {
        ModelFormat::Btor2 => match std::fs::read_to_string(path) {
            Ok(text) => select_for_btor_with_effort(&fmt_ok, &text, explicit_filter, effort),
            Err(_) => fmt_ok,
        },
        ModelFormat::Aiger => {
            let mut buf = [0u8; 512];
            let Ok(mut f) = std::fs::File::open(path) else {
                return fmt_ok;
            };
            let Ok(n) = f.read(&mut buf) else {
                return fmt_ok;
            };
            select_for_aiger_bytes(&fmt_ok, &buf[..n], explicit_filter, effort)
        }
    }
}

/// Filter `pool` by `pred`, falling back to `pool` unchanged when no engine
/// satisfies `pred`.
fn keep_or_fallback(
    pool: Vec<Arc<dyn Engine>>,
    pred: impl Fn(&Arc<dyn Engine>) -> bool,
) -> Vec<Arc<dyn Engine>> {
    let next: Vec<_> = pool.iter().filter(|e| pred(e)).cloned().collect();
    if next.is_empty() {
        pool
    } else {
        next
    }
}

/// Select the eligible subset of `engines` from extracted structural [`Features`].
///
/// Routing policy:
/// - **Liveness (`justice > 0`)**: keeps liveness-capable engines (`caps.liveness`);
///   under auto-routing applies `max_state_bits` and `min_effort <= effort`.
/// - **Safety (`justice == 0`)**: drops liveness-only engines (`kind == Liveness`).
///   When `explicit_filter` is set, returns that set verbatim.
/// - **Arrays (`array_states > 0 || has_arrays`)**: routes to array-capable engines
///   (`caps.arrays`), applying `min_effort <= effort` with non-empty fallback.
/// - **State-bit cap & effort floor**: drops engines with `max_state_bits < state_bits`
///   or `min_effort > effort` (each with non-empty fallback).
/// - **Combinational (`states == 0`)**: keeps lightweight 1-step BMC, k-induction,
///   and generic `Other` engines, avoiding multi-worker IC3 spin-up.
/// - **Sequential shedding**: when a multi-worker bit-level IC3 engine is active,
///   sheds its redundant low-effort single-worker bit-level IC3 peer; sheds
///   `deep_step` BMC on tiny (`state_bits <= 16`) or arithmetic-heavy cones.
pub fn select_for_features(
    engines: &[Arc<dyn Engine>],
    f: &Features,
    explicit_filter: bool,
    effort: Effort,
) -> Vec<Arc<dyn Engine>> {
    if f.justice > 0 {
        let live: Vec<_> = engines
            .iter()
            .filter(|e| e.capabilities().liveness)
            .cloned()
            .collect();
        if live.is_empty() {
            return engines.to_vec();
        }
        if explicit_filter {
            return live;
        }
        let capped = keep_or_fallback(live, |e| {
            e.capabilities()
                .max_state_bits
                .is_none_or(|max| f.state_bits <= max)
        });
        return keep_or_fallback(capped, |e| e.capabilities().min_effort <= effort);
    }

    let base: Vec<_> = engines
        .iter()
        .filter(|e| e.capabilities().kind != EngineKind::Liveness)
        .cloned()
        .collect();
    if explicit_filter {
        return base;
    }

    if f.array_states > 0 || f.has_arrays {
        let arr: Vec<_> = base
            .iter()
            .filter(|e| e.capabilities().arrays)
            .cloned()
            .collect();
        if !arr.is_empty() {
            let capped = keep_or_fallback(arr, |e| {
                e.capabilities()
                    .max_state_bits
                    .is_none_or(|max| f.state_bits <= max)
            });
            return keep_or_fallback(capped, |e| e.capabilities().min_effort <= effort);
        }
    }

    let cur = keep_or_fallback(base, |e| {
        e.capabilities()
            .max_state_bits
            .is_none_or(|max| f.state_bits <= max)
    });
    let cur = keep_or_fallback(cur, |e| e.capabilities().min_effort <= effort);

    if effort == Effort::Low {
        return cur;
    }

    if f.states == 0 {
        return keep_or_fallback(cur, |e| {
            let c = e.capabilities();
            (c.kind == EngineKind::Bmc && !c.deep_step && c.min_effort <= Effort::Low)
                || c.kind == EngineKind::KInduction
                || c.kind == EngineKind::Other
        });
    }

    let has_multi_bit_ic3 = cur.iter().any(|e| {
        let c = e.capabilities();
        c.domain == EngineDomain::BitLevel && c.kind == EngineKind::Ic3 && c.multi_worker
    });
    let arith_heavy = f.arith_ops >= 8 && f.max_width >= 16;
    let tiny_state = f.state_bits <= 16;

    keep_or_fallback(cur, |e| {
        let c = e.capabilities();
        if has_multi_bit_ic3
            && c.domain == EngineDomain::BitLevel
            && c.kind == EngineKind::Ic3
            && !c.multi_worker
            && c.min_effort <= Effort::Low
        {
            return false;
        }
        if c.deep_step && (tiny_state || arith_heavy) {
            return false;
        }
        true
    })
}

/// Build a complete staged-wave [`PortfolioPlan`] from structural [`Features`].
///
/// - Under `explicit_filter`, returns [`select_for_features`] verbatim in Wave 0
///   with [`ScheduleConfig::unlimited`].
/// - For liveness (`justice > 0`), stages native provers (`klive`, `rlive`) and
///   one lightweight lasso finder in Wave 0, one `l2s` IC3 prover in Wave 1
///   (single-worker when `slot_cap <= 2`, multi-worker when `slot_cap >= 3`),
///   and remaining `l2s` fallback engines in Wave 2 with elevated `shed_rank`.
/// - Under `Effort::Low` or array/combinational cones, preserves hard
///   capability routing in Wave 0 ordered by fallback priority.
/// - For sequential safety models at `Standard+`, delegates to the Phase 3
///   learned Ridge ranker (`INFORMAL_SELECTOR=rules` falls back to static rules).
pub fn plan_for_features(
    engines: &[Arc<dyn Engine>],
    f: &Features,
    explicit_filter: bool,
    effort: Effort,
    timeout: Duration,
) -> PortfolioPlan {
    plan_for_features_with_slots(engines, f, explicit_filter, effort, timeout, None)
}

/// [`plan_for_features`] with an optional caller-imposed per-property slot cap
/// (used by parallel multi-property proving to keep each property's portfolio
/// within its share of host CPU slots).
pub fn plan_for_features_with_slots(
    engines: &[Arc<dyn Engine>],
    f: &Features,
    explicit_filter: bool,
    effort: Effort,
    timeout: Duration,
    max_slots_override: Option<usize>,
) -> PortfolioPlan {
    if explicit_filter {
        let chosen = select_for_features(engines, f, true, effort);
        let config = if f.nodes >= 1_500_000 {
            let host_cfg = ScheduleConfig::default_for_host();
            ScheduleConfig::with_slots(learned::size_aware_slot_cap(host_cfg.max_slots, f, effort))
        } else {
            ScheduleConfig::unlimited()
        };
        return PortfolioPlan {
            schedule: chosen.into_iter().map(ScheduledEngine::immediate).collect(),
            config,
        };
    }
    let mut host_cfg = ScheduleConfig::default_for_host();
    if let Some(slots) = max_slots_override {
        host_cfg.max_slots = if host_cfg.max_slots == 0 {
            slots
        } else {
            host_cfg.max_slots.min(slots)
        };
    }
    if f.justice > 0 {
        return plan_liveness(engines, f, effort, timeout, host_cfg);
    }
    if effort == Effort::Low || f.array_states > 0 || f.has_arrays || f.states == 0 {
        let mut wave0 = select_for_features(engines, f, false, effort);
        wave0.sort_by_key(|e| base_priority(e, f));
        return PortfolioPlan {
            schedule: wave0.into_iter().map(ScheduledEngine::immediate).collect(),
            config: host_cfg,
        };
    }

    let cap = learned::size_aware_slot_cap(host_cfg.max_slots, f, effort);
    if learned::enabled() {
        return learned::plan_sequential_safety(engines, f, effort, timeout, cap);
    }

    let config = ScheduleConfig::with_slots(cap);
    let mut wave0 = select_for_features(engines, f, false, effort);
    if !portfolio::staged_enabled() {
        return PortfolioPlan {
            schedule: wave0.into_iter().map(ScheduledEngine::immediate).collect(),
            config,
        };
    }
    wave0.sort_by_key(|e| base_priority(e, f));
    let mut seen: HashSet<String> = wave0.iter().map(|e| e.name().to_string()).collect();
    let mut schedule: Vec<ScheduledEngine> =
        wave0.into_iter().map(ScheduledEngine::immediate).collect();
    if effort == Effort::Standard {
        let mut reserves: Vec<Arc<dyn Engine>> =
            select_for_features(engines, f, false, Effort::High)
                .into_iter()
                .filter(|e| !seen.contains(e.name()))
                .collect();
        reserves.sort_by_key(|e| base_priority(e, f));
        let delay = wave1_delay(timeout);
        for e in reserves {
            if seen.insert(e.name().to_string()) {
                schedule.push(ScheduledEngine::delayed(e, delay));
            }
        }
    }
    PortfolioPlan { schedule, config }
}

fn liveness_wave_delays(timeout: Duration) -> (Duration, Duration) {
    let w1 = if timeout >= Duration::from_secs(5) {
        (timeout / 10).clamp(Duration::from_millis(1500), Duration::from_secs(2))
    } else {
        (timeout / 3)
            .max(Duration::from_millis(100))
            .min(Duration::from_millis(1500))
    };
    let w2 = if timeout >= Duration::from_secs(10) {
        (w1 * 2).max(Duration::from_secs(4))
    } else {
        (w1 * 2).max(w1 + Duration::from_millis(100))
    };
    (w1, w2)
}

fn liveness_wave2_priority(e: &Arc<dyn Engine>) -> u8 {
    let c = e.capabilities();
    match c.kind {
        EngineKind::KInduction => 0,
        EngineKind::Hybrid => 1,
        EngineKind::Car => 2,
        EngineKind::Ic3 => 3,
        EngineKind::Interpolation => 4,
        EngineKind::Bdd => 5,
        EngineKind::Swarm => 6,
        EngineKind::Bmc => 7,
        _ => 8,
    }
}

fn elevate_shed_rank(e: &Arc<dyn Engine>, floor: u32) -> Option<u32> {
    let base = e.shed_rank();
    if base == 0 {
        None
    } else {
        Some(base.max(floor))
    }
}

fn liveness_wave2_shed_rank(e: &Arc<dyn Engine>) -> Option<u32> {
    let c = e.capabilities();
    let floor = match c.kind {
        EngineKind::Bdd | EngineKind::Interpolation | EngineKind::Swarm => 8,
        EngineKind::Bmc if c.deep_step => 8,
        _ => 6,
    };
    elevate_shed_rank(e, floor)
}

fn plan_liveness(
    engines: &[Arc<dyn Engine>],
    f: &Features,
    effort: Effort,
    timeout: Duration,
    host_cfg: ScheduleConfig,
) -> PortfolioPlan {
    let mut pool = select_for_features(engines, f, false, effort);
    if !portfolio::staged_enabled() {
        pool.sort_by_key(|e| base_priority(e, f));
        return PortfolioPlan {
            schedule: pool.into_iter().map(ScheduledEngine::immediate).collect(),
            config: host_cfg,
        };
    }

    let (w1_delay, w2_delay) = liveness_wave_delays(timeout);
    let mut seen: HashSet<String> = HashSet::new();
    let mut schedule: Vec<ScheduledEngine> = Vec::new();

    // Wave 0 (t = 0s): native non-l2s liveness provers (klive, rlive) + 1 lightweight lasso finder (bmc).
    let mut native: Vec<Arc<dyn Engine>> = pool
        .iter()
        .filter(|e| e.capabilities().kind == EngineKind::Liveness)
        .cloned()
        .collect();
    native.sort_by_key(|e| (e.capabilities().min_effort, e.name().to_string()));
    for e in native {
        if seen.insert(e.name().to_string()) {
            schedule.push(ScheduledEngine::immediate(e));
        }
    }

    let light_bmc = pool
        .iter()
        .find(|e| {
            let c = e.capabilities();
            c.kind == EngineKind::Bmc && !c.deep_step && c.min_effort <= Effort::Low
        })
        .or_else(|| {
            pool.iter().find(|e| {
                let c = e.capabilities();
                c.kind == EngineKind::Bmc && !c.deep_step
            })
        })
        .cloned();
    if let Some(e) = light_bmc {
        if seen.insert(e.name().to_string()) {
            schedule.push(ScheduledEngine::immediate(e));
        }
    }

    // Wave 1 (delayed +1.5s..2s): 1 primary l2s IC3 prover
    // (single-worker IC3 when slot_cap <= 2, multi-worker IC3 when slot_cap >= 3 or unlimited).
    let prefer_single = host_cfg.max_slots > 0 && host_cfg.max_slots <= 2;
    let primary_ic3 = if prefer_single {
        pool.iter()
            .find(|e| {
                let c = e.capabilities();
                c.kind == EngineKind::Ic3
                    && !c.multi_worker
                    && c.min_effort <= Effort::Low
                    && !seen.contains(e.name())
            })
            .or_else(|| {
                pool.iter().find(|e| {
                    let c = e.capabilities();
                    c.kind == EngineKind::Ic3 && !c.multi_worker && !seen.contains(e.name())
                })
            })
            .or_else(|| {
                pool.iter()
                    .find(|e| e.capabilities().kind == EngineKind::Ic3 && !seen.contains(e.name()))
            })
            .cloned()
    } else {
        pool.iter()
            .find(|e| {
                let c = e.capabilities();
                c.kind == EngineKind::Ic3 && c.multi_worker && !seen.contains(e.name())
            })
            .or_else(|| {
                pool.iter().find(|e| {
                    let c = e.capabilities();
                    c.kind == EngineKind::Ic3
                        && !c.multi_worker
                        && c.min_effort <= Effort::Low
                        && !seen.contains(e.name())
                })
            })
            .or_else(|| {
                pool.iter()
                    .find(|e| e.capabilities().kind == EngineKind::Ic3 && !seen.contains(e.name()))
            })
            .cloned()
    };

    let mut skip_peers: HashSet<String> = HashSet::new();
    if let Some(e) = primary_ic3 {
        let wave1_t = if schedule.is_empty() {
            Duration::ZERO
        } else {
            w1_delay
        };
        let mut entry = ScheduledEngine::delayed(e.clone(), wave1_t);
        if let Some(rank) = elevate_shed_rank(&e, 4) {
            entry = entry.with_shed_rank(rank);
        }
        seen.insert(e.name().to_string());
        schedule.push(entry);

        // Skip the unselected sibling IC3 (ic3-mt when slot-capped, or redundant
        // low-effort single-worker ic3 when ic3-mt was selected), while keeping
        // high-effort IC3 variants (e.g. ic3-inn) eligible for Wave 2.
        for peer in &pool {
            if seen.contains(peer.name()) {
                continue;
            }
            let c = peer.capabilities();
            if c.kind != EngineKind::Ic3 {
                continue;
            }
            if (prefer_single && c.multi_worker)
                || (!prefer_single && !c.multi_worker && c.min_effort <= Effort::Low)
            {
                skip_peers.insert(peer.name().to_string());
            }
        }
    }

    // Wave 2 (delayed further): remaining l2s fallback engines with elevated shed_rank
    // so heavy l2s/bdd/imc/swarm engines are shed first before native klive/rlive.
    let mut wave2: Vec<Arc<dyn Engine>> = pool
        .into_iter()
        .filter(|e| !seen.contains(e.name()) && !skip_peers.contains(e.name()))
        .collect();
    if effort == Effort::Standard {
        for e in select_for_features(engines, f, false, Effort::High) {
            if !seen.contains(e.name())
                && !skip_peers.contains(e.name())
                && !wave2.iter().any(|w| w.name() == e.name())
            {
                wave2.push(e);
            }
        }
    }
    wave2.sort_by_key(|e| (liveness_wave2_priority(e), e.name().to_string()));
    for e in wave2 {
        if seen.insert(e.name().to_string()) {
            let mut entry = ScheduledEngine::delayed(e.clone(), w2_delay);
            if let Some(rank) = liveness_wave2_shed_rank(&e) {
                entry = entry.with_shed_rank(rank);
            }
            schedule.push(entry);
        }
    }

    PortfolioPlan {
        schedule,
        config: host_cfg,
    }
}

/// Build a staged-wave portfolio schedule from structural [`Features`].
pub fn schedule_for_features(
    engines: &[Arc<dyn Engine>],
    f: &Features,
    explicit_filter: bool,
    effort: Effort,
    timeout: Duration,
) -> Vec<ScheduledEngine> {
    plan_for_features(engines, f, explicit_filter, effort, timeout).schedule
}

/// Complete staged-wave [`PortfolioPlan`] for a Btor2 model text.
pub fn plan_for_btor_with_effort(
    engines: &[Arc<dyn Engine>],
    btor_text: &str,
    explicit_filter: bool,
    effort: Effort,
    timeout: Duration,
) -> PortfolioPlan {
    plan_for_btor_with_effort_and_slots(engines, btor_text, explicit_filter, effort, timeout, None)
}

/// Complete staged-wave [`PortfolioPlan`] for a Btor2 model text with an optional
/// per-property slot cap override.
pub fn plan_for_btor_with_effort_and_slots(
    engines: &[Arc<dyn Engine>],
    btor_text: &str,
    explicit_filter: bool,
    effort: Effort,
    timeout: Duration,
    max_slots_override: Option<usize>,
) -> PortfolioPlan {
    let Ok(m) = informal_ir::parse(btor_text) else {
        return PortfolioPlan {
            schedule: engines
                .iter()
                .cloned()
                .map(ScheduledEngine::immediate)
                .collect(),
            config: if explicit_filter {
                ScheduleConfig::unlimited()
            } else {
                let mut cfg = ScheduleConfig::default_for_host();
                if let Some(slots) = max_slots_override {
                    cfg.max_slots = if cfg.max_slots == 0 {
                        slots
                    } else {
                        cfg.max_slots.min(slots)
                    };
                }
                cfg
            },
        };
    };
    let f = Features::of(&m);
    plan_for_features_with_slots(
        engines,
        &f,
        explicit_filter,
        effort,
        timeout,
        max_slots_override,
    )
}

/// Complete staged-wave [`PortfolioPlan`] for AIGER header `bytes`.
pub fn plan_for_aiger_bytes(
    engines: &[Arc<dyn Engine>],
    bytes: &[u8],
    explicit_filter: bool,
    effort: Effort,
    timeout: Duration,
) -> PortfolioPlan {
    let Some(f) = aiger_features(bytes) else {
        return PortfolioPlan {
            schedule: engines
                .iter()
                .cloned()
                .map(ScheduledEngine::immediate)
                .collect(),
            config: if explicit_filter {
                ScheduleConfig::unlimited()
            } else {
                ScheduleConfig::default_for_host()
            },
        };
    };
    plan_for_features(engines, &f, explicit_filter, effort, timeout)
}

/// Format-aware staged-wave [`PortfolioPlan`] for any Btor2 or AIGER model file.
pub fn plan_for_model(
    engines: &[Arc<dyn Engine>],
    path: &Path,
    format: ModelFormat,
    explicit_filter: bool,
    effort: Effort,
    timeout: Duration,
) -> PortfolioPlan {
    let fmt_ok: Vec<_> = engines
        .iter()
        .filter(|e| e.capabilities().formats.contains(&format))
        .cloned()
        .collect();
    let fallback = |pool: Vec<Arc<dyn Engine>>| PortfolioPlan {
        schedule: pool.into_iter().map(ScheduledEngine::immediate).collect(),
        config: if explicit_filter {
            ScheduleConfig::unlimited()
        } else {
            ScheduleConfig::default_for_host()
        },
    };
    if fmt_ok.is_empty() {
        return fallback(Vec::new());
    }
    match format {
        ModelFormat::Btor2 => match std::fs::read_to_string(path) {
            Ok(text) => plan_for_btor_with_effort(&fmt_ok, &text, explicit_filter, effort, timeout),
            Err(_) => fallback(fmt_ok),
        },
        ModelFormat::Aiger => {
            let mut buf = [0u8; 512];
            let Ok(mut f) = std::fs::File::open(path) else {
                return fallback(fmt_ok);
            };
            let Ok(n) = f.read(&mut buf) else {
                return fallback(fmt_ok);
            };
            plan_for_aiger_bytes(&fmt_ok, &buf[..n], explicit_filter, effort, timeout)
        }
    }
}

#[cfg(test)]
#[path = "selector_tests.rs"]
mod tests;
