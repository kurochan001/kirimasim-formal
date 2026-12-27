//! Single-pass and two-pass (`Effort::Low` sweep followed by full-effort
//! convergence) target proof orchestration for [`Session::prove`], with
//! single-parse Btor2 COI pruning, lazy `.trace.btor2` emission, and bounded
//! parallel multi-property execution sharing one [`LemmaHub`].

use super::prove::{CheckOneOpts, CheckOneOutcome, LazyTrace};
use super::types::*;
use super::{
    concise_lowering_error, drop_assumptions, has_target, only_target, target_name, trace_model,
};
use crate::progress::Tracker;
use informal_engine::{Engine, LemmaHub, ScheduleConfig};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

struct PreparedTarget<'a> {
    path: PathBuf,
    lazy_trace: LazyTrace<'a>,
}

type PendingTarget<'a> = (usize, usize, PreparedTarget<'a>, Duration);

impl Session {
    fn prepare_target_btor<'a>(
        &self,
        i: usize,
        full_btor: &'a str,
        parsed_model: Option<&informal_ir::Model>,
        found: &[informal_svlang::RtlProperty],
    ) -> Result<PreparedTarget<'a>, String> {
        let in_rtl = self.props[i].rtl || self.props[i].copy_of.is_some();
        let check = self.check_name(i);
        if !in_rtl {
            self.check_names(&self.props[i].expr)?;
        }
        match found.iter().find(|f| target_name(&f.name) == check) {
            None if in_rtl => return Err("not in the model (inside a black box)".to_string()),
            None => return Err("not in the model (disabled)".to_string()),
            Some(f) => match (&f.unsupported, &f.error) {
                (Some(why), _) => return Err(format!("not supported yet: {why}")),
                (None, Some(e)) => return Err(e.clone()),
                (None, None) => {}
            },
        }
        let out = self.workdir.join(format!("prop_{i}.btor2"));
        // Remove any stale trace model so Proven/Unreachable never leave old trace files on disk.
        let _ = std::fs::remove_file(trace_model(&out));

        let task_of_prop = &self.props[i].task;
        let self_helpers: Vec<String> = self
            .props
            .iter()
            .filter(|p| {
                p.enabled
                    && p.kind == Kind::Assume
                    && &p.task == task_of_prop
                    && p.from_assert.as_deref() == Some(check.as_str())
            })
            .map(|p| target_name(&p.name))
            .collect();

        let per_model = if let Some(m) = parsed_model {
            let Some(pruned) = informal_ir::isolate_target_and_prune(m, &check, &self_helpers)
            else {
                return Err(format!("no check named {check} in the model"));
            };
            informal_ir::print(&pruned)
        } else {
            if !has_target(full_btor, &check) {
                return Err(format!("no check named {check} in the model"));
            }
            let (model, _) = informal_svlang::split_trace(full_btor);
            let mut iso = only_target(model, &check);
            if !self_helpers.is_empty() {
                iso = drop_assumptions(&iso, &self_helpers);
            }
            iso
        };

        std::fs::write(&out, per_model).map_err(|e| e.to_string())?;
        Ok(PreparedTarget {
            path: out,
            lazy_trace: LazyTrace {
                full_btor,
                keep: check,
                self_helpers,
            },
        })
    }

    fn normalize_outcome(
        &self,
        mut outcome: CheckOneOutcome,
        batch_deadline: Option<Instant>,
    ) -> (CheckOneOutcome, bool) {
        let halt = self.stop.load(Ordering::SeqCst);
        if matches!(outcome.status, Status::Undetermined { .. }) {
            if halt {
                outcome.status = Status::Undetermined {
                    reason: "stopped".into(),
                };
            } else if batch_deadline.is_some_and(|dl| Instant::now() >= dl) {
                outcome.status = Status::Undetermined {
                    reason: "total time limit".into(),
                };
            }
        }
        if let Some(st) = &mut outcome.stats {
            if matches!(
                outcome.status,
                Status::Undetermined { .. } | Status::Error { .. }
            ) {
                st.engine = None;
                if st.depth_kind != Some("bound") {
                    st.depth = st.max_bound;
                    st.depth_kind = st.max_bound.map(|_| "bound");
                }
            }
        }
        (outcome, halt)
    }

    fn apply_outcome(&mut self, i: usize, outcome: CheckOneOutcome) {
        self.props[i].status = outcome.status;
        self.props[i].trace = outcome.trace;
        self.props[i].engines = outcome.runs;
        self.props[i].stats = outcome.stats;
        self.props[i].certificate = outcome.certificate;
    }

    fn record_target_result(
        &mut self,
        i: usize,
        slot: usize,
        tracker: Option<&Tracker>,
        batch_deadline: Option<Instant>,
        outcome: CheckOneOutcome,
    ) -> bool {
        let (outcome, halt) = self.normalize_outcome(outcome, batch_deadline);
        if let Some(t) = tracker {
            t.finished(slot, &outcome.status, &outcome.runs);
        }
        self.apply_outcome(i, outcome);
        self.publish_snapshot();
        halt
    }

    /// Resolve `(concurrent_property_workers, per_property_portfolio_slot_cap)`
    /// for a batch of `count` properties without oversubscribing host CPU cores.
    fn effective_parallel_workers(&self, count: usize) -> (usize, Option<usize>) {
        if count <= 1 || self.prove_parallel == 1 {
            return (1, None);
        }
        let cores = std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1);
        let host_slots = ScheduleConfig::default_for_host().max_slots;
        let effective_budget = if host_slots == 0 {
            cores.max(1)
        } else {
            host_slots
        };
        let workers = if self.prove_parallel == 0 {
            if cores <= 1 {
                1
            } else {
                (effective_budget / 2).clamp(1, 4).min(count)
            }
        } else {
            self.prove_parallel.min(count).max(1)
        };
        if workers <= 1 {
            (1, None)
        } else {
            (workers, Some((effective_budget / workers).max(1)))
        }
    }

    /// The per-property loop of [`Self::prove`], supporting single-pass,
    /// two-pass (`Effort::Low` sweep -> `self.effort` convergence), and bounded
    /// parallel multi-property execution sharing one [`LemmaHub`].
    /// Returns `(targets_processed, stopped_by_user)`.
    pub(super) fn prove_targets(
        &mut self,
        targets: &[usize],
        lowered: Result<(&str, &[informal_svlang::RtlProperty]), &str>,
        engines: &[Arc<dyn Engine>],
        tracker: Option<&Tracker>,
        base: usize,
        batch_deadline: Option<Instant>,
    ) -> (usize, bool) {
        if let Err(full_err) = lowered {
            return self.record_task_lowering_error(targets, full_err, tracker, base);
        }
        let Ok((full_btor, found)) = lowered else {
            unreachable!()
        };
        let (engine_part, _) = informal_svlang::split_trace(full_btor);
        let parsed_model = informal_ir::parse(engine_part).ok().map(Arc::new);
        let lemma_hub = LemmaHub::is_enabled().then(|| Arc::new(LemmaHub::new()));
        let ctx = ProveTargetsCtx {
            full_btor,
            parsed_model: parsed_model.as_deref(),
            found,
            engines,
            tracker,
            base,
            batch_deadline,
            lemma_hub: lemma_hub.as_ref(),
        };
        let res = self.prove_targets_with_hub(targets, ctx);
        self.last_lemma_stats = lemma_hub.as_ref().map(|h| h.stats());
        if let Some(st) = &self.last_lemma_stats {
            if std::env::var_os("INFORMAL_IC3_STATS").is_some()
                && (st.published_standing > 0 || st.accepted > 0)
            {
                eprintln!(
                    "lemma_hub: published {} standing / {} frame, accepted {} / rejected {} (dedup {})",
                    st.published_standing,
                    st.published_frame,
                    st.accepted,
                    st.rejected,
                    st.deduplicated
                );
            }
        }
        res
    }

    /// Record a task-level lowering failure concisely across all targets in the
    /// task without spamming N duplicate console/log walls (the full diagnostic
    /// was already stored on `task.task_error` and logged once in `prove_task`).
    fn record_task_lowering_error(
        &mut self,
        targets: &[usize],
        full_err: &str,
        tracker: Option<&Tracker>,
        base: usize,
    ) -> (usize, bool) {
        let concise = concise_lowering_error(full_err);
        for (k, &i) in targets.iter().enumerate() {
            let in_rtl = self.props[i].rtl || self.props[i].copy_of.is_some();
            let message = if !in_rtl {
                match self.check_names(&self.props[i].expr) {
                    Err(name_err) => name_err,
                    Ok(()) => concise.clone(),
                }
            } else {
                concise.clone()
            };
            let status = Status::Error { message };
            if let Some(t) = tracker {
                t.finished_silent(base + k, &status, &[]);
            }
            self.apply_outcome(i, CheckOneOutcome::simple(status));
        }
        self.publish_snapshot();
        (targets.len(), false)
    }

    fn prove_targets_with_hub(
        &mut self,
        targets: &[usize],
        ctx: ProveTargetsCtx<'_>,
    ) -> (usize, bool) {
        let two_pass = match self.orchestration {
            Orchestration::Off => false,
            Orchestration::On => self.prove_bound.is_none(),
            Orchestration::Auto => {
                targets.len() > 1
                    && self.prove_bound.is_none()
                    && self.time_limit >= Duration::from_millis(400)
            }
        };
        let (workers, slot_cap) = self.effective_parallel_workers(targets.len());
        if !two_pass {
            if let Some(t) = ctx.tracker {
                t.set_phase(None);
            }
            if workers <= 1 {
                return self.run_single_pass_seq(targets, &ctx);
            }
            return self.run_single_pass_parallel(targets, &ctx, workers, slot_cap);
        }

        // Two-pass orchestration:
        // Pass 1 sweeps all targets at Effort::Low with a short per-property cap.
        if let Some(t) = ctx.tracker {
            t.set_phase(Some("sweep"));
        }
        let sweep_cap = (self.time_limit / 10)
            .max(Duration::from_millis(250).min(self.time_limit / 2))
            .min(Duration::from_secs(2));
        let (pending, reached, stopped) = if workers <= 1 {
            self.run_sweep_seq(targets, &ctx, sweep_cap)
        } else {
            self.run_sweep_parallel(targets, &ctx, sweep_cap, workers, slot_cap)
        };
        if stopped {
            for &(pk, pi, _, _) in &pending {
                self.mark_stopped(&[pi], ctx.tracker, ctx.base + pk);
            }
            return (reached, true);
        }

        // Pass 2 converges remaining undetermined targets at full `self.effort`.
        if !pending.is_empty() {
            if let Some(t) = ctx.tracker {
                t.set_phase(Some("converge"));
            }
            let (p2_workers, p2_slot_cap) = self.effective_parallel_workers(pending.len());
            if p2_workers <= 1 {
                return self.run_converge_seq(targets.len(), &pending, &ctx);
            }
            return self.run_converge_parallel(
                targets.len(),
                &pending,
                &ctx,
                p2_workers,
                p2_slot_cap,
            );
        }
        (targets.len(), false)
    }

    fn run_single_pass_seq(
        &mut self,
        targets: &[usize],
        ctx: &ProveTargetsCtx<'_>,
    ) -> (usize, bool) {
        for (k, &i) in targets.iter().enumerate() {
            let slot = ctx.base + k;
            if self.stop.load(Ordering::SeqCst) {
                return (k, true);
            }
            let Some(prop_timeout) = budget_for(ctx.batch_deadline, self.time_limit) else {
                self.mark_total_timeout(&targets[k..], ctx.tracker, ctx.base + k);
                return (targets.len(), false);
            };
            if let Some(t) = ctx.tracker {
                t.running(slot);
            }
            self.props[i].trace = None;
            let outcome =
                match self.prepare_target_btor(i, ctx.full_btor, ctx.parsed_model, ctx.found) {
                    Err(message) => CheckOneOutcome::simple(Status::Error { message }),
                    Ok(prep) => self.check_one_with(
                        i,
                        &prep.path,
                        CheckOneOpts {
                            engines: ctx.engines,
                            tracker: ctx.tracker.map(|t| (t, slot)),
                            effort: self.effort,
                            timeout: prop_timeout,
                            allow_bounded_promote: true,
                            lemma_hub: ctx.lemma_hub.cloned(),
                            lazy_trace: Some(prep.lazy_trace),
                            max_slots_override: None,
                        },
                    ),
                };
            if self.record_target_result(i, slot, ctx.tracker, ctx.batch_deadline, outcome) {
                return (k + 1, true);
            }
        }
        (targets.len(), false)
    }

    fn run_single_pass_parallel(
        &mut self,
        targets: &[usize],
        ctx: &ProveTargetsCtx<'_>,
        workers: usize,
        slot_cap: Option<usize>,
    ) -> (usize, bool) {
        for &i in targets {
            self.props[i].trace = None;
        }
        let next_idx = AtomicUsize::new(0);
        let outcomes: Mutex<Vec<Option<CheckOneOutcome>>> =
            Mutex::new((0..targets.len()).map(|_| None).collect());

        std::thread::scope(|sc| {
            let sess: &Session = self;
            for _ in 0..workers {
                let next_idx = &next_idx;
                let outcomes = &outcomes;
                sc.spawn(move || loop {
                    if sess.stop.load(Ordering::SeqCst) {
                        break;
                    }
                    let k = next_idx.fetch_add(1, Ordering::Relaxed);
                    if k >= targets.len() {
                        break;
                    }
                    let i = targets[k];
                    let slot = ctx.base + k;
                    let Some(prop_timeout) = budget_for(ctx.batch_deadline, sess.time_limit) else {
                        let outcome = CheckOneOutcome::simple(Status::Undetermined {
                            reason: "total time limit".into(),
                        });
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &outcome.status, &[]);
                        }
                        outcomes.lock().unwrap()[k] = Some(outcome);
                        continue;
                    };
                    if let Some(t) = ctx.tracker {
                        t.running(slot);
                    }
                    let raw = match sess.prepare_target_btor(
                        i,
                        ctx.full_btor,
                        ctx.parsed_model,
                        ctx.found,
                    ) {
                        Err(message) => CheckOneOutcome::simple(Status::Error { message }),
                        Ok(prep) => sess.check_one_with(
                            i,
                            &prep.path,
                            CheckOneOpts {
                                engines: ctx.engines,
                                tracker: ctx.tracker.map(|t| (t, slot)),
                                effort: sess.effort,
                                timeout: prop_timeout,
                                allow_bounded_promote: true,
                                lemma_hub: ctx.lemma_hub.cloned(),
                                lazy_trace: Some(prep.lazy_trace),
                                max_slots_override: slot_cap,
                            },
                        ),
                    };
                    let (norm, _) = sess.normalize_outcome(raw, ctx.batch_deadline);
                    if let Some(t) = ctx.tracker {
                        t.finished(slot, &norm.status, &norm.runs);
                    }
                    outcomes.lock().unwrap()[k] = Some(norm);
                });
            }
        });

        let stopped = self.stop.load(Ordering::SeqCst);
        let mut results = outcomes.into_inner().unwrap();
        for (k, &i) in targets.iter().enumerate() {
            if let Some(outcome) = results[k].take() {
                self.apply_outcome(i, outcome);
            } else if stopped {
                self.mark_stopped(&[i], ctx.tracker, ctx.base + k);
            } else {
                self.mark_total_timeout(&[i], ctx.tracker, ctx.base + k);
            }
        }
        self.publish_snapshot();
        (targets.len(), stopped)
    }

    fn run_sweep_seq<'a>(
        &mut self,
        targets: &[usize],
        ctx: &ProveTargetsCtx<'a>,
        sweep_cap: Duration,
    ) -> (Vec<PendingTarget<'a>>, usize, bool) {
        let mut pending: Vec<PendingTarget<'a>> = Vec::new();
        for (k, &i) in targets.iter().enumerate() {
            let slot = ctx.base + k;
            if self.stop.load(Ordering::SeqCst) {
                return (pending, k, true);
            }
            let cap = if self.props[i].bound.is_some() {
                self.time_limit
            } else {
                sweep_cap
            };
            let Some(p1_timeout) = budget_for(ctx.batch_deadline, cap) else {
                for &(pk, pi, _, _) in &pending {
                    self.mark_total_timeout(&[pi], ctx.tracker, ctx.base + pk);
                }
                self.mark_total_timeout(&targets[k..], ctx.tracker, ctx.base + k);
                return (Vec::new(), targets.len(), false);
            };
            if let Some(t) = ctx.tracker {
                t.running(slot);
            }
            self.props[i].trace = None;
            let prep = match self.prepare_target_btor(i, ctx.full_btor, ctx.parsed_model, ctx.found)
            {
                Err(message) => {
                    let _ = self.record_target_result(
                        i,
                        slot,
                        ctx.tracker,
                        ctx.batch_deadline,
                        CheckOneOutcome::simple(Status::Error { message }),
                    );
                    continue;
                }
                Ok(p) => p,
            };
            if self.props[i].bound.is_some() {
                let outcome = self.check_one_with(
                    i,
                    &prep.path,
                    CheckOneOpts {
                        engines: ctx.engines,
                        tracker: ctx.tracker.map(|t| (t, slot)),
                        effort: self.effort,
                        timeout: p1_timeout,
                        allow_bounded_promote: true,
                        lemma_hub: ctx.lemma_hub.cloned(),
                        lazy_trace: Some(prep.lazy_trace),
                        max_slots_override: None,
                    },
                );
                if self.record_target_result(i, slot, ctx.tracker, ctx.batch_deadline, outcome) {
                    return (pending, k + 1, true);
                }
                continue;
            }
            let t0 = Instant::now();
            let outcome = self.check_one_with(
                i,
                &prep.path,
                CheckOneOpts {
                    engines: ctx.engines,
                    tracker: ctx.tracker.map(|t| (t, slot)),
                    effort: Effort::Low,
                    timeout: p1_timeout,
                    allow_bounded_promote: false,
                    lemma_hub: ctx.lemma_hub.cloned(),
                    lazy_trace: Some(prep.lazy_trace.clone()),
                    max_slots_override: None,
                },
            );
            let spent = t0.elapsed();
            if self.stop.load(Ordering::SeqCst) {
                let _ =
                    self.record_target_result(i, slot, ctx.tracker, ctx.batch_deadline, outcome);
                return (pending, k + 1, true);
            }
            if !matches!(outcome.status, Status::Undetermined { .. }) {
                let _ =
                    self.record_target_result(i, slot, ctx.tracker, ctx.batch_deadline, outcome);
            } else {
                self.apply_outcome(i, outcome);
                if let Some(t) = ctx.tracker {
                    t.defer(slot);
                }
                pending.push((k, i, prep, spent));
            }
        }
        (pending, targets.len(), false)
    }

    fn run_sweep_parallel<'a>(
        &mut self,
        targets: &[usize],
        ctx: &ProveTargetsCtx<'a>,
        sweep_cap: Duration,
        workers: usize,
        slot_cap: Option<usize>,
    ) -> (Vec<PendingTarget<'a>>, usize, bool) {
        for &i in targets {
            self.props[i].trace = None;
        }
        enum SweepSlot<'a> {
            Settled(CheckOneOutcome),
            Deferred(CheckOneOutcome, PreparedTarget<'a>, Duration),
        }
        let next_idx = AtomicUsize::new(0);
        let slots: Mutex<Vec<Option<SweepSlot<'a>>>> =
            Mutex::new((0..targets.len()).map(|_| None).collect());

        std::thread::scope(|sc| {
            let sess: &Session = self;
            for _ in 0..workers {
                let next_idx = &next_idx;
                let slots = &slots;
                sc.spawn(move || loop {
                    if sess.stop.load(Ordering::SeqCst) {
                        break;
                    }
                    let k = next_idx.fetch_add(1, Ordering::Relaxed);
                    if k >= targets.len() {
                        break;
                    }
                    let i = targets[k];
                    let slot = ctx.base + k;
                    let bounded = sess.props[i].bound.is_some();
                    let cap = if bounded { sess.time_limit } else { sweep_cap };
                    let Some(p1_timeout) = budget_for(ctx.batch_deadline, cap) else {
                        let outcome = CheckOneOutcome::simple(Status::Undetermined {
                            reason: "total time limit".into(),
                        });
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &outcome.status, &[]);
                        }
                        slots.lock().unwrap()[k] = Some(SweepSlot::Settled(outcome));
                        continue;
                    };
                    if let Some(t) = ctx.tracker {
                        t.running(slot);
                    }
                    let prep = match sess.prepare_target_btor(
                        i,
                        ctx.full_btor,
                        ctx.parsed_model,
                        ctx.found,
                    ) {
                        Err(message) => {
                            let outcome = CheckOneOutcome::simple(Status::Error { message });
                            if let Some(t) = ctx.tracker {
                                t.finished(slot, &outcome.status, &[]);
                            }
                            slots.lock().unwrap()[k] = Some(SweepSlot::Settled(outcome));
                            continue;
                        }
                        Ok(p) => p,
                    };
                    let t0 = Instant::now();
                    let raw = sess.check_one_with(
                        i,
                        &prep.path,
                        CheckOneOpts {
                            engines: ctx.engines,
                            tracker: ctx.tracker.map(|t| (t, slot)),
                            effort: if bounded { sess.effort } else { Effort::Low },
                            timeout: p1_timeout,
                            allow_bounded_promote: bounded,
                            lemma_hub: ctx.lemma_hub.cloned(),
                            lazy_trace: Some(prep.lazy_trace.clone()),
                            max_slots_override: slot_cap,
                        },
                    );
                    let spent = t0.elapsed();
                    let (norm, halt) = sess.normalize_outcome(raw, ctx.batch_deadline);
                    if bounded || halt || !matches!(norm.status, Status::Undetermined { .. }) {
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &norm.status, &norm.runs);
                        }
                        slots.lock().unwrap()[k] = Some(SweepSlot::Settled(norm));
                    } else {
                        if let Some(t) = ctx.tracker {
                            t.defer(slot);
                        }
                        slots.lock().unwrap()[k] = Some(SweepSlot::Deferred(norm, prep, spent));
                    }
                });
            }
        });

        let stopped = self.stop.load(Ordering::SeqCst);
        let mut results = slots.into_inner().unwrap();
        let mut pending = Vec::new();
        for (k, &i) in targets.iter().enumerate() {
            match results[k].take() {
                Some(SweepSlot::Settled(outcome)) => self.apply_outcome(i, outcome),
                Some(SweepSlot::Deferred(outcome, prep, spent)) => {
                    self.apply_outcome(i, outcome);
                    pending.push((k, i, prep, spent));
                }
                None if stopped => self.mark_stopped(&[i], ctx.tracker, ctx.base + k),
                None => self.mark_total_timeout(&[i], ctx.tracker, ctx.base + k),
            }
        }
        self.publish_snapshot();
        (pending, targets.len(), stopped)
    }

    fn run_converge_seq(
        &mut self,
        total_targets: usize,
        pending: &[PendingTarget<'_>],
        ctx: &ProveTargetsCtx<'_>,
    ) -> (usize, bool) {
        for (p_idx, &(k, i, ref prep, spent)) in pending.iter().enumerate() {
            let slot = ctx.base + k;
            if self.stop.load(Ordering::SeqCst) {
                for &(pk, pi, _, _) in &pending[p_idx..] {
                    self.mark_stopped(&[pi], ctx.tracker, ctx.base + pk);
                }
                return (total_targets, true);
            }
            let rem_prop = self
                .time_limit
                .saturating_sub(spent)
                .max(Duration::from_millis(50).min(self.time_limit));
            let Some(p2_timeout) = budget_for(ctx.batch_deadline, rem_prop) else {
                for &(pk, pi, _, _) in &pending[p_idx..] {
                    self.mark_total_timeout(&[pi], ctx.tracker, ctx.base + pk);
                }
                return (total_targets, false);
            };
            if let Some(t) = ctx.tracker {
                t.running(slot);
            }
            let outcome = self.check_one_with(
                i,
                &prep.path,
                CheckOneOpts {
                    engines: ctx.engines,
                    tracker: ctx.tracker.map(|t| (t, slot)),
                    effort: self.effort,
                    timeout: p2_timeout,
                    allow_bounded_promote: true,
                    lemma_hub: ctx.lemma_hub.cloned(),
                    lazy_trace: Some(prep.lazy_trace.clone()),
                    max_slots_override: None,
                },
            );
            if self.record_target_result(i, slot, ctx.tracker, ctx.batch_deadline, outcome) {
                for &(pk, pi, _, _) in &pending[p_idx + 1..] {
                    self.mark_stopped(&[pi], ctx.tracker, ctx.base + pk);
                }
                return (total_targets, true);
            }
        }
        (total_targets, false)
    }

    fn run_converge_parallel(
        &mut self,
        total_targets: usize,
        pending: &[PendingTarget<'_>],
        ctx: &ProveTargetsCtx<'_>,
        workers: usize,
        slot_cap: Option<usize>,
    ) -> (usize, bool) {
        let next_idx = AtomicUsize::new(0);
        let outcomes: Mutex<Vec<Option<CheckOneOutcome>>> =
            Mutex::new((0..pending.len()).map(|_| None).collect());

        std::thread::scope(|sc| {
            let sess: &Session = self;
            for _ in 0..workers {
                let next_idx = &next_idx;
                let outcomes = &outcomes;
                sc.spawn(move || loop {
                    if sess.stop.load(Ordering::SeqCst) {
                        break;
                    }
                    let p_idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if p_idx >= pending.len() {
                        break;
                    }
                    let (k, i, ref prep, spent) = pending[p_idx];
                    let slot = ctx.base + k;
                    let rem_prop = sess
                        .time_limit
                        .saturating_sub(spent)
                        .max(Duration::from_millis(50).min(sess.time_limit));
                    let Some(p2_timeout) = budget_for(ctx.batch_deadline, rem_prop) else {
                        let outcome = CheckOneOutcome::simple(Status::Undetermined {
                            reason: "total time limit".into(),
                        });
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &outcome.status, &[]);
                        }
                        outcomes.lock().unwrap()[p_idx] = Some(outcome);
                        continue;
                    };
                    if let Some(t) = ctx.tracker {
                        t.running(slot);
                    }
                    let raw = sess.check_one_with(
                        i,
                        &prep.path,
                        CheckOneOpts {
                            engines: ctx.engines,
                            tracker: ctx.tracker.map(|t| (t, slot)),
                            effort: sess.effort,
                            timeout: p2_timeout,
                            allow_bounded_promote: true,
                            lemma_hub: ctx.lemma_hub.cloned(),
                            lazy_trace: Some(prep.lazy_trace.clone()),
                            max_slots_override: slot_cap,
                        },
                    );
                    let (norm, _) = sess.normalize_outcome(raw, ctx.batch_deadline);
                    if let Some(t) = ctx.tracker {
                        t.finished(slot, &norm.status, &norm.runs);
                    }
                    outcomes.lock().unwrap()[p_idx] = Some(norm);
                });
            }
        });

        let stopped = self.stop.load(Ordering::SeqCst);
        let mut results = outcomes.into_inner().unwrap();
        for (p_idx, &(k, i, _, _)) in pending.iter().enumerate() {
            if let Some(outcome) = results[p_idx].take() {
                self.apply_outcome(i, outcome);
            } else if stopped {
                self.mark_stopped(&[i], ctx.tracker, ctx.base + k);
            } else {
                self.mark_total_timeout(&[i], ctx.tracker, ctx.base + k);
            }
        }
        self.publish_snapshot();
        (total_targets, stopped)
    }
}

fn budget_for(batch_deadline: Option<Instant>, cap: Duration) -> Option<Duration> {
    match batch_deadline {
        None => Some(cap),
        Some(dl) => {
            let rem = dl.saturating_duration_since(Instant::now());
            (!rem.is_zero()).then(|| cap.min(rem))
        }
    }
}

struct ProveTargetsCtx<'a> {
    full_btor: &'a str,
    parsed_model: Option<&'a informal_ir::Model>,
    found: &'a [informal_svlang::RtlProperty],
    engines: &'a [Arc<dyn Engine>],
    tracker: Option<&'a Tracker>,
    base: usize,
    batch_deadline: Option<Instant>,
    lemma_hub: Option<&'a Arc<LemmaHub>>,
}
