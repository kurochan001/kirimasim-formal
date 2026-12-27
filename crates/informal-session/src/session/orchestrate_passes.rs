//! Sequential and parallel pass runners (Pass 1 sweep, Pass 2 medium, single-pass,
//! and Pass 3 converge) for [`Session::prove`].

use super::backpressure::{budget_for, pass3_fair_cap, remaining_batch, AdmissionGate};
use super::orchestrate::{PendingTarget, ProveTargetsCtx};
use super::prove::{CheckOneOpts, CheckOneOutcome};
use super::types::*;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

impl Session {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn run_staged_pass<'a>(
        &mut self,
        items: Vec<PendingTarget<'a>>,
        ctx: &ProveTargetsCtx<'a>,
        pass_effort: Effort,
        pass_cap: Duration,
        handle_bounded_in_pass: bool,
        workers: usize,
        slot_cap: Option<usize>,
    ) -> (Vec<PendingTarget<'a>>, bool) {
        if workers <= 1 {
            self.run_staged_pass_seq(items, ctx, pass_effort, pass_cap, handle_bounded_in_pass)
        } else {
            self.run_staged_pass_parallel(
                items,
                ctx,
                pass_effort,
                pass_cap,
                handle_bounded_in_pass,
                workers,
                slot_cap,
            )
        }
    }

    fn run_staged_pass_seq<'a>(
        &mut self,
        items: Vec<PendingTarget<'a>>,
        ctx: &ProveTargetsCtx<'a>,
        pass_effort: Effort,
        pass_cap: Duration,
        handle_bounded_in_pass: bool,
    ) -> (Vec<PendingTarget<'a>>, bool) {
        let mut pending: Vec<PendingTarget<'a>> = Vec::new();
        let mut iter = items.into_iter().peekable();
        while let Some(mut item) = iter.next() {
            let slot = ctx.base + item.k;
            if self.stop.load(Ordering::SeqCst) {
                pending.push(item);
                pending.extend(iter);
                return (pending, true);
            }
            let bounded = handle_bounded_in_pass && self.props[item.i].bound.is_some();
            let rem_prop = self
                .time_limit
                .saturating_sub(item.spent)
                .max(Duration::from_millis(50).min(self.time_limit));
            let cap = if bounded {
                self.time_limit
            } else {
                pass_cap.min(rem_prop)
            };
            let Some(timeout) = budget_for(ctx.batch_deadline, cap) else {
                for p in &pending {
                    self.mark_total_timeout_with_bound(
                        p.i,
                        ctx.base + p.k,
                        ctx.tracker,
                        p.prior_bound,
                    );
                }
                self.mark_total_timeout_with_bound(item.i, slot, ctx.tracker, item.prior_bound);
                for rest in iter {
                    self.mark_total_timeout_with_bound(
                        rest.i,
                        ctx.base + rest.k,
                        ctx.tracker,
                        rest.prior_bound,
                    );
                }
                return (Vec::new(), false);
            };
            if let Some(t) = ctx.tracker {
                t.running(slot);
            }
            if let Err(message) = item.prep.ensure_on_disk(ctx.parsed_model) {
                let _ = self.record_target_result(
                    item.i,
                    slot,
                    ctx.tracker,
                    ctx.batch_deadline,
                    item.prior_bound,
                    CheckOneOutcome::simple(Status::Error { message }),
                );
                continue;
            }
            let t0 = Instant::now();
            let outcome = self.check_one_with(
                item.i,
                &item.prep.path,
                CheckOneOpts {
                    engines: ctx.engines,
                    tracker: ctx.tracker.map(|t| (t, slot)),
                    effort: if bounded { self.effort } else { pass_effort },
                    timeout,
                    allow_bounded_promote: bounded,
                    lemma_hub: ctx.lemma_hub.cloned(),
                    lazy_trace: Some(item.prep.lazy_trace.clone()),
                    max_slots_override: None,
                },
            );
            item.spent = item.spent.saturating_add(t0.elapsed());
            if let Some(b) = outcome.stats.as_ref().and_then(|s| s.max_bound) {
                item.prior_bound = Some(item.prior_bound.map_or(b, |pb| pb.max(b)));
            }
            if self.stop.load(Ordering::SeqCst) {
                let _ = self.record_target_result(
                    item.i,
                    slot,
                    ctx.tracker,
                    ctx.batch_deadline,
                    item.prior_bound,
                    outcome,
                );
                pending.extend(iter);
                return (pending, true);
            }
            if bounded || !matches!(outcome.status, Status::Undetermined { .. }) {
                let _ = self.record_target_result(
                    item.i,
                    slot,
                    ctx.tracker,
                    ctx.batch_deadline,
                    item.prior_bound,
                    outcome,
                );
            } else {
                let (norm, _) =
                    self.normalize_outcome(outcome, ctx.batch_deadline, item.prior_bound);
                self.apply_outcome(item.i, norm);
                if let Some(t) = ctx.tracker {
                    t.defer(slot);
                }
                pending.push(item);
            }
        }
        (pending, false)
    }

    #[allow(clippy::too_many_arguments)]
    fn run_staged_pass_parallel<'a>(
        &mut self,
        items: Vec<PendingTarget<'a>>,
        ctx: &ProveTargetsCtx<'a>,
        pass_effort: Effort,
        pass_cap: Duration,
        handle_bounded_in_pass: bool,
        workers: usize,
        slot_cap: Option<usize>,
    ) -> (Vec<PendingTarget<'a>>, bool) {
        enum PassSlot {
            Settled(CheckOneOutcome),
            Deferred(CheckOneOutcome, Duration, Option<u32>),
        }
        let n = items.len();
        let gate = AdmissionGate::new();
        let next_idx = AtomicUsize::new(0);
        let slots: Mutex<Vec<Option<PassSlot>>> = Mutex::new((0..n).map(|_| None).collect());

        std::thread::scope(|sc| {
            let sess: &Session = self;
            let items_ref: &[PendingTarget<'a>] = &items;
            for _ in 0..workers {
                let gate = &gate;
                let next_idx = &next_idx;
                let slots = &slots;
                sc.spawn(move || loop {
                    let Some(_permit) = gate.acquire(&sess.stop, ctx.batch_deadline) else {
                        break;
                    };
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= items_ref.len() {
                        break;
                    }
                    let item = &items_ref[idx];
                    let slot = ctx.base + item.k;
                    let bounded = handle_bounded_in_pass && sess.props[item.i].bound.is_some();
                    let rem_prop = sess
                        .time_limit
                        .saturating_sub(item.spent)
                        .max(Duration::from_millis(50).min(sess.time_limit));
                    let cap = if bounded {
                        sess.time_limit
                    } else {
                        pass_cap.min(rem_prop)
                    };
                    let Some(timeout) = budget_for(ctx.batch_deadline, cap) else {
                        let (norm, _) = sess.normalize_outcome(
                            CheckOneOutcome::simple(Status::Undetermined {
                                reason: "total time limit".into(),
                            }),
                            ctx.batch_deadline,
                            item.prior_bound,
                        );
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &norm.status, &[]);
                        }
                        slots.lock().unwrap()[idx] = Some(PassSlot::Settled(norm));
                        continue;
                    };
                    if let Some(t) = ctx.tracker {
                        t.running(slot);
                    }
                    if let Err(message) = item.prep.ensure_on_disk(ctx.parsed_model) {
                        let outcome = CheckOneOutcome::simple(Status::Error { message });
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &outcome.status, &[]);
                        }
                        slots.lock().unwrap()[idx] = Some(PassSlot::Settled(outcome));
                        continue;
                    }
                    let t0 = Instant::now();
                    let raw = sess.check_one_with(
                        item.i,
                        &item.prep.path,
                        CheckOneOpts {
                            engines: ctx.engines,
                            tracker: ctx.tracker.map(|t| (t, slot)),
                            effort: if bounded { sess.effort } else { pass_effort },
                            timeout,
                            allow_bounded_promote: bounded,
                            lemma_hub: ctx.lemma_hub.cloned(),
                            lazy_trace: Some(item.prep.lazy_trace.clone()),
                            max_slots_override: slot_cap,
                        },
                    );
                    let elapsed = t0.elapsed();
                    let mut new_bound = item.prior_bound;
                    if let Some(b) = raw.stats.as_ref().and_then(|s| s.max_bound) {
                        new_bound = Some(new_bound.map_or(b, |pb| pb.max(b)));
                    }
                    let (norm, halt) = sess.normalize_outcome(raw, ctx.batch_deadline, new_bound);
                    if bounded || halt || !matches!(norm.status, Status::Undetermined { .. }) {
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &norm.status, &norm.runs);
                        }
                        slots.lock().unwrap()[idx] = Some(PassSlot::Settled(norm));
                    } else {
                        if let Some(t) = ctx.tracker {
                            t.defer(slot);
                        }
                        slots.lock().unwrap()[idx] =
                            Some(PassSlot::Deferred(norm, elapsed, new_bound));
                    }
                });
            }
        });

        let stopped = self.stop.load(Ordering::SeqCst);
        let mut results = slots.into_inner().unwrap();
        let mut pending = Vec::new();
        for (idx, mut item) in items.into_iter().enumerate() {
            match results[idx].take() {
                Some(PassSlot::Settled(outcome)) => self.apply_outcome(item.i, outcome),
                Some(PassSlot::Deferred(outcome, elapsed, new_bound)) => {
                    self.apply_outcome(item.i, outcome);
                    item.spent = item.spent.saturating_add(elapsed);
                    item.prior_bound = new_bound;
                    pending.push(item);
                }
                None if stopped => self.mark_stopped(&[item.i], ctx.tracker, ctx.base + item.k),
                None => self.mark_total_timeout_with_bound(
                    item.i,
                    ctx.base + item.k,
                    ctx.tracker,
                    item.prior_bound,
                ),
            }
        }
        self.publish_snapshot();
        (pending, stopped)
    }

    pub(super) fn run_single_pass_seq(
        &mut self,
        total_targets: usize,
        items: Vec<PendingTarget<'_>>,
        ctx: &ProveTargetsCtx<'_>,
    ) -> (usize, bool) {
        let total = items.len();
        let mut iter = items.into_iter().enumerate();
        while let Some((idx, item)) = iter.next() {
            let slot = ctx.base + item.k;
            if self.stop.load(Ordering::SeqCst) {
                self.mark_stopped(&[item.i], ctx.tracker, slot);
                for (_, rest) in iter {
                    self.mark_stopped(&[rest.i], ctx.tracker, ctx.base + rest.k);
                }
                return (total_targets, true);
            }
            let remaining_targets = total - idx;
            let cap = if ctx.batch_deadline.is_some() && total > 1 {
                pass3_fair_cap(
                    remaining_batch(ctx.batch_deadline),
                    self.time_limit,
                    Duration::ZERO,
                    remaining_targets,
                    1,
                )
            } else {
                self.time_limit
            };
            let Some(prop_timeout) = budget_for(ctx.batch_deadline, cap) else {
                self.mark_total_timeout_with_bound(item.i, slot, ctx.tracker, item.prior_bound);
                continue;
            };
            if let Some(t) = ctx.tracker {
                t.running(slot);
            }
            let outcome = match item.prep.ensure_on_disk(ctx.parsed_model) {
                Err(message) => CheckOneOutcome::simple(Status::Error { message }),
                Ok(()) => self.check_one_with(
                    item.i,
                    &item.prep.path,
                    CheckOneOpts {
                        engines: ctx.engines,
                        tracker: ctx.tracker.map(|t| (t, slot)),
                        effort: self.effort,
                        timeout: prop_timeout,
                        allow_bounded_promote: true,
                        lemma_hub: ctx.lemma_hub.cloned(),
                        lazy_trace: Some(item.prep.lazy_trace),
                        max_slots_override: None,
                    },
                ),
            };
            if self.record_target_result(
                item.i,
                slot,
                ctx.tracker,
                ctx.batch_deadline,
                item.prior_bound,
                outcome,
            ) {
                for (_, rest) in iter {
                    self.mark_stopped(&[rest.i], ctx.tracker, ctx.base + rest.k);
                }
                return (total_targets, true);
            }
        }
        (total_targets, false)
    }

    pub(super) fn run_single_pass_parallel(
        &mut self,
        total_targets: usize,
        items: Vec<PendingTarget<'_>>,
        ctx: &ProveTargetsCtx<'_>,
        workers: usize,
        slot_cap: Option<usize>,
    ) -> (usize, bool) {
        let n = items.len();
        let gate = AdmissionGate::new();
        let next_idx = AtomicUsize::new(0);
        let remaining = AtomicUsize::new(n);
        let outcomes: Mutex<Vec<Option<CheckOneOutcome>>> =
            Mutex::new((0..n).map(|_| None).collect());

        std::thread::scope(|sc| {
            let sess: &Session = self;
            let items_ref: &[PendingTarget<'_>] = &items;
            for _ in 0..workers {
                let gate = &gate;
                let next_idx = &next_idx;
                let remaining = &remaining;
                let outcomes = &outcomes;
                sc.spawn(move || loop {
                    let Some(_permit) = gate.acquire(&sess.stop, ctx.batch_deadline) else {
                        break;
                    };
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= items_ref.len() {
                        break;
                    }
                    let item = &items_ref[idx];
                    let slot = ctx.base + item.k;
                    let rem_targets = remaining.load(Ordering::Acquire).max(1);
                    let cap = if ctx.batch_deadline.is_some() && n > 1 {
                        pass3_fair_cap(
                            remaining_batch(ctx.batch_deadline),
                            sess.time_limit,
                            Duration::ZERO,
                            rem_targets,
                            workers,
                        )
                    } else {
                        sess.time_limit
                    };
                    let Some(prop_timeout) = budget_for(ctx.batch_deadline, cap) else {
                        let (norm, _) = sess.normalize_outcome(
                            CheckOneOutcome::simple(Status::Undetermined {
                                reason: "total time limit".into(),
                            }),
                            ctx.batch_deadline,
                            item.prior_bound,
                        );
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &norm.status, &[]);
                        }
                        outcomes.lock().unwrap()[idx] = Some(norm);
                        remaining.fetch_sub(1, Ordering::AcqRel);
                        continue;
                    };
                    if let Some(t) = ctx.tracker {
                        t.running(slot);
                    }
                    let raw = match item.prep.ensure_on_disk(ctx.parsed_model) {
                        Err(message) => CheckOneOutcome::simple(Status::Error { message }),
                        Ok(()) => sess.check_one_with(
                            item.i,
                            &item.prep.path,
                            CheckOneOpts {
                                engines: ctx.engines,
                                tracker: ctx.tracker.map(|t| (t, slot)),
                                effort: sess.effort,
                                timeout: prop_timeout,
                                allow_bounded_promote: true,
                                lemma_hub: ctx.lemma_hub.cloned(),
                                lazy_trace: Some(item.prep.lazy_trace.clone()),
                                max_slots_override: slot_cap,
                            },
                        ),
                    };
                    let (norm, _) =
                        sess.normalize_outcome(raw, ctx.batch_deadline, item.prior_bound);
                    if let Some(t) = ctx.tracker {
                        t.finished(slot, &norm.status, &norm.runs);
                    }
                    outcomes.lock().unwrap()[idx] = Some(norm);
                    remaining.fetch_sub(1, Ordering::AcqRel);
                });
            }
        });

        let stopped = self.stop.load(Ordering::SeqCst);
        let mut results = outcomes.into_inner().unwrap();
        for (idx, item) in items.into_iter().enumerate() {
            if let Some(outcome) = results[idx].take() {
                self.apply_outcome(item.i, outcome);
            } else if stopped {
                self.mark_stopped(&[item.i], ctx.tracker, ctx.base + item.k);
            } else {
                self.mark_total_timeout_with_bound(
                    item.i,
                    ctx.base + item.k,
                    ctx.tracker,
                    item.prior_bound,
                );
            }
        }
        self.publish_snapshot();
        (total_targets, stopped)
    }

    pub(super) fn run_converge_seq(
        &mut self,
        total_targets: usize,
        pending: &[PendingTarget<'_>],
        ctx: &ProveTargetsCtx<'_>,
    ) -> (usize, bool) {
        for (p_idx, item) in pending.iter().enumerate() {
            let slot = ctx.base + item.k;
            if self.stop.load(Ordering::SeqCst) {
                for rest in &pending[p_idx..] {
                    self.mark_stopped(&[rest.i], ctx.tracker, ctx.base + rest.k);
                }
                return (total_targets, true);
            }
            let remaining_targets = pending.len() - p_idx;
            let fair_cap = pass3_fair_cap(
                remaining_batch(ctx.batch_deadline),
                self.time_limit,
                item.spent,
                remaining_targets,
                1,
            );
            let Some(p3_timeout) = budget_for(ctx.batch_deadline, fair_cap) else {
                for rest in &pending[p_idx..] {
                    self.mark_total_timeout_with_bound(
                        rest.i,
                        ctx.base + rest.k,
                        ctx.tracker,
                        rest.prior_bound,
                    );
                }
                return (total_targets, false);
            };
            if let Some(t) = ctx.tracker {
                t.running(slot);
            }
            let outcome = match item.prep.ensure_on_disk(ctx.parsed_model) {
                Err(message) => CheckOneOutcome::simple(Status::Error { message }),
                Ok(()) => self.check_one_with(
                    item.i,
                    &item.prep.path,
                    CheckOneOpts {
                        engines: ctx.engines,
                        tracker: ctx.tracker.map(|t| (t, slot)),
                        effort: self.effort,
                        timeout: p3_timeout,
                        allow_bounded_promote: true,
                        lemma_hub: ctx.lemma_hub.cloned(),
                        lazy_trace: Some(item.prep.lazy_trace.clone()),
                        max_slots_override: None,
                    },
                ),
            };
            if self.record_target_result(
                item.i,
                slot,
                ctx.tracker,
                ctx.batch_deadline,
                item.prior_bound,
                outcome,
            ) {
                for rest in &pending[p_idx + 1..] {
                    self.mark_stopped(&[rest.i], ctx.tracker, ctx.base + rest.k);
                }
                return (total_targets, true);
            }
        }
        (total_targets, false)
    }

    pub(super) fn run_converge_parallel(
        &mut self,
        total_targets: usize,
        pending: &[PendingTarget<'_>],
        ctx: &ProveTargetsCtx<'_>,
        workers: usize,
        slot_cap: Option<usize>,
    ) -> (usize, bool) {
        let gate = AdmissionGate::new();
        let next_idx = AtomicUsize::new(0);
        let remaining = AtomicUsize::new(pending.len());
        let outcomes: Mutex<Vec<Option<CheckOneOutcome>>> =
            Mutex::new((0..pending.len()).map(|_| None).collect());

        std::thread::scope(|sc| {
            let sess: &Session = self;
            for _ in 0..workers {
                let gate = &gate;
                let next_idx = &next_idx;
                let remaining = &remaining;
                let outcomes = &outcomes;
                sc.spawn(move || loop {
                    let Some(_permit) = gate.acquire(&sess.stop, ctx.batch_deadline) else {
                        break;
                    };
                    let p_idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if p_idx >= pending.len() {
                        break;
                    }
                    let item = &pending[p_idx];
                    let slot = ctx.base + item.k;
                    let rem_targets = remaining.load(Ordering::Acquire).max(1);
                    let fair_cap = pass3_fair_cap(
                        remaining_batch(ctx.batch_deadline),
                        sess.time_limit,
                        item.spent,
                        rem_targets,
                        workers,
                    );
                    let Some(p3_timeout) = budget_for(ctx.batch_deadline, fair_cap) else {
                        let (norm, _) = sess.normalize_outcome(
                            CheckOneOutcome::simple(Status::Undetermined {
                                reason: "total time limit".into(),
                            }),
                            ctx.batch_deadline,
                            item.prior_bound,
                        );
                        if let Some(t) = ctx.tracker {
                            t.finished(slot, &norm.status, &[]);
                        }
                        outcomes.lock().unwrap()[p_idx] = Some(norm);
                        remaining.fetch_sub(1, Ordering::AcqRel);
                        continue;
                    };
                    if let Some(t) = ctx.tracker {
                        t.running(slot);
                    }
                    let raw = match item.prep.ensure_on_disk(ctx.parsed_model) {
                        Err(message) => CheckOneOutcome::simple(Status::Error { message }),
                        Ok(()) => sess.check_one_with(
                            item.i,
                            &item.prep.path,
                            CheckOneOpts {
                                engines: ctx.engines,
                                tracker: ctx.tracker.map(|t| (t, slot)),
                                effort: sess.effort,
                                timeout: p3_timeout,
                                allow_bounded_promote: true,
                                lemma_hub: ctx.lemma_hub.cloned(),
                                lazy_trace: Some(item.prep.lazy_trace.clone()),
                                max_slots_override: slot_cap,
                            },
                        ),
                    };
                    let (norm, _) =
                        sess.normalize_outcome(raw, ctx.batch_deadline, item.prior_bound);
                    if let Some(t) = ctx.tracker {
                        t.finished(slot, &norm.status, &norm.runs);
                    }
                    outcomes.lock().unwrap()[p_idx] = Some(norm);
                    remaining.fetch_sub(1, Ordering::AcqRel);
                });
            }
        });

        let stopped = self.stop.load(Ordering::SeqCst);
        let mut results = outcomes.into_inner().unwrap();
        for (p_idx, item) in pending.iter().enumerate() {
            if let Some(outcome) = results[p_idx].take() {
                self.apply_outcome(item.i, outcome);
            } else if stopped {
                self.mark_stopped(&[item.i], ctx.tracker, ctx.base + item.k);
            } else {
                self.mark_total_timeout_with_bound(
                    item.i,
                    ctx.base + item.k,
                    ctx.tracker,
                    item.prior_bound,
                );
            }
        }
        self.publish_snapshot();
        (total_targets, stopped)
    }
}
