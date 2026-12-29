//! Budget-aware multi-pass target proof orchestration for [`Session::prove`]:
//!
//! - **Pass 0 (COI-clustered in-memory multi-bad BMC):** groups compatible
//!   safety `Op::Bad` targets by assumption set and COI state overlap
//!   (`Jaccard >= 0.25`, combined latch bits `<= 8192`) to retire shallow CEXs
//!   and cover hits in memory before writing individual `prop_{i}.btor2` files.
//! - **Pass 1 (`sweep`, `Effort::Low`):** quick sweep across survivors using
//!   [`pass1_sweep_cap`] (25% of `total_time_limit` scaled by workers).
//! - **Stage B (`medium`, shared-frame multi-property IC3/PDR):** runs across
//!   surviving safety clusters of size `>= 2` before per-target Pass 2/Pass 3.
//! - **Pass 2 (`medium`, `Effort::Standard.min(self.effort)`):** intermediate
//!   pass when `pending.len() > 1` using [`pass2_medium_cap`] (~45% of
//!   remaining batch budget).
//! - **Pass 3 (`converge`, `self.effort`):** full-effort convergence with
//!   dynamic per-target fair-share budgeting via [`pass3_fair_cap`] so unused
//!   time from early proofs/CEXs redistributes to remaining survivors without
//!   any single hard property starving the batch.

use super::backpressure::{
    effective_parallel_workers, pass1_sweep_cap, pass2_medium_cap, remaining_batch, vacuity_budget,
};
use super::prove::{CheckOneOutcome, LazyTrace};
use super::types::*;
use super::{
    concise_lowering_error, drop_assumptions, has_target, only_target, target_name, trace_model,
};
use crate::progress::Tracker;
use crate::trace;
use informal_engine::{Engine, LemmaHub};
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// Lazily materialized per-property Btor2 target.
///
/// Validates target presence without writing `prop_{i}.btor2` to disk until
/// [`Self::ensure_on_disk`] is invoked (on a Pass 0/Stage B hit or when falling
/// through to single-target engines).
pub(super) struct PreparedTarget<'a> {
    pub(super) path: PathBuf,
    pub(super) check: String,
    pub(super) self_helpers: Vec<String>,
    pub(super) lazy_trace: LazyTrace<'a>,
    pub(super) written: Mutex<bool>,
}

impl<'a> PreparedTarget<'a> {
    pub(super) fn ensure_on_disk(
        &self,
        parsed_model: Option<&informal_ir::Model>,
    ) -> Result<(), String> {
        let mut guard = self.written.lock().unwrap_or_else(|p| p.into_inner());
        if *guard {
            return Ok(());
        }
        let per_model = if let Some(m) = parsed_model {
            let Some(pruned) =
                informal_ir::isolate_target_and_prune(m, &self.check, &self.self_helpers)
            else {
                return Err(format!("no check named {} in the model", self.check));
            };
            informal_ir::print(&pruned)
        } else {
            let (model, _) = informal_svlang::split_trace(self.lazy_trace.full_btor);
            let mut iso = only_target(model, &self.check);
            if !self.self_helpers.is_empty() {
                iso = drop_assumptions(&iso, &self.self_helpers);
            }
            iso
        };
        std::fs::write(&self.path, per_model).map_err(|e| e.to_string())?;
        *guard = true;
        Ok(())
    }
}

pub(super) struct PendingTarget<'a> {
    pub(super) k: usize,
    pub(super) i: usize,
    pub(super) prep: PreparedTarget<'a>,
    pub(super) spent: Duration,
    pub(super) prior_bound: Option<u32>,
}

pub(super) struct ProveTargetsCtx<'a> {
    pub(super) full_btor: &'a str,
    pub(super) parsed_model: Option<&'a informal_ir::Model>,
    pub(super) found: &'a [informal_svlang::RtlProperty],
    pub(super) engines: &'a [Arc<dyn Engine>],
    pub(super) tracker: Option<&'a Tracker>,
    pub(super) base: usize,
    pub(super) batch_deadline: Option<Instant>,
    pub(super) total_time_limit: Option<Duration>,
    pub(super) lemma_hub: Option<&'a Arc<LemmaHub>>,
}

impl Session {
    fn prepare_target_lazy<'a>(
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
        // Remove stale per-property and trace models so previous runs never leak on disk.
        let _ = std::fs::remove_file(&out);
        let _ = std::fs::remove_file(trace_model(&out));

        let task_of_prop = &self.props[i].task;
        let mut self_helpers: Vec<String> = self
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
        self_helpers.sort();
        self_helpers.dedup();

        let exists = if let Some(m) = parsed_model {
            m.lines().any(|l| {
                matches!(l.op, informal_ir::Op::Bad | informal_ir::Op::Justice)
                    && l.symbol.as_deref() == Some(check.as_str())
            })
        } else {
            has_target(full_btor, &check)
        };
        if !exists {
            return Err(format!("no check named {check} in the model"));
        }

        Ok(PreparedTarget {
            path: out,
            check: check.clone(),
            self_helpers: self_helpers.clone(),
            lazy_trace: LazyTrace {
                full_btor,
                keep: check,
                self_helpers,
            },
            written: Mutex::new(false),
        })
    }

    pub(super) fn normalize_outcome(
        &self,
        mut outcome: CheckOneOutcome,
        batch_deadline: Option<Instant>,
        prior_bound: Option<u32>,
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
        if let Some(pb) = prior_bound {
            if let Some(st) = &mut outcome.stats {
                st.max_bound = Some(st.max_bound.map_or(pb, |b| b.max(pb)));
            } else if matches!(outcome.status, Status::Undetermined { .. }) {
                let mut st = crate::stats::ProofStats::of_run(&outcome.status, &[], 0, None, None);
                st.max_bound = Some(pb);
                outcome.stats = Some(st);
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

    pub(super) fn apply_outcome(&mut self, i: usize, outcome: CheckOneOutcome) {
        self.props[i].status = outcome.status;
        self.props[i].trace = outcome.trace;
        self.props[i].engines = outcome.runs;
        self.props[i].stats = outcome.stats;
        self.props[i].certificate = outcome.certificate;
    }

    pub(super) fn record_target_result(
        &mut self,
        i: usize,
        slot: usize,
        tracker: Option<&Tracker>,
        batch_deadline: Option<Instant>,
        prior_bound: Option<u32>,
        outcome: CheckOneOutcome,
    ) -> bool {
        let (outcome, halt) = self.normalize_outcome(outcome, batch_deadline, prior_bound);
        if let Some(t) = tracker {
            t.finished(slot, &outcome.status, &outcome.runs);
        }
        self.apply_outcome(i, outcome);
        self.publish_snapshot();
        halt
    }

    fn batch_has_liveness(
        &self,
        targets: &[usize],
        parsed_model: Option<&informal_ir::Model>,
    ) -> bool {
        targets
            .iter()
            .any(|&i| self.is_liveness_prop(&self.props[i]))
            || parsed_model.is_some_and(|m| m.lines().any(|l| l.op == informal_ir::Op::Justice))
    }

    /// The per-property loop of [`Self::prove`], supporting Pass 0 COI-clustered
    /// in-memory multi-bad BMC, Stage B shared-frame multi-property IC3/PDR,
    /// budget-aware 3-pass staged proving (`sweep` -> `medium` -> `converge`),
    /// and bounded parallel execution sharing one [`LemmaHub`].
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
            total_time_limit: self.total_time_limit,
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
        let staged = match self.orchestration {
            Orchestration::Off => false,
            Orchestration::On => self.prove_bound.is_none(),
            Orchestration::Auto => {
                targets.len() > 1
                    && self.prove_bound.is_none()
                    && self.time_limit >= Duration::from_millis(400)
            }
        };
        let has_liveness = self.batch_has_liveness(targets, ctx.parsed_model);
        let (workers, _) =
            effective_parallel_workers(self.prove_parallel, targets.len(), has_liveness);

        // Prepare lazy target metadata upfront (zero `.btor2` disk writes yet!).
        let mut preps: Vec<Option<PreparedTarget<'_>>> = Vec::with_capacity(targets.len());
        let mut prep_errs: Vec<Option<String>> = Vec::with_capacity(targets.len());
        for &i in targets {
            self.props[i].trace = None;
            match self.prepare_target_lazy(i, ctx.full_btor, ctx.parsed_model, ctx.found) {
                Ok(p) => {
                    preps.push(Some(p));
                    prep_errs.push(None);
                }
                Err(e) => {
                    preps.push(None);
                    prep_errs.push(Some(e));
                }
            }
        }

        let mut settled = vec![false; targets.len()];
        let mut prior_bounds: Vec<Option<u32>> = vec![None; targets.len()];

        // Pass 0: COI-clustered in-memory multi-bad BMC pre-sweep.
        if targets.len() >= 2 && self.prove_bound.is_none() {
            if let Some(t) = ctx.tracker {
                t.set_phase(Some("sweep"));
            }
            self.run_multi_bad_presweep(
                targets,
                &preps,
                &mut settled,
                &mut prior_bounds,
                &ctx,
                workers,
            );
            if self.stop.load(Ordering::SeqCst) {
                for (k, &i) in targets.iter().enumerate() {
                    if !settled[k] {
                        self.mark_stopped(&[i], ctx.tracker, ctx.base + k);
                    }
                }
                return (targets.len(), true);
            }
        }

        // Record any lazy-prep errors now and assemble active target list.
        let mut active: Vec<PendingTarget<'_>> = Vec::new();
        for (k, &i) in targets.iter().enumerate() {
            if settled[k] {
                continue;
            }
            if let Some(err) = prep_errs[k].take() {
                let _ = self.record_target_result(
                    i,
                    ctx.base + k,
                    ctx.tracker,
                    ctx.batch_deadline,
                    None,
                    CheckOneOutcome::simple(Status::Error { message: err }),
                );
                continue;
            }
            if let Some(prep) = preps[k].take() {
                active.push(PendingTarget {
                    k,
                    i,
                    prep,
                    spent: Duration::ZERO,
                    prior_bound: prior_bounds[k],
                });
            }
        }
        if active.is_empty() {
            return (targets.len(), false);
        }

        if !staged {
            if let Some(t) = ctx.tracker {
                t.set_phase(None);
            }
            let (sp_workers, sp_slot_cap) =
                effective_parallel_workers(self.prove_parallel, active.len(), has_liveness);
            if sp_workers <= 1 {
                return self.run_single_pass_seq(targets.len(), active, &ctx);
            }
            return self.run_single_pass_parallel(
                targets.len(),
                active,
                &ctx,
                sp_workers,
                sp_slot_cap,
            );
        }

        // Pass 1: Effort::Low sweep using budget-aware `pass1_sweep_cap`.
        if let Some(t) = ctx.tracker {
            t.set_phase(Some("sweep"));
        }
        let (p1_workers, p1_slot_cap) =
            effective_parallel_workers(self.prove_parallel, active.len(), has_liveness);
        let sweep_cap = pass1_sweep_cap(
            ctx.total_time_limit,
            self.time_limit,
            active.len(),
            p1_workers,
        );
        let (pending, stopped) = self.run_staged_pass(
            active,
            &ctx,
            Effort::Low,
            sweep_cap,
            true,
            p1_workers,
            p1_slot_cap,
        );
        if stopped {
            for t in &pending {
                self.mark_stopped(&[t.i], ctx.tracker, ctx.base + t.k);
            }
            return (targets.len(), true);
        }
        if pending.is_empty() {
            return (targets.len(), false);
        }

        // Stage B (Pass 2): COI-clustered shared-frame multi-property IC3/PDR
        // before per-target Pass 2 / Pass 3.
        let (pending, b_stopped) = if pending.len() >= 2
            && remaining_batch(ctx.batch_deadline).is_none_or(|r| !r.is_zero())
        {
            self.run_multi_ic3_pass(pending, &ctx)
        } else {
            (pending, false)
        };
        if b_stopped {
            for t in &pending {
                self.mark_stopped(&[t.i], ctx.tracker, ctx.base + t.k);
            }
            return (targets.len(), true);
        }
        if pending.is_empty() {
            return (targets.len(), false);
        }

        // Pass 2: Medium pass (`Effort::Standard.min(self.effort)`) when > 1
        // survivor remains and `pass2_medium_cap` is strictly shorter than at
        // least one survivor's remaining per-property budget.
        let p2_live = pending
            .iter()
            .any(|t| self.is_liveness_prop(&self.props[t.i]))
            || has_liveness;
        let (p2_workers, p2_slot_cap) =
            effective_parallel_workers(self.prove_parallel, pending.len(), p2_live);
        let medium_cap = pass2_medium_cap(
            remaining_batch(ctx.batch_deadline),
            self.time_limit,
            pending.len(),
            p2_workers,
        );
        let run_pass2 = pending.len() > 1
            && remaining_batch(ctx.batch_deadline).is_none_or(|r| !r.is_zero())
            && pending
                .iter()
                .any(|t| medium_cap < self.time_limit.saturating_sub(t.spent));

        let pending = if run_pass2 {
            if let Some(t) = ctx.tracker {
                t.set_phase(Some("medium"));
            }
            let p2_effort = Effort::Standard.min(self.effort);
            let (p2_pending, p2_stopped) = self.run_staged_pass(
                pending,
                &ctx,
                p2_effort,
                medium_cap,
                false,
                p2_workers,
                p2_slot_cap,
            );
            if p2_stopped {
                for t in &p2_pending {
                    self.mark_stopped(&[t.i], ctx.tracker, ctx.base + t.k);
                }
                return (targets.len(), true);
            }
            p2_pending
        } else {
            pending
        };

        // Pass 3: Full-effort convergence with dynamic fair-share budgeting.
        if !pending.is_empty() {
            if let Some(t) = ctx.tracker {
                t.set_phase(Some("converge"));
            }
            let p3_live = pending
                .iter()
                .any(|t| self.is_liveness_prop(&self.props[t.i]))
                || has_liveness;
            let (p3_workers, p3_slot_cap) =
                effective_parallel_workers(self.prove_parallel, pending.len(), p3_live);
            if p3_workers <= 1 {
                return self.run_converge_seq(targets.len(), &pending, &ctx);
            }
            return self.run_converge_parallel(
                targets.len(),
                &pending,
                &ctx,
                p3_workers,
                p3_slot_cap,
            );
        }
        (targets.len(), false)
    }

    /// Re-verify a multi-bad witness onto the isolated `prop_{i}.btor2` AIG so
    /// exported `--certificate` files validate independently.
    pub(super) fn certify_isolated_cex(
        &self,
        iso_path: &std::path::Path,
        witness_text: &str,
        depth: u32,
        batch_deadline: Option<Instant>,
    ) -> Option<informal_engine::Certificate> {
        if self.stop.load(Ordering::SeqCst) {
            return None;
        }
        let iso_aig = informal_aig::load(iso_path).ok()?;
        let w = trace::parse_witness(witness_text)?;
        let d = depth as usize;
        if w.frames.len() <= d {
            return None;
        }
        let lookup = |m: &HashMap<String, bool>, v: u32| -> bool {
            iso_aig
                .names
                .get(&v)
                .and_then(|n| m.get(n))
                .copied()
                .unwrap_or(false)
        };
        let init: Vec<bool> = iso_aig
            .latches
            .iter()
            .map(|l| match l.init {
                informal_aig::Init::Zero => false,
                informal_aig::Init::One => true,
                _ => lookup(&w.init, informal_aig::var(l.lit)),
            })
            .collect();
        let inputs: Vec<Vec<bool>> = w.frames[..=d]
            .iter()
            .map(|frame| {
                iso_aig
                    .inputs
                    .iter()
                    .map(|&inp| lookup(frame, informal_aig::var(inp)))
                    .collect()
            })
            .collect();
        let tr = informal_bmc::certify::Trace { init, inputs };
        if informal_bmc::certify::replay_unsafe(&iso_aig, d, &tr).is_ok() {
            return Some(informal_engine::Certificate::Trace {
                init: informal_engine::certificate::bits(tr.init),
                inputs: tr
                    .inputs
                    .into_iter()
                    .map(informal_engine::certificate::bits)
                    .collect(),
            });
        }
        let budget = vacuity_budget(self.total_time_limit, self.time_limit, batch_deadline)?
            .min(Duration::from_secs(5));
        let mut rctx = informal_engine::RunContext::new(budget);
        rctx.cancel = informal_engine::CancelToken::from_shared(self.stop.clone());
        let tr2 = informal_bmc::certify::find_unsafe(
            &iso_aig,
            d,
            &|| informal_bmc::solver(&rctx),
            &|| rctx.should_stop(),
        )
        .ok()?;
        Some(informal_engine::Certificate::Trace {
            init: informal_engine::certificate::bits(tr2.init),
            inputs: tr2
                .inputs
                .into_iter()
                .map(informal_engine::certificate::bits)
                .collect(),
        })
    }

    /// Project canonical cluster invariant clauses onto isolated `prop_{i}.btor2`
    /// and independently verify via [`informal_bmc::certify::check`]. Returns
    /// `None` if projection cannot prove `iso_path` or if stopped/timed out.
    pub(super) fn certify_isolated_safe(
        &self,
        iso_path: &std::path::Path,
        canonical_clauses: &[informal_engine::CanonicalClause],
        batch_deadline: Option<Instant>,
    ) -> Option<informal_engine::Certificate> {
        if self.stop.load(Ordering::SeqCst) {
            return None;
        }
        let budget = vacuity_budget(self.total_time_limit, self.time_limit, batch_deadline)?
            .min(Duration::from_secs(5));
        let iso_aig = informal_aig::load(iso_path).ok()?;
        let iso_keys = informal_bmc::prep::latch_keys_of(&iso_aig);
        let key_to_lit: HashMap<informal_engine::LatchKey, informal_aig::Lit> = iso_keys
            .into_iter()
            .zip(iso_aig.latches.iter().map(|l| l.lit))
            .collect();
        let mut proj: Vec<informal_bmc::certify::Clause> =
            Vec::with_capacity(canonical_clauses.len());
        for cc in canonical_clauses {
            let mut cl = Vec::with_capacity(cc.len());
            let mut all_mapped = true;
            for (key, negated) in cc {
                let Some(&lit) = key_to_lit.get(key) else {
                    all_mapped = false;
                    break;
                };
                cl.push(if *negated {
                    informal_aig::neg(lit)
                } else {
                    lit
                });
            }
            if all_mapped && !cl.is_empty() {
                cl.sort_unstable();
                cl.dedup();
                proj.push(cl);
            }
        }
        let mut rctx = informal_engine::RunContext::new(budget);
        rctx.cancel = informal_engine::CancelToken::from_shared(self.stop.clone());
        informal_bmc::certify::check(&iso_aig, &proj, &|| informal_bmc::solver(&rctx)).ok()?;
        Some(informal_engine::Certificate::Invariant { clauses: proj })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_safety_clusters_excludes_multi_bad_symbol_and_deduplicates_checks() {
        let btor = "\
1 sort bitvec 3
2 sort bitvec 1
3 zero 1
4 state 1 cnt
5 init 1 4 3
6 one 1
7 add 1 4 6
8 next 1 4 7
9 constd 1 2
10 eq 2 4 9
11 constd 1 4
12 eq 2 4 11
13 constd 1 6
14 eq 2 4 13
15 bad 10 p_multi
16 bad 12 p_multi
17 bad 12 p_single_a
18 bad 14 p_single_b
";
        let m = informal_ir::parse(btor).unwrap();
        let mut s = Session::new(Vec::new(), std::env::temp_dir());
        for name in ["p_multi", "p_single_a", "p_single_b", "p_single_a_dup"] {
            s.add_property(Kind::Assert, Some(name.into()), "1'b1")
                .unwrap();
            s.props.last_mut().unwrap().rtl = true;
        }
        let mk_prep = |check: &str| PreparedTarget {
            path: PathBuf::new(),
            check: check.into(),
            self_helpers: Vec::new(),
            lazy_trace: LazyTrace {
                full_btor: btor,
                keep: check.into(),
                self_helpers: Vec::new(),
            },
            written: Mutex::new(false),
        };
        let p0 = mk_prep("p_multi");
        let p1 = mk_prep("p_single_a");
        let p2 = mk_prep("p_single_b");
        let p3 = mk_prep("p_single_a");
        let items = vec![(0, 0, &p0), (1, 1, &p1), (2, 2, &p2), (3, 3, &p3)];
        let clusters = s.build_safety_clusters(&m, &items);
        assert_eq!(clusters.len(), 1);
        assert_eq!(
            clusters[0].members,
            vec![1, 2],
            "multi-Op::Bad symbol (0) and duplicate check name (3) must be excluded"
        );
    }
}
