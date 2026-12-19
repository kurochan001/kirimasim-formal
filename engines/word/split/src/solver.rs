//! `Split-IC3` CEGAR solver coupling bit-level control IC3 with lazy
//! word-level relational predicate synthesis and concrete certification.

use crate::partition::{
    build_control_abstraction, partition_model, PartitionConfig, ProvedAxiom, SplitPartition,
};
use crate::refine::{
    check_concrete_cex, synthesize_interface_axioms, synthesize_word_invariants, WordInvariant,
};
use anyhow::Result;
use informal_aig::btor::from_btor2;
use informal_bmc::certify::{self, Clause, Trace};
use informal_bmc::ic3::Ic3;
use informal_engine::{RunContext, Verdict};
use informal_ir::Model;
use informal_sat::Sat;
use serde::Serialize;
use std::collections::BTreeSet;
use std::time::Duration;

/// Configuration for [`solve_split_ic3`].
#[derive(Debug, Clone)]
pub struct SplitConfig {
    pub partition: PartitionConfig,
    /// Maximum CEGAR refinement iterations before returning `Unknown`.
    pub max_refinements: usize,
    /// Per-call timeout budget.
    pub timeout: Duration,
}

impl Default for SplitConfig {
    fn default() -> Self {
        Self {
            partition: PartitionConfig::default(),
            max_refinements: 16,
            timeout: Duration::from_secs(60),
        }
    }
}

/// Statistics and proof artifacts returned by [`solve_split_ic3`].
#[derive(Debug, Clone, Serialize)]
pub struct SplitReport {
    pub control_states: usize,
    pub datapath_states: usize,
    pub interface_preds: usize,
    pub refinement_rounds: usize,
    pub abstract_latches_initial: usize,
    pub concrete_latches: usize,
    pub word_invariants: Vec<String>,
    pub proved_axioms: Vec<String>,
    pub concretized_states: Vec<u32>,
    pub certified: bool,
}

/// Result of a [`solve_split_ic3`] run.
#[derive(Debug, Clone)]
pub struct SplitResult {
    pub verdict: Verdict,
    pub partition: SplitPartition,
    pub word_invariants: Vec<WordInvariant>,
    pub proved_axioms: Vec<ProvedAxiom>,
    pub concrete_trace: Option<Trace>,
    pub report: SplitReport,
}

/// Run `Split-IC3` on a word-level Btor2 `Model`.
pub fn solve_split_ic3<F>(model: &Model, cfg: &SplitConfig, make_sat: F) -> Result<SplitResult>
where
    F: Fn() -> Box<dyn Sat> + Copy + Sync + 'static,
{
    let partition = partition_model(model, &cfg.partition);
    let concrete_aig = from_btor2(model)?;
    let concrete_latches = concrete_aig.latches.len();

    let mut abstract_sids: BTreeSet<u32> = partition.datapath_sids.iter().copied().collect();
    let mut word_invariants: Vec<WordInvariant> = Vec::new();
    let mut proved_axioms: Vec<ProvedAxiom> = Vec::new();
    let mut concretized_states: Vec<u32> = Vec::new();
    let mut templates_synthesized = false;
    let mut abstract_latches_initial = concrete_latches;

    let ctx = RunContext::new(cfg.timeout);

    for round in 0..=cfg.max_refinements {
        if ctx.cancel.is_cancelled() {
            break;
        }
        let abs = build_control_abstraction(model, &abstract_sids, &proved_axioms)?;
        let abs_aig = from_btor2(&abs.model)?;
        if round == 0 {
            abstract_latches_initial = abs_aig.latches.len();
        }

        let Some(mut ic3) = Ic3::new(&abs_aig, Box::new(make_sat)) else {
            return Ok(make_result(
                Verdict::Unknown {
                    reason: "abstract AIG contains Init::Expr latches unsupported by IC3".into(),
                },
                partition,
                word_invariants,
                proved_axioms,
                None,
                round,
                abstract_latches_initial,
                concrete_latches,
                concretized_states,
                false,
            ));
        };
        let verdict = ic3.check(&ctx);

        match verdict {
            Verdict::Safe => {
                // Certify the abstract invariant on the un-preprocessed abstract AIG.
                // Soundness: every injected axiom was independently proved inductive on
                // the concrete model, and abstracting S_d is a sound over-approximation.
                let clauses: Vec<Clause> = ic3
                    .invariant()
                    .unwrap_or_default()
                    .into_iter()
                    .map(|cube| cube.into_iter().map(|l| l ^ 1).collect())
                    .collect();
                let certified = certify::check(&abs_aig, &clauses, &make_sat).is_ok();
                if certified {
                    return Ok(make_result(
                        Verdict::Safe,
                        partition,
                        word_invariants,
                        proved_axioms,
                        None,
                        round,
                        abstract_latches_initial,
                        concrete_latches,
                        concretized_states,
                        true,
                    ));
                }
            }
            Verdict::Unsafe { depth } => {
                let d = depth.unwrap_or(0);
                // Check concrete feasibility at depth `d`.
                if let Some(trace) = check_concrete_cex(&concrete_aig, d as usize, &make_sat) {
                    return Ok(make_result(
                        Verdict::Unsafe { depth: Some(d) },
                        partition,
                        word_invariants,
                        proved_axioms,
                        Some(trace),
                        round,
                        abstract_latches_initial,
                        concrete_latches,
                        concretized_states,
                        true,
                    ));
                }

                // Spurious datapath CEX: lazily synthesize relational predicates!
                if !templates_synthesized {
                    word_invariants = synthesize_word_invariants(model, &partition, &make_sat)?;
                    let new_axioms = synthesize_interface_axioms(
                        model,
                        &partition,
                        &word_invariants,
                        &proved_axioms,
                        &make_sat,
                    )?;
                    templates_synthesized = true;
                    if !new_axioms.is_empty() {
                        proved_axioms.extend(new_axioms);
                        continue;
                    }
                }

                // Fallback: if all templates were tried and CEX is still spurious,
                // selectively concretize one datapath state to guarantee progress.
                let next_to_concretize = partition
                    .interface_preds
                    .iter()
                    .flat_map(|p| p.datapath_deps.iter().copied())
                    .find(|sid| abstract_sids.contains(sid))
                    .or_else(|| abstract_sids.iter().next().copied());

                if let Some(sid) = next_to_concretize {
                    abstract_sids.remove(&sid);
                    concretized_states.push(sid);
                    continue;
                }

                // Fully concrete yet concrete CEX check failed (should not happen).
                break;
            }
            Verdict::Unknown { reason } => {
                return Ok(make_result(
                    Verdict::Unknown { reason },
                    partition,
                    word_invariants,
                    proved_axioms,
                    None,
                    round,
                    abstract_latches_initial,
                    concrete_latches,
                    concretized_states,
                    false,
                ));
            }
        }
    }

    Ok(make_result(
        Verdict::Unknown {
            reason: "refinement budget or timeout exhausted".into(),
        },
        partition,
        word_invariants,
        proved_axioms,
        None,
        cfg.max_refinements,
        abstract_latches_initial,
        concrete_latches,
        concretized_states,
        false,
    ))
}

#[allow(clippy::too_many_arguments)]
fn make_result(
    verdict: Verdict,
    partition: SplitPartition,
    word_invariants: Vec<WordInvariant>,
    proved_axioms: Vec<ProvedAxiom>,
    concrete_trace: Option<Trace>,
    refinement_rounds: usize,
    abstract_latches_initial: usize,
    concrete_latches: usize,
    concretized_states: Vec<u32>,
    certified: bool,
) -> SplitResult {
    let report = SplitReport {
        control_states: partition.control_sids.len(),
        datapath_states: partition.datapath_sids.len(),
        interface_preds: partition.interface_preds.len(),
        refinement_rounds,
        abstract_latches_initial,
        concrete_latches,
        word_invariants: word_invariants
            .iter()
            .map(|w| w.label().to_string())
            .collect(),
        proved_axioms: proved_axioms.iter().map(|a| a.description()).collect(),
        concretized_states,
        certified,
    };
    SplitResult {
        verdict,
        partition,
        word_invariants,
        proved_axioms,
        concrete_trace,
        report,
    }
}
