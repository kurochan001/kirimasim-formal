//! Compositional Assume-Guarantee Formal Verification App (`check_ag`).
//!
//! Decomposes subsystem verification into per-block contract checks with:
//! 1. **Static Circularity Verification (Registered-Cut Rule):** Verifies that no
//!    zero-delay combinational assume-guarantee cycle exists across registered blocks
//!    (every cycle in the contract dependency graph must traverse a registered cut,
//!    preventing circular soundness bugs per McMillan 1999).
//! 2. **Assume-Guarantee Discharge Check:** Confirms that every inter-block assumption
//!    is matched by a producer block's guarantee (or explicitly marked as a top-level
//!    environment assumption).
//! 3. **Per-Block Proof Execution:** Proves each block's SVA guarantees in an isolated
//!    [`Session`] under its local assumptions, producing a composed certificate report.

use crate::session::{Kind, Session, Status};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AgBlockStatus {
    Unprocessed,
    Proven { props_proven: usize, ms: u128 },
    Cex { failed_props: Vec<String>, ms: u128 },
    Undetermined { ms: u128 },
    Error(String),
}

impl AgBlockStatus {
    pub fn word(&self) -> &'static str {
        match self {
            Self::Unprocessed => "unprocessed",
            Self::Proven { .. } => "proven",
            Self::Cex { .. } => "cex",
            Self::Undetermined { .. } => "undetermined",
            Self::Error(_) => "error",
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct AgBlock {
    pub name: String,
    pub files: Vec<PathBuf>,
    pub top: String,
    pub clock: String,
    pub reset: String,
    /// Named contracts assumed by this block (may be discharged by another block's guarantee
    /// or listed in `AgState::env_assumes`).
    pub assumes: Vec<String>,
    /// Named contracts guaranteed by this block.
    pub guarantees: Vec<String>,
    /// True when the block's outputs driving its guarantees are registered (breaks zero-delay
    /// combinational circularity on outgoing edges).
    pub registered_outputs: bool,
    pub status: AgBlockStatus,
    /// Number of proven assertions with an in-memory/exported proof certificate.
    #[serde(default)]
    pub certified_props: usize,
    /// VCD counterexample trace paths emitted when any guarantee assertion fails.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub traces: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct AgEdge {
    pub contract: String,
    pub producer: String,
    pub consumer: String,
    pub registered_cut: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AgVerdict {
    Unprocessed,
    ComposedProven,
    CircularDependency { cycle: Vec<String> },
    DuplicateGuarantee { contract: String, producers: Vec<String> },
    UndischargedAssume { missing: Vec<String> },
    BlockFailed { blocks: Vec<String> },
    Undetermined,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct AgState {
    pub blocks: Vec<AgBlock>,
    pub env_assumes: Vec<String>,
    pub edges: Vec<AgEdge>,
    /// Cycles in the full contract graph that are soundly broken by at least one
    /// registered-output cut (temporal induction stratification).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stratified_cycles: Vec<Vec<String>>,
    pub verdict: Option<AgVerdict>,
}

impl AgState {
    pub fn is_empty(&self) -> bool {
        self.blocks.is_empty() && self.env_assumes.is_empty()
    }
}

/// Builds the contract dependency graph and verifies there are no duplicate guarantee
/// producers, no zero-delay combinational assume-guarantee cycles, and no undischarged
/// internal assumptions. Also records any cycles soundly broken by registered cuts in
/// `state.stratified_cycles`.
pub fn analyze_composition(state: &mut AgState) -> Result<(), AgVerdict> {
    state.stratified_cycles.clear();
    let mut producers: BTreeMap<String, (String, bool)> = BTreeMap::new();
    for b in &state.blocks {
        for g in &b.guarantees {
            if let Some((prev, _)) = producers.get(g) {
                if prev != &b.name {
                    let v = AgVerdict::DuplicateGuarantee {
                        contract: g.clone(),
                        producers: vec![prev.clone(), b.name.clone()],
                    };
                    state.verdict = Some(v.clone());
                    return Err(v);
                }
            }
            producers.insert(g.clone(), (b.name.clone(), b.registered_outputs));
        }
    }
    let env_set: BTreeSet<&str> = state.env_assumes.iter().map(String::as_str).collect();
    let mut edges = Vec::new();
    let mut missing = Vec::new();

    for b in &state.blocks {
        for a in &b.assumes {
            if let Some((prod, reg_cut)) = producers.get(a) {
                edges.push(AgEdge {
                    contract: a.clone(),
                    producer: prod.clone(),
                    consumer: b.name.clone(),
                    registered_cut: *reg_cut,
                });
            } else if !env_set.contains(a.as_str()) {
                missing.push(format!("{}:{}", b.name, a));
            }
        }
    }
    state.edges = edges;

    // Static circularity check: any cycle consisting solely of unregistered (`!registered_cut`)
    // edges is unsound (zero-delay combinational A-G cycle).
    let mut comb_adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut full_adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for e in &state.edges {
        full_adj
            .entry(e.producer.as_str())
            .or_default()
            .push(e.consumer.as_str());
        if !e.registered_cut {
            comb_adj
                .entry(e.producer.as_str())
                .or_default()
                .push(e.consumer.as_str());
        }
    }
    let mut color: BTreeMap<&str, u8> = BTreeMap::new();
    let mut stack: Vec<&str> = Vec::new();
    fn dfs<'a>(
        u: &'a str,
        adj: &BTreeMap<&'a str, Vec<&'a str>>,
        color: &mut BTreeMap<&'a str, u8>,
        stack: &mut Vec<&'a str>,
    ) -> Option<Vec<String>> {
        color.insert(u, 1);
        stack.push(u);
        if let Some(nbrs) = adj.get(u) {
            for &v in nbrs {
                match color.get(v).copied().unwrap_or(0) {
                    1 => {
                        let start = stack.iter().position(|&n| n == v).unwrap_or(0);
                        let mut cyc: Vec<String> =
                            stack[start..].iter().map(|s| (*s).to_string()).collect();
                        cyc.push(v.to_string());
                        return Some(cyc);
                    }
                    0 => {
                        if let Some(cyc) = dfs(v, adj, color, stack) {
                            return Some(cyc);
                        }
                    }
                    _ => {}
                }
            }
        }
        stack.pop();
        color.insert(u, 2);
        None
    }

    for b in &state.blocks {
        if color.get(b.name.as_str()).copied().unwrap_or(0) == 0 {
            if let Some(cycle) = dfs(b.name.as_str(), &comb_adj, &mut color, &mut stack) {
                let v = AgVerdict::CircularDependency { cycle };
                state.verdict = Some(v.clone());
                return Err(v);
            }
        }
    }

    if !missing.is_empty() {
        let v = AgVerdict::UndischargedAssume { missing };
        state.verdict = Some(v.clone());
        return Err(v);
    }

    // Record induction-stratified cycles (present in full graph, broken by >= 1 registered cut).
    let mut f_color: BTreeMap<&str, u8> = BTreeMap::new();
    let mut f_stack: Vec<&str> = Vec::new();
    for b in &state.blocks {
        if f_color.get(b.name.as_str()).copied().unwrap_or(0) == 0 {
            if let Some(cycle) = dfs(b.name.as_str(), &full_adj, &mut f_color, &mut f_stack) {
                state.stratified_cycles.push(cycle);
            }
        }
    }

    Ok(())
}

/// Runs circularity + discharge checks and proves every block's SVA guarantees in an isolated
/// sub-session sharing the parent session's engines, filter, effort, and certificate settings.
pub fn prove_all(session: &mut Session, time_limit: Option<Duration>) -> Result<AgVerdict, String> {
    if session.ag.blocks.is_empty() {
        return Err("check_ag -prove: no blocks registered (use `check_ag -add ...` first)".into());
    }
    if let Err(v) = analyze_composition(&mut session.ag) {
        return Ok(v);
    }

    let engines = session.engines.clone();
    let engine_filter = session.engine_filter.clone();
    let effort = session.effort;
    let max_trace_length = session.max_trace_length;
    let prove_bound = session.prove_bound;
    let env_depth = session.environment_depth;
    let cert_root = session.certificates.clone();
    let base_work = session.workdir.join("check_ag");
    let timeout = time_limit.unwrap_or(session.time_limit);

    let mut failed_blocks = Vec::new();
    let mut any_undetermined = false;

    for blk in &mut session.ag.blocks {
        let t0 = Instant::now();
        blk.certified_props = 0;
        blk.traces.clear();
        let blk_work = base_work.join(&blk.name);
        let mut sub = Session::new(engines.clone(), blk_work);
        sub.time_limit = timeout;
        sub.engine_filter = engine_filter.clone();
        sub.effort = effort;
        sub.max_trace_length = max_trace_length;
        sub.prove_bound = prove_bound;
        sub.environment_depth = env_depth;
        sub.certificates = cert_root.as_ref().map(|d| d.join("ag").join(&blk.name));
        sub.preconditions = false;

        for f in &blk.files {
            sub.design.files.push(f.clone());
        }
        if let Err(e) = sub.elaborate(Some(blk.top.clone())) {
            blk.status = AgBlockStatus::Error(e.to_string());
            failed_blocks.push(blk.name.clone());
            continue;
        }
        if !blk.clock.is_empty() {
            sub.clocks.push(crate::session::Clock {
                signal: blk.clock.clone(),
                edge: "posedge",
                factor: 1,
                phase: 0,
            });
        }
        if !blk.reset.is_empty() {
            sub.reset = Some(blk.reset.clone());
        }
        let targets: Vec<usize> = (0..sub.props.len())
            .filter(|&i| sub.props[i].enabled && sub.props[i].kind != Kind::Assume)
            .collect();
        if let Err(e) = sub.prove(&targets) {
            blk.status = AgBlockStatus::Error(e.to_string());
            failed_blocks.push(blk.name.clone());
            continue;
        }

        // Reject vacuous block assumptions so contradictory local assumes cannot compose.
        if let Some(env) = &sub.environment {
            if env.conflict() {
                blk.status = AgBlockStatus::Error(format!(
                    "vacuous environment: conflicting assumptions {:?}",
                    env.conflict_set
                ));
                failed_blocks.push(blk.name.clone());
                continue;
            }
        }

        let ms = t0.elapsed().as_millis();
        let mut proven = 0usize;
        let mut certified = 0usize;
        let mut cex_names = Vec::new();
        let mut block_undet = false;
        for p in &sub.props {
            if p.kind != Kind::Assert || !p.enabled {
                continue;
            }
            match &p.status {
                Status::Proven { .. } => {
                    proven += 1;
                    if p.certificate.is_some() {
                        certified += 1;
                    }
                }
                Status::Cex { .. } => {
                    cex_names.push(p.name.clone());
                    if let Some(tr) = &p.trace {
                        blk.traces.push(tr.clone());
                    }
                }
                _ => block_undet = true,
            }
        }
        blk.certified_props = certified;
        if !cex_names.is_empty() {
            blk.status = AgBlockStatus::Cex {
                failed_props: cex_names,
                ms,
            };
            failed_blocks.push(blk.name.clone());
        } else if block_undet {
            blk.status = AgBlockStatus::Undetermined { ms };
            any_undetermined = true;
        } else if !blk.guarantees.is_empty() && proven == 0 {
            blk.status = AgBlockStatus::Error(
                "no assertions proved for declared guarantees".into(),
            );
            failed_blocks.push(blk.name.clone());
        } else {
            blk.status = AgBlockStatus::Proven {
                props_proven: proven,
                ms,
            };
        }
    }

    let verdict = if !failed_blocks.is_empty() {
        AgVerdict::BlockFailed {
            blocks: failed_blocks,
        }
    } else if any_undetermined {
        AgVerdict::Undetermined
    } else {
        AgVerdict::ComposedProven
    };
    session.ag.verdict = Some(verdict.clone());
    Ok(verdict)
}

pub fn render_report(state: &AgState, json: bool) -> String {
    if json {
        return serde_json::to_string_pretty(state).unwrap_or_else(|_| "{}".to_string());
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Assume-Guarantee Composition Report ({} block(s), {} contract edge(s))",
        state.blocks.len(),
        state.edges.len()
    );
    for b in &state.blocks {
        let _ = writeln!(
            out,
            "  block {:<18} top={:<18} reg_cut={:<5} status={}",
            b.name,
            b.top,
            b.registered_outputs,
            b.status.word()
        );
    }
    for e in &state.edges {
        let _ = writeln!(
            out,
            "  edge  {} --[{}]--> {} ({})",
            e.producer,
            e.contract,
            e.consumer,
            if e.registered_cut {
                "registered cut"
            } else {
                "combinational"
            }
        );
    }
    for cyc in &state.stratified_cycles {
        let _ = writeln!(out, "  stratified cycle: {}", cyc.join(" -> "));
    }
    if let Some(v) = &state.verdict {
        let _ = writeln!(out, "  verdict: {v:?}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_block(name: &str, assumes: &[&str], guarantees: &[&str], reg: bool) -> AgBlock {
        AgBlock {
            name: name.into(),
            files: vec![],
            top: name.into(),
            clock: "clk".into(),
            reset: "!rst_n".into(),
            assumes: assumes.iter().map(|s| (*s).into()).collect(),
            guarantees: guarantees.iter().map(|s| (*s).into()).collect(),
            registered_outputs: reg,
            status: AgBlockStatus::Unprocessed,
            certified_props: 0,
            traces: Vec::new(),
        }
    }

    #[test]
    fn circular_combinational_ag_rejected_but_registered_cut_accepted() {
        let mut comb_cycle = AgState {
            blocks: vec![
                mk_block("blk_a", &["c_ba"], &["c_ab"], false),
                mk_block("blk_b", &["c_ab"], &["c_ba"], false),
            ],
            ..Default::default()
        };
        assert!(matches!(
            analyze_composition(&mut comb_cycle),
            Err(AgVerdict::CircularDependency { .. })
        ));

        let mut reg_broken = AgState {
            blocks: vec![
                mk_block("blk_a", &["c_ba"], &["c_ab"], true),
                mk_block("blk_b", &["c_ab"], &["c_ba"], false),
            ],
            ..Default::default()
        };
        assert!(analyze_composition(&mut reg_broken).is_ok());
        assert_eq!(reg_broken.stratified_cycles.len(), 1);
    }

    #[test]
    fn self_loop_three_node_cycle_duplicate_and_undischarged_rejected() {
        // Direct combinational self-cycle.
        let mut self_cyc = AgState {
            blocks: vec![mk_block("self_blk", &["c_loop"], &["c_loop"], false)],
            ..Default::default()
        };
        assert!(matches!(
            analyze_composition(&mut self_cyc),
            Err(AgVerdict::CircularDependency { .. })
        ));

        // 3-block transitive combinational cycle.
        let mut tri_cyc = AgState {
            blocks: vec![
                mk_block("a", &["c_ca"], &["c_ab"], false),
                mk_block("b", &["c_ab"], &["c_bc"], false),
                mk_block("c", &["c_bc"], &["c_ca"], false),
            ],
            ..Default::default()
        };
        assert!(matches!(
            analyze_composition(&mut tri_cyc),
            Err(AgVerdict::CircularDependency { .. })
        ));

        // Duplicate guarantee producer rejected.
        let mut dup = AgState {
            blocks: vec![
                mk_block("p1", &[], &["g_shared"], true),
                mk_block("p2", &[], &["g_shared"], true),
            ],
            ..Default::default()
        };
        assert!(matches!(
            analyze_composition(&mut dup),
            Err(AgVerdict::DuplicateGuarantee { .. })
        ));

        // Undischarged internal assumption rejected.
        let mut undischarged = AgState {
            blocks: vec![mk_block("cons", &["missing_contract"], &["out_ok"], true)],
            ..Default::default()
        };
        assert!(matches!(
            analyze_composition(&mut undischarged),
            Err(AgVerdict::UndischargedAssume { .. })
        ));
    }
}
