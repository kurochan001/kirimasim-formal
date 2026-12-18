//! Formal COI Complexity Analysis, Blackbox Assistant, Setup Lint, & Counter Abstraction
//! (`get_fv_complexity`, `blackbox_assistant`, `check_fv_setup`, `report_fv_setup`,
//! `get_reset_info`, and `abstract -counter` / `report_abstractions` / `set_abstractions`).

use crate::miter::parse_full_model;
use crate::session::{Kind, Session, Status};
use informal_ir::{Entry, Model, Op, Sort};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CounterAbstraction {
    /// Signal path relative to `top` (e.g. `cnt` or `u_tmr.cnt`).
    pub signal: String,
    /// Optional threshold `K`: when set, the counter may jump forward to `K - 1`
    /// whenever `cnt < K - 1`; when `None`, the counter may jump to any width-valid value.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub threshold: Option<u64>,
}

/// Sound reduced-address / tracked-address SRAM memory abstraction (`abstract -memory`).
///
/// Replaces an unpacked `Sort::Array(BitVec(AW), BitVec(DW))` memory state with
/// `tracked_slots` frozen symbolic address registers and corresponding data word
/// registers. Writes matching a tracked address update its slot; reads matching
/// a tracked address return the exact tracked word, and misses return an
/// unconstrained primary input (sound over-approximation of all `2^AW` words).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MemoryAbstraction {
    /// Array signal path relative to `top` (e.g. `mem` or `u_sram.mem`).
    pub signal: String,
    /// Number of simultaneously tracked symbolic address slots (`>= 1`).
    pub tracked_slots: usize,
}

/// Outcome of checking whether an abstract counterexample trace concretizes on
/// the unabstracted concrete model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CexConcretization {
    /// Concrete primary-input sequence drives the concrete design to a target bad
    /// state (and replays cleanly on the concrete model).
    Genuine {
        depth: usize,
        #[serde(skip)]
        certificate: informal_engine::Certificate,
    },
    /// No concrete execution under the abstract primary-input sequence violates
    /// the property; the abstract CEX depended on an over-approximated value.
    Spurious { reason: String },
}

#[derive(Debug, Clone, Serialize)]
pub struct InstanceComplexity {
    pub instance: String,
    pub module: String,
    pub flops: usize,
    pub flop_bits: u64,
    pub memories: usize,
    pub memory_bits: u64,
    pub wide_arith: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct PropertyComplexity {
    pub property: String,
    pub flops: usize,
    pub flop_bits: u64,
    pub inputs: usize,
    pub input_bits: u64,
    pub memories: usize,
    pub memory_bits: u64,
    pub wide_arith: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct ComplexityReport {
    pub top: String,
    pub total_flops: usize,
    pub total_flop_bits: u64,
    pub total_inputs: usize,
    pub total_input_bits: u64,
    pub total_memories: usize,
    pub total_memory_bits: u64,
    pub wide_arith_ops: usize,
    pub max_wide_arith_width: u32,
    pub max_memory_words: u64,
    pub instances: Vec<InstanceComplexity>,
    pub properties: Vec<PropertyComplexity>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BboxSuggestion {
    pub kind: &'static str,
    pub target: String,
    pub command: String,
    pub reason: String,
    pub impact_bits: u64,
}

#[derive(Debug, Clone, Serialize)]
pub struct BboxAdvice {
    pub threshold_bits: u64,
    pub applied: bool,
    pub suggestions: Vec<BboxSuggestion>,
}

#[derive(Debug, Clone, Serialize)]
pub struct SetupFinding {
    pub severity: &'static str,
    pub code: &'static str,
    pub message: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct ResetSummary {
    pub configured_reset: Option<String>,
    pub rtl_resets: Vec<informal_svlang::ResetInfo>,
    pub resetless_flops: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct SetupReport {
    pub elaborated: bool,
    pub top: Option<String>,
    pub configured_clocks: Vec<String>,
    pub rtl_clocks: Vec<informal_svlang::ClockInfo>,
    pub reset: ResetSummary,
    pub undriven_signals: usize,
    pub black_boxes: Vec<String>,
    pub cut_points: Vec<String>,
    pub counter_abstractions: Vec<CounterAbstraction>,
    pub helper_assumptions: Vec<String>,
    pub unsupported_properties: Vec<String>,
    pub findings: Vec<SetupFinding>,
}

fn is_helper_sym(sym: &str) -> bool {
    let leaf = sym.rsplit('.').next().unwrap_or(sym);
    sym.starts_with("informal_")
        || leaf.starts_with("informal_")
        || leaf.starts_with("_sva_")
        || leaf.starts_with("_past_")
        || leaf.starts_with("_was_")
        || leaf.starts_with("_clk_")
}

fn is_wide_arith(op: Op) -> bool {
    matches!(
        op,
        Op::Mul | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::Smod
    )
}

fn array_shape(m: &Model, sort_id: u32) -> Option<(u64, u32)> {
    match m.sort(sort_id)? {
        Sort::Array { index, element } => {
            let aw = m.width(index)?;
            let dw = m.width(element)?;
            let words = 1u64.checked_shl(aw).unwrap_or(u64::MAX);
            Some((words, dw))
        }
        Sort::BitVec(_) => None,
    }
}

fn collect_coi_nodes(m: &Model, roots: &[u32], next_map: &HashMap<u32, Vec<u32>>) -> HashSet<u32> {
    let mut seen: HashSet<u32> = HashSet::new();
    let mut stack: Vec<u32> = roots.to_vec();
    // Also include active constraints so COI reflects environment fan-in.
    for c in m.with_op(Op::Constraint) {
        if let Some(&arg) = c.args.first() {
            stack.push(arg.unsigned_abs() as u32);
        }
    }
    while let Some(nid) = stack.pop() {
        if !seen.insert(nid) {
            continue;
        }
        let Some(l) = m.line(nid) else { continue };
        for &a in &l.args {
            stack.push(a.unsigned_abs() as u32);
        }
        if l.op == Op::State {
            if let Some(nxts) = next_map.get(&nid) {
                stack.extend(nxts.iter().copied());
            }
        }
    }
    seen
}

fn owning_instance<'a>(sym: &'a str, inst_paths: &[&'a str], top: &'a str) -> &'a str {
    let mut best = top;
    for &ip in inst_paths {
        if sym.strip_prefix(ip).is_some_and(|r| r.starts_with('.')) && ip.len() > best.len() {
            best = ip;
        }
    }
    best
}

/// Computes COI complexity metrics across the design (or for a single `prop_filter`).
pub fn fv_complexity(
    s: &mut Session,
    prop_filter: Option<&str>,
) -> Result<ComplexityReport, String> {
    if !s.elaborated {
        s.elaborate(None)
            .map_err(|e| format!("get_fv_complexity: {e:#}"))?;
    }
    let top = s.design.top.clone().unwrap_or_default();
    let task = s.current_task.clone();
    let (full_btor, _) = s.lower_for_coverage(&task, false, false)?;
    let m = parse_full_model(&full_btor)?;

    let mut next_map: HashMap<u32, Vec<u32>> = HashMap::new();
    for l in m.lines().filter(|l| matches!(l.op, Op::Next | Op::Init)) {
        if l.args.len() >= 2 {
            next_map
                .entry(l.args[0].unsigned_abs() as u32)
                .or_default()
                .push(l.args[1].unsigned_abs() as u32);
        }
    }

    // Collect property target roots (`bad` + `justice`, skipping `:precondition` / `:witness`).
    let mut prop_targets: Vec<(String, u32)> = Vec::new();
    for l in m.lines().filter(|l| matches!(l.op, Op::Bad | Op::Justice)) {
        let Some(sym) = l.symbol.as_deref() else {
            continue;
        };
        if sym.contains(':') {
            continue;
        }
        if let Some(pat) = prop_filter {
            if !crate::session::glob(pat, sym) && !sym.ends_with(&format!(".{pat}")) && sym != pat {
                continue;
            }
        }
        if let Some(&arg) = l.args.first() {
            prop_targets.push((sym.to_string(), arg.unsigned_abs() as u32));
        }
    }
    if prop_filter.is_some() && prop_targets.is_empty() {
        return Err(format!(
            "get_fv_complexity: no compiled property matching `{}`",
            prop_filter.unwrap_or_default()
        ));
    }

    let inst_map: BTreeMap<String, String> = if s.hierarchy.is_empty() {
        [(top.clone(), top.clone())].into_iter().collect()
    } else {
        s.hierarchy
            .iter()
            .map(|i| (i.path.clone(), i.module.clone()))
            .collect()
    };
    let inst_paths: Vec<&str> = inst_map.keys().map(String::as_str).collect();

    // Map node -> nearest symbolic output/state owner for attributing anonymous wide-arith ops.
    let mut node_inst: HashMap<u32, &str> = HashMap::new();
    for l in m.lines() {
        if matches!(l.op, Op::State | Op::Input) {
            if let Some(sym) = l.symbol.as_deref() {
                if !is_helper_sym(sym) {
                    let owner = owning_instance(sym, &inst_paths, &top);
                    node_inst.insert(l.id, owner);
                }
            }
        } else if l.op == Op::Output {
            if let (Some(&arg), Some(sym)) = (l.args.first(), l.symbol.as_deref()) {
                if !is_helper_sym(sym) {
                    let owner = owning_instance(sym, &inst_paths, &top);
                    node_inst.entry(arg.unsigned_abs() as u32).or_insert(owner);
                }
            }
        }
    }
    // Also attribute anonymous `Next` RHS cones (like `x * y` feeding `u_mul.prod_q`) to the register's instance.
    for l in m.with_op(Op::Next) {
        if l.args.len() >= 2 {
            let st_id = l.args[0].unsigned_abs() as u32;
            let nxt_id = l.args[1].unsigned_abs() as u32;
            if let Some(&own) = node_inst.get(&st_id) {
                if own != top {
                    node_inst.entry(nxt_id).or_insert(own);
                }
            }
        }
    }
    // Propagate instance ownership across unnamed internal nodes.
    for entry in m.entries().iter().rev() {
        let Entry::Line(l) = entry else { continue };
        if let Some(&own) = node_inst.get(&l.id) {
            if own != top {
                for &a in &l.args {
                    node_inst.entry(a.unsigned_abs() as u32).or_insert(own);
                }
            }
        }
    }
    for l in m.lines() {
        if !node_inst.contains_key(&l.id) {
            for &a in &l.args {
                if let Some(&own) = node_inst.get(&(a.unsigned_abs() as u32)) {
                    if own != top {
                        node_inst.insert(l.id, own);
                        break;
                    }
                }
            }
        }
    }

    let summarize_cone =
        |cone: &HashSet<u32>| -> (usize, u64, usize, u64, usize, u64, usize, u32, u64) {
            let mut flops = 0usize;
            let mut flop_bits = 0u64;
            let mut inputs = 0usize;
            let mut input_bits = 0u64;
            let mut memories = 0usize;
            let mut memory_bits = 0u64;
            let mut wide_arith = 0usize;
            let mut max_wide_w = 0u32;
            let mut max_mem_words = 0u64;

            for &nid in cone {
                let Some(l) = m.line(nid) else { continue };
                match l.op {
                    Op::State => {
                        let sym = l.symbol.as_deref().unwrap_or("");
                        if is_helper_sym(sym) {
                            continue;
                        }
                        if let Some(sid) = l.sort {
                            if let Some(w) = m.width(sid) {
                                flops += 1;
                                flop_bits += u64::from(w);
                            } else if let Some((words, dw)) = array_shape(&m, sid) {
                                memories += 1;
                                memory_bits =
                                    memory_bits.saturating_add(words.saturating_mul(u64::from(dw)));
                                max_mem_words = max_mem_words.max(words);
                            }
                        }
                    }
                    Op::Input => {
                        let sym = l.symbol.as_deref().unwrap_or("");
                        if is_helper_sym(sym) {
                            continue;
                        }
                        if let Some(w) = l.sort.and_then(|sid| m.width(sid)) {
                            inputs += 1;
                            input_bits += u64::from(w);
                        }
                    }
                    op if is_wide_arith(op) => {
                        if let Some(w) = l.sort.and_then(|sid| m.width(sid)) {
                            if w >= 16 {
                                wide_arith += 1;
                                max_wide_w = max_wide_w.max(w);
                            }
                        }
                    }
                    _ => {}
                }
            }
            (
                flops,
                flop_bits,
                inputs,
                input_bits,
                memories,
                memory_bits,
                wide_arith,
                max_wide_w,
                max_mem_words,
            )
        };

    let mut prop_reports = Vec::with_capacity(prop_targets.len());
    for (pname, root) in &prop_targets {
        let cone = collect_coi_nodes(&m, &[*root], &next_map);
        let (flops, flop_bits, inputs, input_bits, memories, memory_bits, wide_arith, _, _) =
            summarize_cone(&cone);
        prop_reports.push(PropertyComplexity {
            property: pname.clone(),
            flops,
            flop_bits,
            inputs,
            input_bits,
            memories,
            memory_bits,
            wide_arith,
        });
    }

    // Overall COI: union of selected properties (or all lines when design has no properties yet).
    let active_nodes: HashSet<u32> = if prop_targets.is_empty() {
        m.lines().map(|l| l.id).collect()
    } else {
        let roots: Vec<u32> = prop_targets.iter().map(|(_, r)| *r).collect();
        collect_coi_nodes(&m, &roots, &next_map)
    };

    let (
        total_flops,
        total_flop_bits,
        total_inputs,
        total_input_bits,
        total_memories,
        total_memory_bits,
        wide_arith_ops,
        max_wide_arith_width,
        max_memory_words,
    ) = summarize_cone(&active_nodes);

    let mut inst_acc: BTreeMap<&str, InstanceComplexity> = inst_map
        .iter()
        .map(|(p, mname)| {
            (
                p.as_str(),
                InstanceComplexity {
                    instance: p.clone(),
                    module: mname.clone(),
                    flops: 0,
                    flop_bits: 0,
                    memories: 0,
                    memory_bits: 0,
                    wide_arith: 0,
                },
            )
        })
        .collect();

    for &nid in &active_nodes {
        let Some(l) = m.line(nid) else { continue };
        let owner = node_inst.get(&nid).copied().unwrap_or(top.as_str());
        let Some(entry) = inst_acc.get_mut(owner) else {
            continue;
        };
        match l.op {
            Op::State => {
                let sym = l.symbol.as_deref().unwrap_or("");
                if is_helper_sym(sym) {
                    continue;
                }
                if let Some(sid) = l.sort {
                    if let Some(w) = m.width(sid) {
                        entry.flops += 1;
                        entry.flop_bits += u64::from(w);
                    } else if let Some((words, dw)) = array_shape(&m, sid) {
                        entry.memories += 1;
                        entry.memory_bits = entry
                            .memory_bits
                            .saturating_add(words.saturating_mul(u64::from(dw)));
                    }
                }
            }
            op if is_wide_arith(op) => {
                if let Some(w) = l.sort.and_then(|sid| m.width(sid)) {
                    if w >= 16 {
                        entry.wide_arith += 1;
                    }
                }
            }
            _ => {}
        }
    }

    let mut instances: Vec<InstanceComplexity> = inst_acc.into_values().collect();
    instances.sort_by(|a, b| {
        (b.flop_bits + b.memory_bits, b.wide_arith)
            .cmp(&(a.flop_bits + a.memory_bits, a.wide_arith))
    });

    Ok(ComplexityReport {
        top,
        total_flops,
        total_flop_bits,
        total_inputs,
        total_input_bits,
        total_memories,
        total_memory_bits,
        wide_arith_ops,
        max_wide_arith_width,
        max_memory_words,
        instances,
        properties: prop_reports,
    })
}

pub fn format_complexity(r: &ComplexityReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "COI complexity ({}): {} flops ({} bits), {} inputs ({} bits), {} memories ({} bits), {} wide arith ops (>=16b)",
        r.top,
        r.total_flops,
        r.total_flop_bits,
        r.total_inputs,
        r.total_input_bits,
        r.total_memories,
        r.total_memory_bits,
        r.wide_arith_ops
    );
    let _ = writeln!(
        out,
        "{:<32} {:<18} {:>7} {:>10} {:>6} {:>10} {:>10}",
        "instance", "module", "flops", "flop_bits", "mems", "mem_bits", "wide_arith"
    );
    let _ = writeln!(out, "{}", "-".repeat(98));
    for inst in &r.instances {
        let _ = writeln!(
            out,
            "{:<32} {:<18} {:>7} {:>10} {:>6} {:>10} {:>10}",
            inst.instance,
            inst.module,
            inst.flops,
            inst.flop_bits,
            inst.memories,
            inst.memory_bits,
            inst.wide_arith
        );
    }
    if !r.properties.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "{:<32} {:>7} {:>10} {:>7} {:>10} {:>6} {:>10}",
            "property", "flops", "flop_bits", "inputs", "in_bits", "mems", "wide_arith"
        );
        let _ = writeln!(out, "{}", "-".repeat(88));
        for p in &r.properties {
            let _ = writeln!(
                out,
                "{:<32} {:>7} {:>10} {:>7} {:>10} {:>6} {:>10}",
                p.property, p.flops, p.flop_bits, p.inputs, p.input_bits, p.memories, p.wide_arith
            );
        }
    }
    out
}

/// Recommends (and optionally applies) instance blackboxing and multiplier/memory auto-boxing.
pub fn blackbox_assistant(
    s: &mut Session,
    threshold_bits: u64,
    apply: bool,
) -> Result<BboxAdvice, String> {
    let rep = fv_complexity(s, None)?;
    let top_prefix = format!("{}.", rep.top);
    let mut suggestions: Vec<BboxSuggestion> = Vec::new();

    // 1. Sub-instances exceeding `threshold_bits` or containing wide datapath multipliers.
    for inst in &rep.instances {
        if inst.instance == rep.top {
            continue;
        }
        let impact = inst.flop_bits.saturating_add(inst.memory_bits);
        if impact >= threshold_bits || inst.wide_arith > 0 {
            let rel = inst
                .instance
                .strip_prefix(&top_prefix)
                .unwrap_or(&inst.instance)
                .to_string();
            // Do not auto-box an instance that owns active RTL assertions unless user manually boxes it.
            let owns_assert = s.props.iter().any(|p| {
                p.rtl
                    && p.enabled
                    && p.kind == Kind::Assert
                    && p.name.starts_with(&format!("{}.", inst.instance))
            });
            let reason = format!(
                "{} ({}) contributes {} flop bits, {} memory bits, and {} wide arithmetic ops{}",
                rel,
                inst.module,
                inst.flop_bits,
                inst.memory_bits,
                inst.wide_arith,
                if owns_assert {
                    " [contains RTL assertions: review before boxing]"
                } else {
                    ""
                }
            );
            suggestions.push(BboxSuggestion {
                kind: if owns_assert {
                    "instance_review"
                } else {
                    "instance"
                },
                command: format!("elaborate -bbox_i {{{rel}}}"),
                target: rel,
                reason,
                impact_bits: impact.max(inst.wide_arith as u64 * 16),
            });
        }
    }

    // 2. Wide arithmetic (`-bbox_mul`).
    if rep.wide_arith_ops > 0 && s.design.bbox_mul.is_none() {
        suggestions.push(BboxSuggestion {
            kind: "multiplier",
            target: "16".into(),
            command: "elaborate -bbox_mul 16".into(),
            reason: format!(
                "{} wide arithmetic operator(s) (up to {} bits) in COI",
                rep.wide_arith_ops, rep.max_wide_arith_width
            ),
            impact_bits: u64::from(rep.max_wide_arith_width) * rep.wide_arith_ops as u64,
        });
    }

    // 3. Large memories (`-bbox_a`).
    if rep.total_memories > 0
        && (rep.total_memory_bits >= threshold_bits || rep.max_memory_words >= 64)
        && s.design.bbox_a.is_none()
    {
        let min_words = if let Some(d) = &s.elab {
            d.stats
                .as_ref()
                .and_then(|st| st.memories.iter().map(|m| m.words).min())
                .unwrap_or(rep.max_memory_words)
        } else {
            rep.max_memory_words
        }
        .max(1);
        suggestions.push(BboxSuggestion {
            kind: "memory",
            target: min_words.to_string(),
            command: format!("elaborate -bbox_a {min_words}"),
            reason: format!(
                "{} memory array(s) ({} total bits, up to {} words) in COI",
                rep.total_memories, rep.total_memory_bits, rep.max_memory_words
            ),
            impact_bits: rep.total_memory_bits,
        });
    }

    suggestions.sort_by_key(|a| std::cmp::Reverse(a.impact_bits));

    if apply && !suggestions.is_empty() {
        let mut changed = false;
        for sug in &suggestions {
            match sug.kind {
                "instance" => {
                    if !s.design.bbox_instances.contains(&sug.target) {
                        s.design.bbox_instances.push(sug.target.clone());
                        changed = true;
                    }
                }
                "multiplier" if s.design.bbox_mul.is_none() => {
                    s.design.bbox_mul = Some(16);
                    changed = true;
                }
                "memory" if s.design.bbox_a.is_none() => {
                    if let Ok(n) = sug.target.parse::<usize>() {
                        s.design.bbox_a = Some(n);
                        changed = true;
                    }
                }
                _ => {}
            }
        }
        if changed {
            s.elaborate(None)
                .map_err(|e| format!("blackbox_assistant -apply: {e:#}"))?;
        }
    }

    Ok(BboxAdvice {
        threshold_bits,
        applied: apply,
        suggestions,
    })
}

pub fn format_bbox_advice(adv: &BboxAdvice) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "blackbox_assistant (threshold={} bits, applied={}): {} recommendation(s)",
        adv.threshold_bits,
        adv.applied,
        adv.suggestions.len()
    );
    for s in &adv.suggestions {
        let _ = writeln!(out, "  [{}] {}  -- {}", s.kind, s.command, s.reason);
    }
    out
}

/// Audits formal setup completeness (`check_fv_setup`, `report_fv_setup`, `get_reset_info`).
pub fn check_fv_setup(s: &Session) -> SetupReport {
    let configured_clocks: Vec<String> = s.clocks.iter().map(|c| c.signal.clone()).collect();
    let stats = s.elab.as_ref().and_then(|d| d.stats.as_ref());
    let rtl_clocks = stats.map(|st| st.clocks.clone()).unwrap_or_default();
    let rtl_resets = stats.map(|st| st.resets.clone()).unwrap_or_default();
    let total_flops = stats.map_or(0, |st| st.flops);
    let reset_regs: usize = rtl_resets.iter().map(|r| r.registers).sum();
    let resetless_flops = total_flops.saturating_sub(reset_regs);
    let undriven_signals = stats.map_or(0, |st| st.undriven);

    let unsupported_properties: Vec<String> = s
        .elab
        .as_ref()
        .map(|d| {
            d.properties
                .iter()
                .filter_map(|p| {
                    p.unsupported
                        .as_ref()
                        .or(p.error.as_ref())
                        .map(|why| format!("{}: {why}", p.name))
                })
                .collect()
        })
        .unwrap_or_default();

    let mut findings = Vec::new();
    if !s.elaborated {
        findings.push(SetupFinding {
            severity: "warning",
            code: "SETUP-NO-ELAB",
            message: "design has not been elaborated yet (`elaborate` / `read_file`)".into(),
        });
    }
    if total_flops > 0 && configured_clocks.is_empty() {
        findings.push(SetupFinding {
            severity: "warning",
            code: "SETUP-NO-CLOCK",
            message: format!(
                "design has {total_flops} flop(s) (RTL clocks: {}) but no `clock` command was configured",
                rtl_clocks
                    .iter()
                    .map(|c| c.signal.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        });
    }
    if total_flops > 0 && s.reset.is_none() {
        findings.push(SetupFinding {
            severity: "warning",
            code: "SETUP-NO-RESET",
            message:
                "sequential design has no `reset` configured (`reset -none` or `reset <expr>`)"
                    .into(),
        });
    }
    if undriven_signals > 0 {
        findings.push(SetupFinding {
            severity: "info",
            code: "SETUP-UNDRIVEN",
            message: format!(
                "{undriven_signals} internal signal range(s) have no driver and act as free inputs"
            ),
        });
    }
    if resetless_flops > 0 {
        findings.push(SetupFinding {
            severity: "info",
            code: "SETUP-RESETLESS-FLOPS",
            message: format!(
                "{resetless_flops} of {total_flops} flop(s) have no asynchronous reset (may have sync reset or start uninitialized; run `check_xprop` to audit)"
            ),
        });
    }
    if !s.assumed_from_assert.is_empty() {
        findings.push(SetupFinding {
            severity: "info",
            code: "SETUP-ASSUME-FROM-ASSERT",
            message: format!(
                "{} helper assumption(s) promoted via `assume -from_assert`: {} (discharge original assertions independently for sound assume-guarantee)",
                s.assumed_from_assert.len(),
                s.assumed_from_assert.join(", ")
            ),
        });
    }
    if !s.counter_abstractions.is_empty() {
        findings.push(SetupFinding {
            severity: "info",
            code: "SETUP-COUNTER-ABSTRACT",
            message: format!(
                "{} over-approximate counter abstraction(s) active (`proven` is sound; `cex` may use an abstract counter jump)",
                s.counter_abstractions.len()
            ),
        });
    }
    for u in &unsupported_properties {
        findings.push(SetupFinding {
            severity: "warning",
            code: "SETUP-UNSUPPORTED-PROP",
            message: u.clone(),
        });
    }
    for p in &s.props {
        if let Status::Error { message } = &p.status {
            findings.push(SetupFinding {
                severity: "error",
                code: "SETUP-PROP-ERROR",
                message: format!("{}: {message}", p.name),
            });
        }
    }

    let mut black_boxes = s.design.bbox.clone();
    black_boxes.extend(s.design.bbox_instances.iter().cloned());
    let cut_points = s.stopats_of(&s.current_task).to_vec();

    SetupReport {
        elaborated: s.elaborated,
        top: s.design.top.clone(),
        configured_clocks,
        rtl_clocks,
        reset: ResetSummary {
            configured_reset: s.reset.clone(),
            rtl_resets,
            resetless_flops,
        },
        undriven_signals,
        black_boxes,
        cut_points,
        counter_abstractions: s.counter_abstractions.clone(),
        helper_assumptions: s.assumed_from_assert.clone(),
        unsupported_properties,
        findings,
    }
}

pub fn format_setup_report(r: &SetupReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "FV setup report (elaborated={}, top={}):",
        r.elaborated,
        r.top.as_deref().unwrap_or("-")
    );
    let _ = writeln!(
        out,
        "  clocks (configured): {}",
        if r.configured_clocks.is_empty() {
            "none".into()
        } else {
            r.configured_clocks.join(", ")
        }
    );
    let _ = writeln!(
        out,
        "  reset  (configured): {} (resetless flops: {})",
        r.reset.configured_reset.as_deref().unwrap_or("none"),
        r.reset.resetless_flops
    );
    let _ = writeln!(out, "  undriven signals   : {}", r.undriven_signals);
    let _ = writeln!(
        out,
        "  black boxes        : {}",
        if r.black_boxes.is_empty() {
            "none".into()
        } else {
            r.black_boxes.join(", ")
        }
    );
    let _ = writeln!(
        out,
        "  cut points         : {}",
        if r.cut_points.is_empty() {
            "none".into()
        } else {
            r.cut_points.join(", ")
        }
    );
    let _ = writeln!(
        out,
        "  abstractions       : {}",
        if r.counter_abstractions.is_empty() {
            "none".into()
        } else {
            format_abstractions(&r.counter_abstractions)
        }
    );
    let _ = writeln!(
        out,
        "  helper assumes     : {}",
        if r.helper_assumptions.is_empty() {
            "none".into()
        } else {
            r.helper_assumptions.join(", ")
        }
    );
    if r.findings.is_empty() {
        let _ = writeln!(out, "  status             : clean (0 findings)");
    } else {
        let _ = writeln!(out, "  findings ({}):", r.findings.len());
        for f in &r.findings {
            let _ = writeln!(out, "    [{}] {}: {}", f.severity, f.code, f.message);
        }
    }
    out
}

pub fn format_abstractions(abs: &[CounterAbstraction]) -> String {
    if abs.is_empty() {
        return String::new();
    }
    abs.iter()
        .map(|a| match a.threshold {
            Some(k) => format!("counter {} (threshold={k})", a.signal),
            None => format!("counter {} (free)", a.signal),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn bits_of_u64_msb_first(val: u64, width: u32) -> String {
    (0..width)
        .rev()
        .map(|bit| {
            if bit < 64 && ((val >> bit) & 1) == 1 {
                '1'
            } else {
                '0'
            }
        })
        .collect()
}

/// Applies sound over-approximate counter jump abstractions (`abstract -counter <sig> [-threshold K]`)
/// to a lowered Btor2 model (including any `; informal-trace-outputs` section).
pub fn apply_counter_abstractions(
    full_btor: &str,
    abstractions: &[CounterAbstraction],
    top: Option<&str>,
) -> Result<String, String> {
    if abstractions.is_empty() {
        return Ok(full_btor.to_string());
    }
    let m = parse_full_model(full_btor)?;

    // Resolve each abstraction's target `Op::State` line ID and BitVec width.
    let mut state_abs: HashMap<u32, &CounterAbstraction> = HashMap::new();
    for abs in abstractions {
        let mut cands = vec![abs.signal.clone()];
        if let Some(t) = top.filter(|t| !t.is_empty()) {
            if let Some(rest) = abs.signal.strip_prefix(t).and_then(|r| r.strip_prefix('.')) {
                cands.push(rest.to_string());
            } else {
                cands.push(format!("{t}.{}", abs.signal));
            }
        }
        let found = m.with_op(Op::State).find(|l| {
            l.symbol
                .as_deref()
                .is_some_and(|sym| cands.iter().any(|c| c == sym))
        });
        let Some(st_line) = found else {
            return Err(format!(
                "abstract -counter: state register `{}` not found in lowered model",
                abs.signal
            ));
        };
        let Some(_w) = st_line.sort.and_then(|sid| m.width(sid)) else {
            return Err(format!(
                "abstract -counter: `{}` is not a bit-vector register",
                abs.signal
            ));
        };
        state_abs.insert(st_line.id, abs);
    }

    let mut out = String::new();
    let mut next_id: u32 = 1;
    let mut alloc = || -> u32 {
        let id = next_id;
        next_id += 1;
        id
    };

    let mut sort_map: HashMap<u32, u32> = HashMap::new();
    let mut sort1: Option<u32> = None;
    for entry in m.entries() {
        if let Entry::Sort { id, sort, symbol } = entry {
            let sid = alloc();
            match *sort {
                Sort::BitVec(w) => {
                    let _ = write!(out, "{sid} sort bitvec {w}");
                    if w == 1 && sort1.is_none() {
                        sort1 = Some(sid);
                    }
                }
                Sort::Array { index, element } => {
                    let ix = sort_map[&index];
                    let el = sort_map[&element];
                    let _ = write!(out, "{sid} sort array {ix} {el}");
                }
            }
            if let Some(sym) = symbol {
                let _ = write!(out, " {sym}");
            }
            out.push('\n');
            sort_map.insert(*id, sid);
        }
    }
    let sort1 = match sort1 {
        Some(s1) => s1,
        None => {
            let s1 = alloc();
            let _ = writeln!(out, "{s1} sort bitvec 1");
            s1
        }
    };

    let mut node_map: HashMap<u32, u32> = HashMap::new();
    let mut trace_outputs: Vec<(i64, Option<String>)> = Vec::new();
    let tr = |arg: i64, map: &HashMap<u32, u32>| -> i64 {
        let base = arg.unsigned_abs() as u32;
        let mapped = map[&base] as i64;
        if arg < 0 {
            -mapped
        } else {
            mapped
        }
    };

    for l in m.lines() {
        if l.op == Op::Output {
            let mapped = tr(l.args[0], &node_map);
            trace_outputs.push((mapped, l.symbol.clone()));
            continue;
        }
        if l.op == Op::Next {
            let orig_st = l.args[0].unsigned_abs() as u32;
            if let Some(abs) = state_abs.get(&orig_st) {
                let orig_srt = l.sort.unwrap();
                let w = m.width(orig_srt).unwrap_or(1);
                let srt = sort_map[&orig_srt];
                let st_new = node_map[&orig_st];
                let orig_nxt = tr(l.args[1], &node_map);
                let clean: String = abs
                    .signal
                    .chars()
                    .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                    .collect();

                let jump_en = alloc();
                let _ = writeln!(out, "{jump_en} input {sort1} informal_abs_jump_{clean}");
                let mux_nxt = match abs.threshold {
                    Some(k) => {
                        let target_val = k.saturating_sub(1);
                        let bits = bits_of_u64_msb_first(target_val, w);
                        let c_id = alloc();
                        let _ = writeln!(out, "{c_id} const {srt} {bits}");
                        let below = alloc();
                        let _ = writeln!(out, "{below} ult {sort1} {st_new} {c_id}");
                        let do_jump = alloc();
                        let _ = writeln!(out, "{do_jump} and {sort1} {jump_en} {below}");
                        let mux = alloc();
                        let _ = writeln!(out, "{mux} ite {srt} {do_jump} {c_id} {orig_nxt}");
                        mux
                    }
                    None => {
                        let free_val = alloc();
                        let _ = writeln!(out, "{free_val} input {srt} informal_abs_val_{clean}");
                        let mux = alloc();
                        let _ = writeln!(out, "{mux} ite {srt} {jump_en} {free_val} {orig_nxt}");
                        mux
                    }
                };
                let nid = alloc();
                let _ = write!(out, "{nid} next {srt} {st_new} {mux_nxt}");
                if let Some(sym) = &l.symbol {
                    let _ = write!(out, " {sym}");
                }
                out.push('\n');
                node_map.insert(l.id, nid);
                continue;
            }
        }

        let nid = alloc();
        let _ = write!(out, "{nid} {}", l.op.name());
        if let Some(s) = l.sort {
            let _ = write!(out, " {}", sort_map[&s]);
        }
        if l.op == Op::Justice {
            let _ = write!(out, " {}", l.args.len());
        }
        for &a in &l.args {
            let _ = write!(out, " {}", tr(a, &node_map));
        }
        for n in &l.nums {
            let _ = write!(out, " {n}");
        }
        if let Some(sym) = &l.symbol {
            let _ = write!(out, " {sym}");
        }
        out.push('\n');
        node_map.insert(l.id, nid);
    }

    if !trace_outputs.is_empty() && full_btor.contains(informal_svlang::TRACE_MARKER) {
        let _ = writeln!(out, "{}", informal_svlang::TRACE_MARKER);
        for (arg, sym) in trace_outputs {
            let oid = alloc();
            let _ = write!(out, "{oid} output {arg}");
            if let Some(s) = sym {
                let _ = write!(out, " {s}");
            }
            out.push('\n');
        }
    }

    Ok(out)
}

pub fn format_memory_abstractions(abs: &[MemoryAbstraction]) -> String {
    if abs.is_empty() {
        return String::new();
    }
    abs.iter()
        .map(|a| format!("memory {} (slots={})", a.signal, a.tracked_slots))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Applies sound tracked-address (reduced-address) memory abstractions
/// (`abstract -memory <sig> [-slots K]`) to a lowered Btor2 model.
///
/// Replaces each targeted `Sort::Array(BitVec(AW), BitVec(DW))` state with `K`
/// frozen symbolic address registers (`next(addr_i) = addr_i`) and `K` word
/// registers (`val_i`). Array writes update matching slots; array reads return
/// the matching slot's word on address hit and a free unconstrained primary
/// input on miss. Unused `Sort::Array` declarations are pruned so pure bit-level
/// solvers (`informal-ic3` + Certifaiger) can prove the abstracted model directly.
pub fn apply_memory_abstractions(
    full_btor: &str,
    abstractions: &[MemoryAbstraction],
    top: Option<&str>,
) -> Result<String, String> {
    if abstractions.is_empty() {
        return Ok(full_btor.to_string());
    }
    let m = parse_full_model(full_btor)?;

    // Resolve each target array `Op::State` line ID and its `(index_sort, elem_sort)`.
    let mut target_arrays: HashMap<u32, (&MemoryAbstraction, u32, u32)> = HashMap::new();
    for abs in abstractions {
        let mut cands = vec![abs.signal.clone()];
        if let Some(t) = top.filter(|t| !t.is_empty()) {
            if let Some(rest) = abs.signal.strip_prefix(t).and_then(|r| r.strip_prefix('.')) {
                cands.push(rest.to_string());
            } else {
                cands.push(format!("{t}.{}", abs.signal));
            }
        }
        let found = m.with_op(Op::State).find(|l| {
            l.symbol
                .as_deref()
                .is_some_and(|sym| cands.iter().any(|c| c == sym))
        });
        let Some(st_line) = found else {
            return Err(format!(
                "abstract -memory: array state `{}` not found in lowered model",
                abs.signal
            ));
        };
        let Some(Sort::Array { index, element }) = st_line.sort.and_then(|sid| m.sort(sid)) else {
            return Err(format!(
                "abstract -memory: `{}` is not an array state",
                abs.signal
            ));
        };
        target_arrays.insert(st_line.id, (abs, index, element));
    }

    // Track which array sorts remain in use by unabstracted array states.
    let mut kept_array_sorts: HashSet<u32> = HashSet::new();
    for l in m.lines() {
        if l.op == Op::State && !target_arrays.contains_key(&l.id) {
            if let Some(sid) = l.sort {
                if matches!(m.sort(sid), Some(Sort::Array { .. })) {
                    kept_array_sorts.insert(sid);
                }
            }
        }
    }

    let mut out = String::new();
    let mut next_id: u32 = 1;
    let mut alloc = || -> u32 {
        let id = next_id;
        next_id += 1;
        id
    };

    let mut sort_map: HashMap<u32, u32> = HashMap::new();
    let mut sort1: Option<u32> = None;
    for entry in m.entries() {
        if let Entry::Sort { id, sort, symbol } = entry {
            match *sort {
                Sort::BitVec(w) => {
                    let sid = alloc();
                    let _ = write!(out, "{sid} sort bitvec {w}");
                    if w == 1 && sort1.is_none() {
                        sort1 = Some(sid);
                    }
                    if let Some(sym) = symbol {
                        let _ = write!(out, " {sym}");
                    }
                    out.push('\n');
                    sort_map.insert(*id, sid);
                }
                Sort::Array { index, element } => {
                    if kept_array_sorts.contains(id) {
                        let sid = alloc();
                        let ix = sort_map[&index];
                        let el = sort_map[&element];
                        let _ = write!(out, "{sid} sort array {ix} {el}");
                        if let Some(sym) = symbol {
                            let _ = write!(out, " {sym}");
                        }
                        out.push('\n');
                        sort_map.insert(*id, sid);
                    }
                }
            }
        }
    }
    let sort1 = match sort1 {
        Some(s1) => s1,
        None => {
            let s1 = alloc();
            let _ = writeln!(out, "{s1} sort bitvec 1");
            s1
        }
    };

    // For every original node ID representing an abstracted array expression:
    // store `slots` of `(valid_bit, addr_bv, val_bv)` forming a sound K-slot MRU
    // write-tracking cache (hits return exact written value; misses return a free
    // unconstrained primary input, soundly over-approximating all 2^AW words).
    #[derive(Clone)]
    struct AbsArrayExpr {
        clean: String,
        idx_sort: u32,
        elem_sort: u32,
        slots: Vec<(i64, i64, i64)>, // (valid: 1b, addr: idx_sort, val: elem_sort)
    }

    let z1_global = alloc();
    let _ = writeln!(out, "{z1_global} zero {sort1}");
    let o1_global = alloc();
    let _ = writeln!(out, "{o1_global} one {sort1}");

    let mut node_map: HashMap<u32, u32> = HashMap::new();
    let mut array_exprs: HashMap<u32, AbsArrayExpr> = HashMap::new();
    let mut pending_next: Vec<(u32, u32, i64)> = Vec::new();
    let mut trace_outputs: Vec<(i64, Option<String>)> = Vec::new();
    let mut miss_seq: usize = 0;

    let tr = |arg: i64, map: &HashMap<u32, u32>| -> Result<i64, String> {
        let base = arg.unsigned_abs() as u32;
        let mapped = *map
            .get(&base)
            .ok_or_else(|| format!("abstract -memory: unresolved node ref {arg}"))?
            as i64;
        Ok(if arg < 0 { -mapped } else { mapped })
    };

    for l in m.lines() {
        if l.op == Op::Output {
            let base = l.args[0].unsigned_abs() as u32;
            if !array_exprs.contains_key(&base) {
                if let Ok(mapped) = tr(l.args[0], &node_map) {
                    trace_outputs.push((mapped, l.symbol.clone()));
                }
            }
            continue;
        }

        if l.op == Op::State {
            if let Some(&(abs, idx_s, elem_s)) = target_arrays.get(&l.id) {
                let idx_sort = sort_map[&idx_s];
                let elem_sort = sort_map[&elem_s];
                let clean: String = abs
                    .signal
                    .chars()
                    .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                    .collect();
                let n_slots = abs.tracked_slots.max(1);
                let z_idx = alloc();
                let _ = writeln!(out, "{z_idx} zero {idx_sort}");
                let z_elem = alloc();
                let _ = writeln!(out, "{z_elem} zero {elem_sort}");
                let mut slots = Vec::with_capacity(n_slots);
                for slot_idx in 0..n_slots {
                    let vld = alloc();
                    let _ = writeln!(
                        out,
                        "{vld} state {sort1} informal_abs_mem_vld_{clean}_{slot_idx}"
                    );
                    let iv = alloc();
                    let _ = writeln!(out, "{iv} init {sort1} {vld} {z1_global}");
                    let adr = alloc();
                    let _ = writeln!(
                        out,
                        "{adr} state {idx_sort} informal_abs_mem_addr_{clean}_{slot_idx}"
                    );
                    let ia = alloc();
                    let _ = writeln!(out, "{ia} init {idx_sort} {adr} {z_idx}");
                    let val = alloc();
                    let _ = writeln!(
                        out,
                        "{val} state {elem_sort} informal_abs_mem_val_{clean}_{slot_idx}"
                    );
                    let idata = alloc();
                    let _ = writeln!(out, "{idata} init {elem_sort} {val} {z_elem}");
                    slots.push((vld as i64, adr as i64, val as i64));
                }
                array_exprs.insert(
                    l.id,
                    AbsArrayExpr {
                        clean,
                        idx_sort,
                        elem_sort,
                        slots,
                    },
                );
                continue;
            }
        }

        if l.op == Op::Init {
            let st_orig = l.args[0].unsigned_abs() as u32;
            if array_exprs.contains_key(&st_orig) {
                // Slot valids already initialize to 0 (sound over-approximation of any initial contents).
                continue;
            }
        }

        if l.op == Op::Write {
            let arr_orig = l.args[0].unsigned_abs() as u32;
            if let Some(ae) = array_exprs.get(&arr_orig).cloned() {
                let waddr = tr(l.args[1], &node_map)?;
                let wdata = tr(l.args[2], &node_map)?;
                let k = ae.slots.len();
                // Check if `waddr` already resides in any valid slot.
                let mut hit_bits = Vec::with_capacity(k);
                let mut any_hit = z1_global as i64;
                for &(vld, adr, _) in &ae.slots {
                    let eq = alloc();
                    let _ = writeln!(out, "{eq} eq {sort1} {adr} {waddr}");
                    let h = alloc();
                    let _ = writeln!(out, "{h} and {sort1} {vld} {eq}");
                    hit_bits.push(h as i64);
                    let or_id = alloc();
                    let _ = writeln!(out, "{or_id} or {sort1} {any_hit} {h}");
                    any_hit = or_id as i64;
                }
                // On hit: update matching slot's value in place.
                // On miss: insert `(1, waddr, wdata)` into slot 0 and shift `i -> i+1` (evicting slot K-1).
                let mut new_slots = Vec::with_capacity(k);
                for i in 0..k {
                    let (cur_v, cur_a, cur_d) = ae.slots[i];
                    let hit_d = alloc();
                    let _ = writeln!(
                        out,
                        "{hit_d} ite {} {} {wdata} {cur_d}",
                        ae.elem_sort, hit_bits[i]
                    );
                    let (miss_v, miss_a, miss_d) = if i == 0 {
                        (o1_global as i64, waddr, wdata)
                    } else {
                        ae.slots[i - 1]
                    };
                    let nv = alloc();
                    let _ = writeln!(out, "{nv} ite {sort1} {any_hit} {cur_v} {miss_v}");
                    let na = alloc();
                    let _ = writeln!(out, "{na} ite {} {any_hit} {cur_a} {miss_a}", ae.idx_sort);
                    let nd = alloc();
                    let _ = writeln!(out, "{nd} ite {} {any_hit} {hit_d} {miss_d}", ae.elem_sort);
                    new_slots.push((nv as i64, na as i64, nd as i64));
                }
                array_exprs.insert(
                    l.id,
                    AbsArrayExpr {
                        clean: ae.clean,
                        idx_sort: ae.idx_sort,
                        elem_sort: ae.elem_sort,
                        slots: new_slots,
                    },
                );
                continue;
            }
        }

        if l.op == Op::Ite && l.args.len() == 3 {
            let t_orig = l.args[1].unsigned_abs() as u32;
            let e_orig = l.args[2].unsigned_abs() as u32;
            if let (Some(ta), Some(ea)) = (
                array_exprs.get(&t_orig).cloned(),
                array_exprs.get(&e_orig).cloned(),
            ) {
                if ta.slots.len() == ea.slots.len() {
                    let cond = tr(l.args[0], &node_map)?;
                    let mut new_slots = Vec::with_capacity(ta.slots.len());
                    for (&(tv, ta_adr, td), &(ev, ea_adr, ed)) in ta.slots.iter().zip(&ea.slots) {
                        let mv = alloc();
                        let _ = writeln!(out, "{mv} ite {sort1} {cond} {tv} {ev}");
                        let ma = alloc();
                        let _ = writeln!(out, "{ma} ite {} {cond} {ta_adr} {ea_adr}", ta.idx_sort);
                        let md = alloc();
                        let _ = writeln!(out, "{md} ite {} {cond} {td} {ed}", ta.elem_sort);
                        new_slots.push((mv as i64, ma as i64, md as i64));
                    }
                    array_exprs.insert(
                        l.id,
                        AbsArrayExpr {
                            clean: ta.clean,
                            idx_sort: ta.idx_sort,
                            elem_sort: ta.elem_sort,
                            slots: new_slots,
                        },
                    );
                    continue;
                }
            }
        }

        if l.op == Op::Read {
            let arr_orig = l.args[0].unsigned_abs() as u32;
            if let Some(ae) = array_exprs.get(&arr_orig).cloned() {
                let raddr = tr(l.args[1], &node_map)?;
                let miss = alloc();
                let _ = writeln!(
                    out,
                    "{miss} input {} informal_abs_mem_miss_{}_{miss_seq}",
                    ae.elem_sort, ae.clean
                );
                miss_seq += 1;
                let mut cur = miss as i64;
                for &(vld, adr, val) in ae.slots.iter().rev() {
                    let eq = alloc();
                    let _ = writeln!(out, "{eq} eq {sort1} {raddr} {adr}");
                    let hit = alloc();
                    let _ = writeln!(out, "{hit} and {sort1} {vld} {eq}");
                    let sel = alloc();
                    let _ = writeln!(out, "{sel} ite {} {hit} {val} {cur}", ae.elem_sort);
                    cur = sel as i64;
                }
                node_map.insert(l.id, cur as u32);
                continue;
            }
        }

        if l.op == Op::Next {
            let st_orig = l.args[0].unsigned_abs() as u32;
            if let Some(st_ae) = array_exprs.get(&st_orig).cloned() {
                let nxt_orig = l.args[1].unsigned_abs() as u32;
                let nxt_ae = array_exprs.get(&nxt_orig).cloned().ok_or_else(|| {
                    format!(
                        "abstract -memory: next-state expression {nxt_orig} for `{}` is not tracked",
                        st_ae.clean
                    )
                })?;
                for (&(sv, sa, sd), &(nv, na, nd)) in st_ae.slots.iter().zip(&nxt_ae.slots) {
                    pending_next.push((sort1, sv as u32, nv));
                    pending_next.push((st_ae.idx_sort, sa as u32, na));
                    pending_next.push((st_ae.elem_sort, sd as u32, nd));
                }
                continue;
            }
        }

        let nid = alloc();
        let _ = write!(out, "{nid} {}", l.op.name());
        if let Some(s) = l.sort {
            let _ = write!(out, " {}", sort_map[&s]);
        }
        if l.op == Op::Justice {
            let _ = write!(out, " {}", l.args.len());
        }
        for &a in &l.args {
            let _ = write!(out, " {}", tr(a, &node_map)?);
        }
        for n in &l.nums {
            let _ = write!(out, " {n}");
        }
        if let Some(sym) = &l.symbol {
            let _ = write!(out, " {sym}");
        }
        out.push('\n');
        node_map.insert(l.id, nid);
    }

    for (srt, st, nxt) in pending_next {
        let nid = alloc();
        let _ = writeln!(out, "{nid} next {srt} {st} {nxt}");
    }

    if !trace_outputs.is_empty() && full_btor.contains(informal_svlang::TRACE_MARKER) {
        let _ = writeln!(out, "{}", informal_svlang::TRACE_MARKER);
        for (arg, sym) in trace_outputs {
            let oid = alloc();
            let _ = write!(out, "{oid} output {arg}");
            if let Some(s) = sym {
                let _ = write!(out, " {s}");
            }
            out.push('\n');
        }
    }

    Ok(out)
}

/// Checks whether a counterexample trace found on an abstracted model (`abstract_btor`)
/// concretizes on the unabstracted concrete model (`concrete_btor`).
///
/// Extracts the concrete primary-input assignment sequence `(0..=d)` from `abstract_cert`
/// (matching every non-helper concrete `Op::Input` by symbol name, ignoring abstraction
/// inputs such as blackbox outputs, `stopat` cutpoints, counter-jump inputs, and
/// memory-miss inputs), pins those exact primary inputs on `concrete_btor`, and checks
/// whether a valid concrete execution reaches `bad` within `d` steps.
///
/// - `CexConcretization::Genuine`: concrete trace reaches `bad` (and for bit-level
///   models is independently verified by `informal_bmc::certify::replay_unsafe` on the
///   unmodified concrete AIG).
/// - `CexConcretization::Spurious`: concrete model cannot reach `bad` under the abstract
///   input sequence.
pub fn concretize_cex_on_concrete_model(
    abstract_btor: &str,
    abstract_cert: &informal_engine::Certificate,
    concrete_btor: &str,
    engines: &[std::sync::Arc<dyn informal_engine::Engine>],
    workdir: &std::path::Path,
    timeout: std::time::Duration,
) -> Result<CexConcretization, String> {
    use informal_engine::{CheckRequest, Engine, ModelFormat, RunContext, Verdict};

    let informal_engine::Certificate::Trace { inputs: abs_frames, .. } = abstract_cert else {
        return Err("concretize_cex: expected Certificate::Trace".into());
    };
    if abs_frames.is_empty() {
        return Err("concretize_cex: abstract trace has 0 frames".into());
    }
    let depth = abs_frames.len() - 1;

    let (abs_core, _) = informal_svlang::split_trace(abstract_btor);
    let (conc_core, _) = informal_svlang::split_trace(concrete_btor);
    let abs_m = informal_ir::parse(abs_core)
        .map_err(|e| format!("concretize_cex (parse abstract btor2): {e}"))?;
    let conc_m = informal_ir::parse(conc_core)
        .map_err(|e| format!("concretize_cex (parse concrete btor2): {e}"))?;

    let abs_layout = informal_aig::btor::bit_layout(&abs_m)
        .map_err(|e| format!("concretize_cex (abstract bit_layout): {e:#}"))?;
    let mut abs_in_by_name: HashMap<String, (usize, u32)> = HashMap::new();
    for inp in &abs_layout.inputs {
        if !inp.name.is_empty() {
            abs_in_by_name.insert(inp.name.clone(), (inp.input_offset, inp.width as u32));
        }
    }

    // Build pinned concrete Btor2: copy concrete model + add a step counter + pin every
    // matched primary input at each step t in 0..=depth.
    let mut next_id = conc_m.last_id().unwrap_or(0) + 1;
    let mut alloc = || -> u32 {
        let id = next_id;
        next_id += 1;
        id
    };

    let mut pinned = String::from(conc_core);
    if !pinned.ends_with('\n') {
        pinned.push('\n');
    }

    let step_w = (usize::BITS - (depth + 2).leading_zeros()).max(2);
    let sort1 = alloc();
    let _ = writeln!(pinned, "{sort1} sort bitvec 1");
    let sort_step = alloc();
    let _ = writeln!(pinned, "{sort_step} sort bitvec {step_w}");
    let z_step = alloc();
    let _ = writeln!(pinned, "{z_step} zero {sort_step}");
    let one_step = alloc();
    let _ = writeln!(pinned, "{one_step} one {sort_step}");
    let step_st = alloc();
    let _ = writeln!(pinned, "{step_st} state {sort_step} informal_conc_step");
    let step_init = alloc();
    let _ = writeln!(pinned, "{step_init} init {sort_step} {step_st} {z_step}");
    let step_inc = alloc();
    let _ = writeln!(pinned, "{step_inc} add {sort_step} {step_st} {one_step}");
    let step_next = alloc();
    let _ = writeln!(pinned, "{step_next} next {sort_step} {step_st} {step_inc}");

    // Match concrete non-helper inputs against abstract trace inputs.
    let mut matched_inputs: Vec<(u32, u32, usize, u32)> = Vec::new();
    for l in conc_m.with_op(Op::Input) {
        let Some(sym) = l.symbol.as_deref() else {
            continue;
        };
        if is_helper_sym(sym) || sym.contains("informal_x_") || sym.ends_with("_undriven") {
            continue;
        }
        let Some(srt) = l.sort else { continue };
        let Some(w) = conc_m.width(srt) else { continue };
        if let Some(&(off, aw)) = abs_in_by_name.get(sym) {
            if aw == w {
                matched_inputs.push((l.id, srt, off, w));
            }
        }
    }

    for (t, frame) in abs_frames.iter().enumerate() {
        let frame_bytes = frame.as_bytes();
        let t_bits = bits_of_u64_msb_first(t as u64, step_w);
        let t_const = alloc();
        let _ = writeln!(pinned, "{t_const} const {sort_step} {t_bits}");
        let at_t = alloc();
        let _ = writeln!(pinned, "{at_t} eq {sort1} {step_st} {t_const}");

        for &(in_id, in_srt, off, w) in &matched_inputs {
            let mut val_msb = String::with_capacity(w as usize);
            for bit in (0..w as usize).rev() {
                let ch = frame_bytes
                    .get(off + bit)
                    .copied()
                    .map(|b| if b == b'1' { '1' } else { '0' })
                    .unwrap_or('0');
                val_msb.push(ch);
            }
            let cval = alloc();
            let _ = writeln!(pinned, "{cval} const {in_srt} {val_msb}");
            let eq = alloc();
            let _ = writeln!(pinned, "{eq} eq {sort1} {in_id} {cval}");
            let imp = alloc();
            let _ = writeln!(pinned, "{imp} implies {sort1} {at_t} {eq}");
            let cid = alloc();
            let _ = writeln!(pinned, "{cid} constraint {imp}");
        }
    }

    std::fs::create_dir_all(workdir).map_err(|e| format!("concretize_cex: {e}"))?;
    let seq = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let pinned_path = workdir.join(format!("concretize_{}_{seq}.btor2", std::process::id()));
    std::fs::write(&pinned_path, &pinned).map_err(|e| format!("concretize_cex: {e}"))?;

    let has_arrays = conc_core.contains(" sort array ");
    let mut req = CheckRequest::new(pinned_path.clone(), ModelFormat::Btor2, timeout);
    req.max_depth = Some(depth as u32);

    let res = if has_arrays {
        let word_eng = engines
            .iter()
            .find(|e| {
                let c = e.capabilities();
                c.formats.contains(&ModelFormat::Btor2)
                    && c.domain == informal_engine::EngineDomain::WordLevel
                    && c.kind == informal_engine::EngineKind::Bmc
            })
            .or_else(|| {
                engines.iter().find(|e| {
                    let c = e.capabilities();
                    c.formats.contains(&ModelFormat::Btor2)
                        && c.domain == informal_engine::EngineDomain::WordLevel
                })
            });
        let Some(eng) = word_eng else {
            let _ = std::fs::remove_file(&pinned_path);
            return Err("concretize_cex: concrete model uses Sort::Array but no word-level engine was supplied".into());
        };
        eng.check(&req, &RunContext::new(timeout))
    } else {
        let bmc = informal_bmc::Bmc {
            max_depth: Some(depth),
            step: 1,
        };
        bmc.check(&req, &RunContext::new(timeout))
    };
    let _ = std::fs::remove_file(&pinned_path);

    let res = res.map_err(|e| format!("concretize_cex (bmc): {e:#}"))?;
    match res.verdict {
        Verdict::Unsafe { depth: Some(d) } => {
            if has_arrays {
                let cert = res.certificate.unwrap_or(informal_engine::Certificate::Trace {
                    init: String::new(),
                    inputs: Vec::new(),
                });
                return Ok(CexConcretization::Genuine {
                    depth: d as usize,
                    certificate: cert,
                });
            }
            let conc_aig = informal_aig::btor::from_btor2(&conc_m)
                .map_err(|e| format!("concretize_cex (concrete aig): {e:#}"))?;
            let Some(informal_engine::Certificate::Trace { init, inputs }) = res.certificate else {
                return Err("concretize_cex: BMC returned unsafe without a trace certificate".into());
            };
            // Project trace back to original concrete latches & inputs and verify via `replay_unsafe`.
            let orig_latches = conc_aig.latches.len();
            let orig_inputs = conc_aig.inputs.len();
            let proj_init: Vec<bool> = init
                .bytes()
                .take(orig_latches)
                .map(|b| b == b'1')
                .collect();
            let proj_inputs: Vec<Vec<bool>> = inputs
                .iter()
                .map(|row| row.bytes().take(orig_inputs).map(|b| b == b'1').collect())
                .collect();
            let tr = informal_bmc::certify::Trace {
                init: proj_init.clone(),
                inputs: proj_inputs.clone(),
            };
            informal_bmc::certify::replay_unsafe(&conc_aig, d as usize, &tr)
                .map_err(|e| format!("concretize_cex (concrete replay failed): {e}"))?;
            let conc_cert = informal_engine::Certificate::Trace {
                init: informal_engine::certificate::bits(proj_init),
                inputs: proj_inputs
                    .into_iter()
                    .map(informal_engine::certificate::bits)
                    .collect(),
            };
            Ok(CexConcretization::Genuine {
                depth: d as usize,
                certificate: conc_cert,
            })
        }
        Verdict::Safe => Ok(CexConcretization::Spurious {
            reason: format!(
                "concrete model proved safe under abstract primary-input sequence (depth {depth})"
            ),
        }),
        Verdict::Unknown { reason } if reason.starts_with("bound") || reason.contains("depth") => {
            Ok(CexConcretization::Spurious {
                reason: format!(
                    "concrete model cannot violate property within {depth} steps under abstract primary-input sequence"
                ),
            })
        }
        other => Err(format!(
            "concretize_cex: inconclusive BMC verdict on concrete model: {other:?}"
        )),
    }
}
