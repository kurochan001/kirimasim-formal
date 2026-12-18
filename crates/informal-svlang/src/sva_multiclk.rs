//! Sound lowering of IEEE 1800-2023 §16.13 multi-clock SVA sequences and properties
//! onto `svlang`'s multi-clock `Netlist` / Btor2 timebase.
//!
//! Supported forms:
//! - Multi-clock overlapped implication:    `@(c1) s1 |-> @(c2) p2`
//! - Multi-clock non-overlapped implication: `@(c1) s1 |=> @(c2) p2`
//! - Multi-clock sequence concatenation:    `@(c1) s1 ##1 @(c2) s2` (and `##N` / `##[1:N]`)
//! - Multi-clock antecedents and consequents with bounded delays (`##N`, `##[M:N]`),
//!   fusion (`##0`), disjunction (`or`), consecutive repetition (`[*M:N]`), boolean
//!   negation/conjunction, `disable iff`, procedural enables, `skip_cycles` / `clock_skips`,
//!   and `precondition` / `witness` covers across `assert`, `assume`, `restrict`, and `cover`.
//!
//! Cross-clock handoff uses a 3-state (`{0, 1, 2}` in 2 bits) `(src_seen, dst_ack)` protocol:
//! - `src_seen` is clocked on `src_clk`, `dst_ack` is clocked on `dst_clk`, both init `0`
//!   with `async_reset` driven by `disable iff` when present.
//! - `pending = (src_seen != dst_ack)`.
//! - On `dst_clk`: `dst_ack <= src_seen`.
//! - On `src_clk`: when triggered, `src_seen <= pick_other(src_seen, dst_ack)` where
//!   `pick_other(s, d)` chooses an element of `{0, 1, 2}` distinct from BOTH `s` and `d`.
//!
//! This guarantees exact strict-next-tick (`t2 > t1`) delivery for arbitrary clock ratios,
//! phases, bursty back-to-back source triggers, and simultaneous edges without pulse loss.
//! For overlapped `|->`, exact wave coincidence (`simul_on_src`, `simul_on_dst`) routes
//! coinciding ticks directly to tick 0 on `dst_clk` and non-coinciding ticks through the
//! 3-state handoff, yielding a single check on `dst_clk`.

use svlang::netlist::{
    AsyncReset, Check, CheckKind, ClockSpec, Edge, NetOp, Netlist, PropertyOptions,
    PropertyOutcome, State, StateId, ValueId, ValueKind, ValueNode,
};
use svlang::{
    BoundProperty, CVal, CycleBound, ExprId, Loc, PropExpr, PropKind, RepeatKind, SeqExpr,
    SvaClock, SvaEdge,
};

const MAX_BOUNDED_DELAY: u32 = 64;

/// Compiles any RTL properties in `nl` that `nl.compile_properties` left unsupported
/// because they contain inner multi-clock `SeqExpr::Clocked` or `PropExpr::Clocked` nodes.
pub(crate) fn compile_multiclock_properties(
    nl: &mut Netlist,
    clocks: &[(String, u32, u32)],
    opts: &PropertyOptions,
    outcomes: &mut [PropertyOutcome],
) {
    let mut mutated = false;
    let count = nl.properties.len().min(outcomes.len());
    for i in 0..count {
        let needs_mc = matches!(
            &outcomes[i],
            PropertyOutcome::Unsupported(why) if why.contains("its own clock")
        );
        if !needs_mc {
            continue;
        }
        let prop = nl.properties[i].clone();
        let name = nl
            .property_names
            .get(i)
            .cloned()
            .unwrap_or_else(|| format!("{}._mc_prop_{i}", nl.top));
        let proc_en = nl.property_enables.get(i).copied().flatten();
        let leaves = nl.prop_expr_values.clone();
        match compile_one(nl, &prop, &name, proc_en, &leaves, clocks, opts, i) {
            Ok(first_check) => {
                if nl.property_checks.len() < nl.properties.len() {
                    nl.property_checks.resize(nl.properties.len(), None);
                }
                nl.property_checks[i] = Some(first_check);
                outcomes[i] = PropertyOutcome::Compiled { check: first_check };
                mutated = true;
            }
            Err(_) => {
                // Keep original Unsupported outcome if this multi-clock shape is outside our subset.
            }
        }
    }
    if mutated {
        nl.toposort();
    }
}

/// Compiles a single external (command-added) multi-clock property into `nl`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_external_multiclock(
    nl: &mut Netlist,
    prop: &BoundProperty,
    name: &str,
    leaves: &[Option<ValueId>],
    clocks: &[(String, u32, u32)],
    opts: &PropertyOptions,
    uid: usize,
) -> Result<usize, String> {
    let first_check = compile_one(nl, prop, name, None, leaves, clocks, opts, uid)?;
    nl.toposort();
    Ok(first_check)
}

#[allow(clippy::too_many_arguments)]
fn compile_one(
    nl: &mut Netlist,
    prop: &BoundProperty,
    name: &str,
    proc_en: Option<ValueId>,
    leaves: &[Option<ValueId>],
    clocks: &[(String, u32, u32)],
    opts: &PropertyOptions,
    uid: usize,
) -> Result<usize, String> {
    let prefix = format!("{}._sva_mc_{uid}", nl.top);
    let mut b = McBuilder {
        nl,
        leaves,
        clocks,
        opts,
        loc: prop.loc,
        prefix,
        seq_id: 0,
    };

    let disable_iff = match prop.disable_iff {
        Some(eid) => Some(b.leaf_bool(eid)?),
        None => None,
    };

    let mut cur_clk = match &prop.clock {
        Some(c) => Some(b.resolve_clock(c)?),
        None => None,
    };

    // Unwrap leading PropExpr::Clocked and top-level unbounded `always`.
    let mut expr = &prop.expr;
    loop {
        match expr {
            PropExpr::Clocked { clock, prop: inner } => {
                cur_clk = Some(b.resolve_clock(clock)?);
                expr = inner;
            }
            PropExpr::Always {
                range, prop: inner, ..
            } if range.min == 0 && range.max == CycleBound::Unbounded => {
                expr = inner;
            }
            _ => break,
        }
    }

    // If still unclocked and it is a Seq wrapping SeqExpr::Clocked, lift its leading clock.
    let leading_seq_clk = match expr {
        PropExpr::Seq(s) | PropExpr::Weak(s) | PropExpr::Strong(s) => leading_clock_of_seq(s),
        PropExpr::OverlappedImplication { lhs, .. }
        | PropExpr::NonOverlappedImplication { lhs, .. } => leading_clock_of_seq(lhs),
        _ => None,
    };
    if cur_clk.is_none() {
        if let Some(c) = leading_seq_clk {
            cur_clk = Some(b.resolve_clock(c)?);
        }
    }
    let top_clk = cur_clk.ok_or_else(|| "multi-clock property has no leading clock".to_string())?;

    let kind = match prop.kind {
        PropKind::Assert => CheckKind::Assert,
        PropKind::Assume | PropKind::Restrict => CheckKind::Assume,
        PropKind::Cover => CheckKind::Cover,
    };

    let skip_ok = b.skip_gate(top_clk);
    let mut init_en = skip_ok;
    if let Some(pe) = proc_en {
        let pe1 = b.as_bool(pe);
        init_en = b.and1(init_en, pe1);
    }
    if let Some(rst) = disable_iff {
        let nrst = b.not1(rst);
        init_en = b.and1(init_en, nrst);
    }

    match expr {
        PropExpr::OverlappedImplication { lhs, rhs } => {
            b.compile_implication(kind, name, top_clk, init_en, disable_iff, lhs, rhs, true)
        }
        PropExpr::NonOverlappedImplication { lhs, rhs } => {
            b.compile_implication(kind, name, top_clk, init_en, disable_iff, lhs, rhs, false)
        }
        PropExpr::Seq(s) | PropExpr::Weak(s) | PropExpr::Strong(s) => {
            b.compile_bare_seq(kind, name, top_clk, init_en, disable_iff, s)
        }
        _ => Err("unsupported multi-clock property operator".into()),
    }
}

fn leading_clock_of_seq(seq: &SeqExpr) -> Option<&SvaClock> {
    match seq {
        SeqExpr::Clocked { clock, .. } => Some(clock),
        SeqExpr::Delay { lhs: Some(l), .. } | SeqExpr::Fusion(l, _) => leading_clock_of_seq(l),
        _ => None,
    }
}

struct McBuilder<'a> {
    nl: &'a mut Netlist,
    leaves: &'a [Option<ValueId>],
    clocks: &'a [(String, u32, u32)],
    opts: &'a PropertyOptions,
    loc: Loc,
    prefix: String,
    seq_id: usize,
}

impl<'a> McBuilder<'a> {
    fn next_name(&mut self, tag: &str) -> String {
        let n = self.seq_id;
        self.seq_id += 1;
        format!("{}_{tag}_{n}", self.prefix)
    }

    fn resolve_clock(&self, c: &SvaClock) -> Result<ClockSpec, String> {
        let sig = self
            .leaves
            .get(c.signal.0 as usize)
            .copied()
            .flatten()
            .ok_or_else(|| "multi-clock signal expression was not lowered".to_string())?;
        let edge = match c.edge {
            SvaEdge::Negedge => Edge::Negedge,
            _ => Edge::Posedge,
        };
        Ok(ClockSpec { signal: sig, edge })
    }

    fn leaf_bool(&mut self, eid: ExprId) -> Result<ValueId, String> {
        let v = self
            .leaves
            .get(eid.0 as usize)
            .copied()
            .flatten()
            .ok_or_else(|| "expression in multi-clock property was not lowered".to_string())?;
        Ok(self.as_bool(v))
    }

    fn push_val(&mut self, kind: ValueKind, width: u32, name: Option<String>) -> ValueId {
        let id = ValueId(self.nl.values.len() as u32);
        self.nl.values.push(ValueNode {
            id,
            kind,
            width,
            signed: false,
            four_state: false,
            name,
            loc: self.loc,
        });
        id
    }

    fn konst(&mut self, width: u32, val: u64) -> ValueId {
        self.push_val(
            ValueKind::Const(CVal::new(width, false, val as i128)),
            width,
            None,
        )
    }

    fn as_bool(&mut self, v: ValueId) -> ValueId {
        if self.nl.value(v).width == 1 {
            v
        } else {
            self.push_val(
                ValueKind::Op {
                    op: NetOp::RedOr,
                    args: vec![v],
                },
                1,
                None,
            )
        }
    }

    fn not1(&mut self, a: ValueId) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::LogNot,
                args: vec![a],
            },
            1,
            None,
        )
    }

    fn and1(&mut self, a: ValueId, b: ValueId) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::LogAnd,
                args: vec![a, b],
            },
            1,
            None,
        )
    }

    fn or1(&mut self, a: ValueId, b: ValueId) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::LogOr,
                args: vec![a, b],
            },
            1,
            None,
        )
    }

    fn eq(&mut self, a: ValueId, b: ValueId) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::Eq,
                args: vec![a, b],
            },
            1,
            None,
        )
    }

    fn neq(&mut self, a: ValueId, b: ValueId) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::Neq,
                args: vec![a, b],
            },
            1,
            None,
        )
    }

    fn ult(&mut self, a: ValueId, b: ValueId) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::ULt,
                args: vec![a, b],
            },
            1,
            None,
        )
    }

    fn add(&mut self, a: ValueId, b: ValueId, w: u32) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::Add,
                args: vec![a, b],
            },
            w,
            None,
        )
    }

    fn sub(&mut self, a: ValueId, b: ValueId, w: u32) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::Sub,
                args: vec![a, b],
            },
            w,
            None,
        )
    }

    fn mux(&mut self, c: ValueId, t: ValueId, e: ValueId, w: u32) -> ValueId {
        self.push_val(
            ValueKind::Op {
                op: NetOp::Mux,
                args: vec![c, t, e],
            },
            w,
            None,
        )
    }

    fn alloc_state(
        &mut self,
        tag: &str,
        width: u32,
        clock: ClockSpec,
        init: u64,
        async_reset: Option<AsyncReset>,
    ) -> (StateId, ValueId) {
        let sid = StateId(self.nl.states.len() as u32);
        let name = self.next_name(tag);
        let out = self.push_val(ValueKind::StateOut(sid), width, Some(name.clone()));
        self.nl.states.push(State {
            id: sid,
            name,
            width,
            signed: false,
            four_state: false,
            clock: Some(clock),
            async_reset,
            latch_enable: None,
            init: Some(CVal::new(width, false, init as i128)),
            next: out,
            out,
            loc: self.loc,
        });
        (sid, out)
    }

    fn set_next(&mut self, sid: StateId, next: ValueId) {
        self.nl.states[sid.0 as usize].next = next;
    }

    fn async_rst_zero(&mut self, disable_iff: Option<ValueId>, width: u32) -> Option<AsyncReset> {
        let sig = disable_iff?;
        let z = self.konst(width, 0);
        Some(AsyncReset {
            signal: sig,
            active_high: true,
            value: z,
        })
    }

    fn reg1(
        &mut self,
        tag: &str,
        clock: ClockSpec,
        next: ValueId,
        disable_iff: Option<ValueId>,
    ) -> ValueId {
        let arst = self.async_rst_zero(disable_iff, 1);
        let (sid, out) = self.alloc_state(tag, 1, clock, 0, arst);
        self.set_next(sid, next);
        out
    }

    fn skip_ticks_for(&self, clock: ClockSpec) -> u32 {
        if let ValueKind::Input(idx) = self.nl.value(clock.signal).kind {
            if let Some(inp) = self.nl.inputs.get(idx) {
                let posedge = clock.edge == Edge::Posedge;
                if let Some(entry) = self
                    .opts
                    .skip_by_clock
                    .iter()
                    .find(|s| s.input == inp.name && s.posedge == posedge)
                {
                    return entry.ticks;
                }
            }
        }
        self.opts.skip_cycles
    }

    fn skip_gate(&mut self, clock: ClockSpec) -> ValueId {
        let ticks = self.skip_ticks_for(clock);
        if ticks == 0 {
            return self.konst(1, 1);
        }
        let width = (32 - ticks.leading_zeros()).max(1);
        let (sid, cur) = self.alloc_state("skip", width, clock, 0, None);
        let limit = self.konst(width, u64::from(ticks));
        let early = self.ult(cur, limit);
        let one = self.konst(width, 1);
        let inc = self.add(cur, one, width);
        let next = self.mux(early, inc, cur, width);
        self.set_next(sid, next);
        self.not1(early)
    }

    /// Returns `(half_period, phase)` of `clock` matching `sv-btor2` wave semantics.
    fn clock_wave(&self, clock: ClockSpec) -> Option<(u32, u32)> {
        let ValueKind::Input(idx) = self.nl.value(clock.signal).kind else {
            return None;
        };
        let inp = self.nl.inputs.get(idx)?;
        if let Some((_, hp, ph)) = self.clocks.iter().find(|(n, _, _)| n == &inp.name) {
            if *hp > 0 {
                return Some((*hp, *ph));
            }
        }
        // Single-clock both-edges mode (`options.both_edges = true`): default wave is (1, 0).
        if self.clocks.is_empty() {
            return Some((1, 0));
        }
        None
    }

    /// Computes exact `(simul_on_c1, simul_on_c2)` periodicity tables over one LCM cycle.
    fn coincidence_tables(
        &self,
        c1: ClockSpec,
        c2: ClockSpec,
    ) -> Result<(Vec<bool>, Vec<bool>), String> {
        let Some((h1, ph1)) = self.clock_wave(c1) else {
            return Err("overlapped multi-clock `|->` requires declared clock waves".into());
        };
        let Some((h2, ph2)) = self.clock_wave(c2) else {
            return Err("overlapped multi-clock `|->` requires declared clock waves".into());
        };
        let p1 = 2 * u64::from(h1);
        let p2 = 2 * u64::from(h2);
        let g = gcd(p1, p2);
        let cycle = p1 / g * p2;
        if cycle > 4096 {
            return Err("multi-clock LCM cycle exceeds 4096 steps".into());
        }
        let fires = |t: u64, h: u32, ph: u32, edge: Edge| -> bool {
            let half = u64::from(h);
            let period = 2 * half;
            let shift = (period - (u64::from(ph) % period)) % period;
            let at = (t + shift) % period;
            match edge {
                Edge::Posedge => at == half - 1,
                Edge::Negedge => at == period - 1,
            }
        };
        let mut s1 = Vec::new();
        let mut s2 = Vec::new();
        for t in 0..cycle {
            let f1 = fires(t, h1, ph1, c1.edge);
            let f2 = fires(t, h2, ph2, c2.edge);
            if f1 {
                s1.push(f2);
            }
            if f2 {
                s2.push(f1);
            }
        }
        Ok((s1, s2))
    }

    fn build_periodic_bool(&mut self, clock: ClockSpec, pat: &[bool], tag: &str) -> ValueId {
        if pat.iter().all(|&b| !b) {
            return self.konst(1, 0);
        }
        if pat.iter().all(|&b| b) {
            return self.konst(1, 1);
        }
        let n = pat.len() as u64;
        let width = (64 - (n - 1).leading_zeros()).max(1);
        let (sid, cnt) = self.alloc_state(tag, width, clock, 0, None);
        let last = self.konst(width, n - 1);
        let at_last = self.eq(cnt, last);
        let zero = self.konst(width, 0);
        let one = self.konst(width, 1);
        let inc = self.add(cnt, one, width);
        let next = self.mux(at_last, zero, inc, width);
        self.set_next(sid, next);

        let mut acc: Option<ValueId> = None;
        for (idx, &hit) in pat.iter().enumerate() {
            if !hit {
                continue;
            }
            let k = self.konst(width, idx as u64);
            let eq = self.eq(cnt, k);
            acc = Some(match acc {
                None => eq,
                Some(prev) => self.or1(prev, eq),
            });
        }
        acc.unwrap_or_else(|| self.konst(1, 0))
    }

    /// Exact 3-state (`{0, 1, 2}`) cross-clock handoff delivering `trig_src` on `src_clk`
    /// to the strictly next tick (`t2 > t1`) of `dst_clk`, even under simultaneous edges or
    /// multiple consecutive source triggers between destination ticks.
    fn handoff_strict(
        &mut self,
        src_clk: ClockSpec,
        dst_clk: ClockSpec,
        trig_src: ValueId,
        disable_iff: Option<ValueId>,
    ) -> ValueId {
        if src_clk == dst_clk {
            let eff = match disable_iff {
                Some(rst) => {
                    let nr = self.not1(rst);
                    self.and1(trig_src, nr)
                }
                None => trig_src,
            };
            return self.reg1("same_d1", dst_clk, eff, disable_iff);
        }
        let arst_src = self.async_rst_zero(disable_iff, 2);
        let arst_dst = self.async_rst_zero(disable_iff, 2);
        let (src_sid, src_seen) = self.alloc_state("src", 2, src_clk, 0, arst_src);
        let (dst_sid, dst_ack) = self.alloc_state("dst", 2, dst_clk, 0, arst_dst);

        let pending = self.neq(src_seen, dst_ack);
        self.set_next(dst_sid, src_seen);

        // pick_other(s, d) in {0, 1, 2}: distinct from both s and d.
        let c0 = self.konst(2, 0);
        let c1 = self.konst(2, 1);
        let c2 = self.konst(2, 2);
        let c3 = self.konst(2, 3);
        let d_is_0 = self.eq(dst_ack, c0);
        let d_is_1 = self.eq(dst_ack, c1);
        let inc_d_12 = self.mux(d_is_1, c2, c0, 2);
        let inc_d = self.mux(d_is_0, c1, inc_d_12, 2);
        let sum_sd = self.add(src_seen, dst_ack, 2);
        let third = self.sub(c3, sum_sd, 2);
        let s_eq_d = self.eq(src_seen, dst_ack);
        let other = self.mux(s_eq_d, inc_d, third, 2);

        let eff_trig = match disable_iff {
            Some(rst) => {
                let nr = self.not1(rst);
                self.and1(trig_src, nr)
            }
            None => trig_src,
        };
        let src_next = self.mux(eff_trig, other, src_seen, 2);
        self.set_next(src_sid, src_next);

        pending
    }

    /// Exact overlapped (`|->`) cross-clock handoff delivering `trig_src` on `src_clk`
    /// to the nearest tick `t2 >= t1` of `dst_clk` (at `t1` itself when edges coincide,
    /// otherwise at the strictly next `dst_clk` tick).
    fn handoff_aligned(
        &mut self,
        src_clk: ClockSpec,
        dst_clk: ClockSpec,
        trig_src: ValueId,
        disable_iff: Option<ValueId>,
    ) -> Result<ValueId, String> {
        let eff_trig = match disable_iff {
            Some(rst) => {
                let nr = self.not1(rst);
                self.and1(trig_src, nr)
            }
            None => trig_src,
        };
        if src_clk == dst_clk {
            return Ok(eff_trig);
        }
        let (s1, s2) = self.coincidence_tables(src_clk, dst_clk)?;
        let simul_src = self.build_periodic_bool(src_clk, &s1, "sim_src");
        let simul_dst = self.build_periodic_bool(dst_clk, &s2, "sim_dst");
        let not_sim_src = self.not1(simul_src);
        let non_sim_trig = self.and1(eff_trig, not_sim_src);
        let pending = self.handoff_strict(src_clk, dst_clk, non_sim_trig, disable_iff);
        let sim_now = self.and1(eff_trig, simul_dst);
        Ok(self.or1(pending, sim_now))
    }

    /// Delays a 1-bit pulse on `clock` by `min..=max` ticks (same clock domain).
    fn delay_same_clock(
        &mut self,
        clock: ClockSpec,
        pulse: ValueId,
        min: u32,
        max: u32,
        disable_iff: Option<ValueId>,
    ) -> Result<ValueId, String> {
        if max < min || max > MAX_BOUNDED_DELAY {
            return Err("bounded delay out of range in multi-clock sequence".into());
        }
        let mut cur = pulse;
        let mut acc: Option<ValueId> = None;
        for step in 0..=max {
            if step > 0 {
                cur = self.reg1("dly", clock, cur, disable_iff);
            }
            if step >= min {
                acc = Some(match acc {
                    None => cur,
                    Some(prev) => self.or1(prev, cur),
                });
            }
        }
        Ok(acc.unwrap_or_else(|| self.konst(1, 0)))
    }

    /// Lowers a bounded (single- or multi-clock) sequence in forward direction, returning
    /// `(end_clock, match_signal)` where `match_signal` is 1 on `end_clock` whenever a
    /// match ends on that tick.
    fn lower_seq_forward(
        &mut self,
        seq: &SeqExpr,
        cur_clk: ClockSpec,
        en_in: ValueId,
        disable_iff: Option<ValueId>,
        is_start: bool,
    ) -> Result<(ClockSpec, ValueId), String> {
        match seq {
            SeqExpr::Bool(eid) => {
                let b = self.leaf_bool(*eid)?;
                let mut m = self.and1(en_in, b);
                if let Some(rst) = disable_iff {
                    let nr = self.not1(rst);
                    m = self.and1(m, nr);
                }
                Ok((cur_clk, m))
            }
            SeqExpr::Clocked { clock, seq: inner } => {
                let new_clk = self.resolve_clock(clock)?;
                if new_clk == cur_clk {
                    self.lower_seq_forward(inner, cur_clk, en_in, disable_iff, is_start)
                } else if is_start {
                    let sk = self.skip_gate(new_clk);
                    let next_en = match disable_iff {
                        Some(rst) => {
                            let nr = self.not1(rst);
                            self.and1(sk, nr)
                        }
                        None => sk,
                    };
                    self.lower_seq_forward(inner, new_clk, next_en, disable_iff, true)
                } else {
                    let aligned = self.handoff_aligned(cur_clk, new_clk, en_in, disable_iff)?;
                    self.lower_seq_forward(inner, new_clk, aligned, disable_iff, false)
                }
            }
            SeqExpr::Fusion(a, b) => {
                let (ca, ma) = self.lower_seq_forward(a, cur_clk, en_in, disable_iff, is_start)?;
                self.lower_seq_forward(b, ca, ma, disable_iff, false)
            }
            SeqExpr::Delay { range, lhs, rhs } => {
                let CycleBound::Const(max_d) = range.max else {
                    return Err("unbounded delay inside multi-clock sequence".into());
                };
                if max_d < range.min || max_d > MAX_BOUNDED_DELAY {
                    return Err("delay out of bounds in multi-clock sequence".into());
                }
                let (c1, m1) = match lhs {
                    Some(l) => self.lower_seq_forward(l, cur_clk, en_in, disable_iff, is_start)?,
                    None => (cur_clk, en_in),
                };
                if let SeqExpr::Clocked {
                    clock,
                    seq: inner_rhs,
                } = rhs.as_ref()
                {
                    let c2 = self.resolve_clock(clock)?;
                    if c2 != c1 {
                        if range.min == 0 {
                            return Err(
                                "multi-clock concatenation requires delay >= 1 (IEEE 1800-2023 §16.13.1)"
                                    .into(),
                            );
                        }
                        let crossed = self.handoff_strict(c1, c2, m1, disable_iff);
                        let delayed = self.delay_same_clock(
                            c2,
                            crossed,
                            range.min - 1,
                            max_d - 1,
                            disable_iff,
                        )?;
                        return self.lower_seq_forward(inner_rhs, c2, delayed, disable_iff, false);
                    }
                    let delayed = self.delay_same_clock(c1, m1, range.min, max_d, disable_iff)?;
                    return self.lower_seq_forward(inner_rhs, c1, delayed, disable_iff, false);
                }
                let delayed = self.delay_same_clock(c1, m1, range.min, max_d, disable_iff)?;
                self.lower_seq_forward(rhs, c1, delayed, disable_iff, false)
            }
            SeqExpr::Or(a, b) => {
                let (ca, ma) = self.lower_seq_forward(a, cur_clk, en_in, disable_iff, is_start)?;
                let (cb, mb) = self.lower_seq_forward(b, cur_clk, en_in, disable_iff, is_start)?;
                if ca != cb {
                    return Err("multi-clock `or` branches ending on different clocks".into());
                }
                let both = self.or1(ma, mb);
                Ok((ca, both))
            }
            SeqExpr::Repeat {
                kind: RepeatKind::Consecutive,
                range,
                seq: inner,
            } => {
                let CycleBound::Const(max_r) = range.max else {
                    return Err("unbounded repetition inside multi-clock sequence".into());
                };
                if range.min == 0 || max_r < range.min || max_r > 16 {
                    return Err("repetition range unsupported in multi-clock sequence".into());
                }
                let mut cur_c = cur_clk;
                let mut cur_m = en_in;
                let mut out_c: Option<ClockSpec> = None;
                let mut acc: Option<ValueId> = None;
                for rep in 1..=max_r {
                    let step_in = if rep == 1 {
                        cur_m
                    } else {
                        self.reg1("rep_d1", cur_c, cur_m, disable_iff)
                    };
                    let (nc, nm) = self.lower_seq_forward(
                        inner,
                        cur_c,
                        step_in,
                        disable_iff,
                        rep == 1 && is_start,
                    )?;
                    cur_c = nc;
                    cur_m = nm;
                    if rep >= range.min {
                        if let Some(prev_c) = out_c {
                            if prev_c != cur_c {
                                return Err("repetition branches end on different clocks".into());
                            }
                        }
                        out_c = Some(cur_c);
                        acc = Some(match acc {
                            None => cur_m,
                            Some(prev) => self.or1(prev, cur_m),
                        });
                    }
                }
                Ok((
                    out_c.unwrap_or(cur_clk),
                    acc.unwrap_or_else(|| self.konst(1, 0)),
                ))
            }
            SeqExpr::FirstMatch(inner) => {
                self.lower_seq_forward(inner, cur_clk, en_in, disable_iff, is_start)
            }
            _ => Err("unsupported sequence operator inside multi-clock property".into()),
        }
    }

    fn emit_check(
        &mut self,
        kind: CheckKind,
        label: String,
        clock: ClockSpec,
        enable: ValueId,
        expr: ValueId,
    ) -> usize {
        let idx = self.nl.checks.len();
        self.nl.checks.push(Check {
            kind,
            label: Some(label),
            immediate: false,
            enable,
            expr,
            clock: Some(clock),
            loc: self.loc,
        });
        idx
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_implication(
        &mut self,
        kind: CheckKind,
        name: &str,
        top_clk: ClockSpec,
        init_en: ValueId,
        disable_iff: Option<ValueId>,
        lhs: &SeqExpr,
        rhs: &PropExpr,
        overlapped: bool,
    ) -> Result<usize, String> {
        let (ant_clk, ant_match) =
            self.lower_seq_forward(lhs, top_clk, init_en, disable_iff, true)?;

        // Unwrap target clock on consequent.
        let (cons_clk, inner_rhs) = match rhs {
            PropExpr::Clocked { clock, prop } => (self.resolve_clock(clock)?, prop.as_ref()),
            PropExpr::Seq(SeqExpr::Clocked { clock, .. })
            | PropExpr::Weak(SeqExpr::Clocked { clock, .. })
            | PropExpr::Strong(SeqExpr::Clocked { clock, .. }) => (self.resolve_clock(clock)?, rhs),
            _ => (ant_clk, rhs),
        };
        let unwrapped_seq_rhs: Option<&SeqExpr> = match inner_rhs {
            PropExpr::Seq(SeqExpr::Clocked { seq, .. })
            | PropExpr::Weak(SeqExpr::Clocked { seq, .. })
            | PropExpr::Strong(SeqExpr::Clocked { seq, .. }) => Some(seq.as_ref()),
            _ => None,
        };

        let cons_en = if overlapped {
            self.handoff_aligned(ant_clk, cons_clk, ant_match, disable_iff)?
        } else {
            self.handoff_strict(ant_clk, cons_clk, ant_match, disable_iff)
        };

        let not_rst = match disable_iff {
            Some(rst) => self.not1(rst),
            None => self.konst(1, 1),
        };

        if kind == CheckKind::Cover {
            let (end_clk, hit) = if let Some(s) = unwrapped_seq_rhs {
                self.lower_seq_forward(s, cons_clk, cons_en, disable_iff, false)?
            } else {
                match inner_rhs {
                    PropExpr::Seq(s) | PropExpr::Weak(s) | PropExpr::Strong(s) => {
                        self.lower_seq_forward(s, cons_clk, cons_en, disable_iff, false)?
                    }
                    _ => return Err("unsupported consequent in multi-clock cover".into()),
                }
            };
            return Ok(self.emit_check(CheckKind::Cover, name.to_string(), end_clk, not_rst, hit));
        }

        // Assert / Assume: build violation condition on `cons_clk` (or nested clocks).
        let fail = if let Some(s) = unwrapped_seq_rhs {
            self.lower_consequent_seq_fail(s, cons_clk, cons_en, disable_iff)?
        } else {
            self.lower_consequent_prop_fail(inner_rhs, cons_clk, cons_en, disable_iff)?
        };
        let ok = self.not1(fail);
        let check_idx = self.emit_check(kind, name.to_string(), cons_clk, not_rst, ok);

        if kind == CheckKind::Assert && self.opts.precondition_covers {
            self.emit_check(
                CheckKind::Cover,
                format!("{name}:precondition"),
                ant_clk,
                not_rst,
                ant_match,
            );
        }
        if kind == CheckKind::Assert && self.opts.witness_covers {
            let wit_seq = unwrapped_seq_rhs.or(match inner_rhs {
                PropExpr::Seq(s) | PropExpr::Weak(s) | PropExpr::Strong(s) => Some(s),
                _ => None,
            });
            if let Some(ws) = wit_seq {
                if let Ok((wclk, whit)) =
                    self.lower_seq_forward(ws, cons_clk, cons_en, disable_iff, false)
                {
                    self.emit_check(
                        CheckKind::Cover,
                        format!("{name}:witness"),
                        wclk,
                        not_rst,
                        whit,
                    );
                }
            }
        }
        Ok(check_idx)
    }

    /// Returns a 1-bit violation signal on `clk` (true iff an active attempt fails).
    fn lower_consequent_prop_fail(
        &mut self,
        prop: &PropExpr,
        clk: ClockSpec,
        en: ValueId,
        disable_iff: Option<ValueId>,
    ) -> Result<ValueId, String> {
        match prop {
            PropExpr::Seq(s) | PropExpr::Weak(s) | PropExpr::Strong(s) => {
                self.lower_consequent_seq_fail(s, clk, en, disable_iff)
            }
            PropExpr::Not(inner) => match inner.as_ref() {
                PropExpr::Seq(SeqExpr::Bool(eid))
                | PropExpr::Weak(SeqExpr::Bool(eid))
                | PropExpr::Strong(SeqExpr::Bool(eid)) => {
                    let b = self.leaf_bool(*eid)?;
                    Ok(self.and1(en, b))
                }
                _ => Err("complex `not` consequent inside multi-clock property".into()),
            },
            PropExpr::And(a, b) => {
                let fa = self.lower_consequent_prop_fail(a, clk, en, disable_iff)?;
                let fb = self.lower_consequent_prop_fail(b, clk, en, disable_iff)?;
                Ok(self.or1(fa, fb))
            }
            PropExpr::Or(a, b) => {
                let fa = self.lower_consequent_prop_fail(a, clk, en, disable_iff)?;
                let fb = self.lower_consequent_prop_fail(b, clk, en, disable_iff)?;
                Ok(self.and1(fa, fb))
            }
            PropExpr::Nexttime {
                cycles,
                prop: inner,
                ..
            } => {
                let d = self.delay_same_clock(clk, en, *cycles, *cycles, disable_iff)?;
                self.lower_consequent_prop_fail(inner, clk, d, disable_iff)
            }
            PropExpr::Clocked { clock, prop: inner } => {
                let nc = self.resolve_clock(clock)?;
                if nc != clk {
                    return Err("nested clock switch inside multi-clock consequent".into());
                }
                self.lower_consequent_prop_fail(inner, clk, en, disable_iff)
            }
            _ => Err("unsupported consequent operator in multi-clock property".into()),
        }
    }

    /// Returns a 1-bit violation signal on `clk` for a bounded consequent sequence.
    fn lower_consequent_seq_fail(
        &mut self,
        seq: &SeqExpr,
        clk: ClockSpec,
        en: ValueId,
        disable_iff: Option<ValueId>,
    ) -> Result<ValueId, String> {
        match seq {
            SeqExpr::Bool(eid) => {
                let b = self.leaf_bool(*eid)?;
                let nb = self.not1(b);
                Ok(self.and1(en, nb))
            }
            SeqExpr::Clocked { clock, seq: inner } => {
                let nc = self.resolve_clock(clock)?;
                if nc != clk {
                    return Err("nested clock switch inside multi-clock consequent sequence".into());
                }
                self.lower_consequent_seq_fail(inner, clk, en, disable_iff)
            }
            SeqExpr::Fusion(a, b) => {
                let fa = self.lower_consequent_seq_fail(a, clk, en, disable_iff)?;
                let fb = self.lower_consequent_seq_fail(b, clk, en, disable_iff)?;
                Ok(self.or1(fa, fb))
            }
            SeqExpr::Delay { range, lhs, rhs } => {
                let CycleBound::Const(max_d) = range.max else {
                    return Err("unbounded delay in multi-clock consequent".into());
                };
                if max_d < range.min || max_d > MAX_BOUNDED_DELAY {
                    return Err("delay out of range in multi-clock consequent".into());
                }
                let lhs_fail = match lhs {
                    Some(l) => Some(self.lower_consequent_seq_fail(l, clk, en, disable_iff)?),
                    None => None,
                };
                let rhs_fail = if range.min == max_d {
                    let d = self.delay_same_clock(clk, en, range.min, range.min, disable_iff)?;
                    self.lower_consequent_seq_fail(rhs, clk, d, disable_iff)?
                } else if let SeqExpr::Bool(eid) = rhs.as_ref() {
                    // Exact overlapping-attempt bounded window `##[min:max] b`:
                    let b = self.leaf_bool(*eid)?;
                    let nb = self.not1(b);
                    let mut cur = en;
                    for step in 0..max_d {
                        let still = if step >= range.min {
                            self.and1(cur, nb)
                        } else {
                            cur
                        };
                        cur = self.reg1("win", clk, still, disable_iff);
                    }
                    self.and1(cur, nb)
                } else {
                    return Err("range delay over compound consequent sequence".into());
                };
                Ok(match lhs_fail {
                    Some(lf) => self.or1(lf, rhs_fail),
                    None => rhs_fail,
                })
            }
            _ => Err("unsupported consequent sequence operator in multi-clock property".into()),
        }
    }

    fn compile_bare_seq(
        &mut self,
        kind: CheckKind,
        name: &str,
        top_clk: ClockSpec,
        init_en: ValueId,
        disable_iff: Option<ValueId>,
        seq: &SeqExpr,
    ) -> Result<usize, String> {
        let not_rst = match disable_iff {
            Some(rst) => self.not1(rst),
            None => self.konst(1, 1),
        };
        if kind == CheckKind::Cover {
            let (end_clk, hit) =
                self.lower_seq_forward(seq, top_clk, init_en, disable_iff, true)?;
            return Ok(self.emit_check(CheckKind::Cover, name.to_string(), end_clk, not_rst, hit));
        }

        // Bare multi-clock sequence assertion/assumption: e.g. `@(clk_a) s1 ##1 @(clk_b) s2`.
        let inner = match seq {
            SeqExpr::Clocked { seq: s, .. } => s.as_ref(),
            other => other,
        };
        let SeqExpr::Delay {
            range,
            lhs: Some(lhs),
            rhs,
        } = inner
        else {
            return Err("unsupported bare multi-clock sequence assertion".into());
        };
        let CycleBound::Const(max_d) = range.max else {
            return Err("unbounded delay in bare multi-clock sequence assertion".into());
        };
        if range.min == 0 || max_d != range.min {
            return Err("bare multi-clock sequence assertion requires fixed delay >= 1".into());
        }
        let SeqExpr::Clocked {
            clock: rhs_clk_sva,
            seq: rhs_seq,
        } = rhs.as_ref()
        else {
            return Err("expected clocked RHS in bare multi-clock sequence assertion".into());
        };
        let rhs_clk = self.resolve_clock(rhs_clk_sva)?;

        // Check LHS on top_clk.
        let lhs_fail = self.lower_consequent_seq_fail(lhs, top_clk, init_en, disable_iff)?;
        let lhs_ok = self.not1(lhs_fail);
        let first_idx = self.emit_check(kind, name.to_string(), top_clk, not_rst, lhs_ok);

        // Cross to rhs_clk (`##1` handoff + any remaining fixed delay `range.min - 1`) and check RHS.
        let (lhs_clk, lhs_done) =
            self.lower_seq_forward(lhs, top_clk, init_en, disable_iff, true)?;
        let crossed = self.handoff_strict(lhs_clk, rhs_clk, lhs_done, disable_iff);
        let rhs_en =
            self.delay_same_clock(rhs_clk, crossed, range.min - 1, range.min - 1, disable_iff)?;
        let rhs_fail = self.lower_consequent_seq_fail(rhs_seq, rhs_clk, rhs_en, disable_iff)?;
        let rhs_ok = self.not1(rhs_fail);
        self.emit_check(kind, name.to_string(), rhs_clk, not_rst, rhs_ok);
        Ok(first_idx)
    }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}
