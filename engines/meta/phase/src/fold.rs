//! Generalized period-$p$ phase folding ($p \ge 2$) and unfolded $p$-step verification.

use informal_aig::{is_neg, neg, var, Aig, Lit, Node, FALSE, TRUE};
use informal_bmc::certify;
use informal_bmc::ic3::{Cube, Ic3};
use informal_bmc::unroll::Unroll;
use informal_engine::{RunContext, Verdict};
use informal_sat::{Answer, Sat};

/// Result of running period-$p$ folded IC3 + unfolded $p$-step verification.
#[derive(Debug, Clone)]
pub struct PeriodFoldOutcome {
    pub period: usize,
    pub verdict: Verdict,
    pub invariant_clauses: usize,
}

/// Compose `period` consecutive transition steps (`period >= 2`) of `g` into a single
/// macro-step [`Aig`] preserving exact latch numbering (`0..g.latches.len()`).
///
/// - Primary inputs are replicated `period` times (one copy per substep `0..period`).
/// - Macro `constraints` enforce all substep constraints `0..period`.
/// - Macro `bads` fires iff any substep `0..period` fires a `bad` while all preceding
///   substep constraints held.
pub fn fold_p_steps(g: &Aig, period: usize) -> Aig {
    assert!(period >= 2, "period must be >= 2");
    let mut out = Aig::new();

    // 1. Allocate latches in identical order/init to `g`.
    let mut cur_latches: Vec<Lit> = Vec::with_capacity(g.latches.len());
    for l in &g.latches {
        let nl = out.latch(l.init);
        if let Some(name) = g.names.get(&var(l.lit)) {
            out.names.insert(var(nl), name.clone());
        }
        cur_latches.push(nl);
    }
    let init_latches = cur_latches.clone();

    let mut macro_constraints: Vec<Lit> = Vec::new();
    let mut macro_bad: Lit = FALSE;
    let mut prefix_ok: Lit = TRUE;

    // 2. Unroll `period` substeps symbolically inside `out`.
    for step in 0..period {
        let mut map = vec![FALSE; g.nodes.len()];
        map[0] = FALSE;

        // Fresh inputs for this substep.
        let mut inp_idx = 0usize;
        let mut latch_idx = 0usize;
        for (v, node) in g.nodes.iter().enumerate().skip(1) {
            let lit = match *node {
                Node::Const => FALSE,
                Node::Input => {
                    let il = out.input();
                    if let Some(name) = g.names.get(&(v as u32)) {
                        out.names.insert(var(il), format!("{name}__p{step}"));
                    }
                    inp_idx += 1;
                    il
                }
                Node::Latch => {
                    let ll = cur_latches[latch_idx];
                    latch_idx += 1;
                    ll
                }
                Node::And(a, b) => {
                    let ma = map_lit(&map, a);
                    let mb = map_lit(&map, b);
                    out.and(ma, mb)
                }
            };
            map[v] = lit;
        }
        debug_assert_eq!(inp_idx, g.inputs.len());
        debug_assert_eq!(latch_idx, g.latches.len());

        // Conjoin this substep's constraints.
        let mut step_c = TRUE;
        for &c in &g.constraints {
            let mc = map_lit(&map, c);
            step_c = out.and(step_c, mc);
            macro_constraints.push(mc);
        }
        prefix_ok = out.and(prefix_ok, step_c);

        // Disjoin this substep's bad outputs (guarded by prefix constraints holding).
        for &b in &g.bads {
            let mb = map_lit(&map, b);
            let guarded = out.and(prefix_ok, mb);
            macro_bad = out.or(macro_bad, guarded);
        }

        // Advance symbolic latch state to the next substep.
        cur_latches = g.latches.iter().map(|l| map_lit(&map, l.next)).collect();
    }

    for (li, &nl) in init_latches.iter().enumerate() {
        out.set_next(nl, cur_latches[li]);
    }
    out.constraints = macro_constraints;
    out.bads = vec![macro_bad];
    out
}

#[inline]
fn map_lit(map: &[Lit], lit: Lit) -> Lit {
    if lit <= TRUE {
        return lit;
    }
    let base = map[var(lit) as usize];
    if is_neg(lit) {
        neg(base)
    } else {
        base
    }
}

/// Independently verify a `period`-step inductive invariant `clauses` (over `orig`'s
/// latch literals) directly on the **original unfolded** AIG `orig`:
/// 1. Initiation: `init(s_0) => clauses(s_0)`
/// 2. Substep safety: for every `k in 0..period`, `clauses(s_0) & T^k & C(0..=k) => !bad(s_k)`
/// 3. Consecution: `clauses(s_0) & T^period & C(0..period) => clauses(s_period)`
pub fn verify_p_step_invariant(
    orig: &Aig,
    period: usize,
    clauses: &[certify::Clause],
    make_sat: &dyn Fn() -> Box<dyn Sat>,
) -> Result<(), String> {
    if period < 2 {
        return Err("period must be >= 2".into());
    }

    // 1. Initiation check at frame 0 (free_init = false -> enforce initial state).
    {
        let mut u = Unroll::new(orig, make_sat(), false);
        u.add_frame();
        for (ci, cl) in clauses.iter().enumerate() {
            let neg_cl: Vec<i32> = cl.iter().map(|&l| -u.lit(0, l)).collect();
            if u.sat.solve(&neg_cl) != Answer::Unsat {
                return Err(format!("p-step initiation failed on clause {ci}"));
            }
        }
    }

    // 2. Unroll `period + 1` unconstrained frames (free_init = true) assuming `clauses` at frame 0.
    let mut u = Unroll::new(orig, make_sat(), true);
    for _ in 0..=period {
        u.add_frame();
    }
    for cl in clauses {
        let c0: Vec<i32> = cl.iter().map(|&l| u.lit(0, l)).collect();
        u.sat.add_clause(&c0);
    }

    // 2a. Safety across every substep k in 0..period.
    for k in 0..period {
        for (bi, &b) in orig.bads.iter().enumerate() {
            let bk = u.lit(k, b);
            if u.sat.solve(&[bk]) != Answer::Unsat {
                return Err(format!(
                    "p-step safety failed at substep {k} for bad output {bi}"
                ));
            }
        }
    }

    // 2b. Consecution from frame 0 to frame `period`.
    for (ci, cl) in clauses.iter().enumerate() {
        let neg_cp: Vec<i32> = cl.iter().map(|&l| -u.lit(period, l)).collect();
        if u.sat.solve(&neg_cp) != Answer::Unsat {
            return Err(format!("p-step consecution failed on clause {ci}"));
        }
    }

    Ok(())
}

/// Fold `g` by `period`, solve the macro-step model with `Ic3`, and verify the
/// resulting `period`-step invariant directly on the original unfolded `g`.
pub fn solve_period_p(
    g: &Aig,
    period: usize,
    make_sat: impl Fn() -> Box<dyn Sat> + Copy + Sync + 'static,
    ctx: &RunContext,
) -> PeriodFoldOutcome {
    let folded = fold_p_steps(g, period);
    let Some(mut ic3) = Ic3::new(&folded, Box::new(make_sat)) else {
        return PeriodFoldOutcome {
            period,
            verdict: Verdict::Unknown {
                reason: "folded ic3 init failed".into(),
            },
            invariant_clauses: 0,
        };
    };

    match ic3.check(ctx) {
        Verdict::Safe => {
            if let Some(cubes) = ic3.invariant() {
                // Map folded latch literals back to `g`'s latch literals by identical latch index.
                let clauses = remap_folded_cubes_to_orig(&folded, g, &cubes);
                if verify_p_step_invariant(g, period, &clauses, &make_sat).is_ok() {
                    return PeriodFoldOutcome {
                        period,
                        verdict: Verdict::Safe,
                        invariant_clauses: clauses.len(),
                    };
                }
            }
            PeriodFoldOutcome {
                period,
                verdict: Verdict::Unknown {
                    reason: "p-step invariant failed unfolded verification".into(),
                },
                invariant_clauses: 0,
            }
        }
        Verdict::Unsafe { depth } => {
            // Confirm concrete CEX on original unfolded AIG within `(depth + 1) * period`.
            let max_d = (depth.unwrap_or(0) as usize + 1) * period;
            for d in 0..=max_d {
                if let Ok(trace) = certify::find_unsafe(g, d, &make_sat, &|| ctx.should_stop()) {
                    if certify::replay_unsafe(g, d, &trace).is_ok() {
                        return PeriodFoldOutcome {
                            period,
                            verdict: Verdict::Unsafe {
                                depth: Some(d as u32),
                            },
                            invariant_clauses: 0,
                        };
                    }
                }
            }
            PeriodFoldOutcome {
                period,
                verdict: Verdict::Unknown {
                    reason: "folded CEX failed unfolded replay".into(),
                },
                invariant_clauses: 0,
            }
        }
        other => PeriodFoldOutcome {
            period,
            verdict: other,
            invariant_clauses: 0,
        },
    }
}

fn remap_folded_cubes_to_orig(folded: &Aig, orig: &Aig, cubes: &[Cube]) -> Vec<certify::Clause> {
    let mut folded_var_to_orig_lit = std::collections::HashMap::new();
    for (i, fl) in folded.latches.iter().enumerate() {
        folded_var_to_orig_lit.insert(var(fl.lit), orig.latches[i].lit);
    }
    cubes
        .iter()
        .map(|cube| {
            cube.iter()
                .map(|&l| {
                    let orig_pos = folded_var_to_orig_lit[&var(l)];
                    // Cube literal `l` becomes clause literal `!l`.
                    if is_neg(l) {
                        orig_pos
                    } else {
                        neg(orig_pos)
                    }
                })
                .collect()
        })
        .collect()
}
