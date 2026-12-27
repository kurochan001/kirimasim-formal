//! Word-level k-induction (`informal-wkind`) on Bitwuzla.

#[cfg(informal_bitwuzla)]
use crate::ffi::{
    build_sorts, collect_state_map, extract_named_witness, unroll_step, with_cancel, Bz,
    UnrollCtx, T,
};
#[cfg(informal_bitwuzla)]
use informal_engine::Progress;
use informal_engine::{
    Capabilities, CheckRequest, Effort, Engine, EngineDomain, EngineKind, EngineResult,
    ModelFormat, RunContext, Verdict,
};
use informal_ir::Model;
#[cfg(informal_bitwuzla)]
use informal_ir::{Op, Sort};
#[cfg(informal_bitwuzla)]
use std::collections::HashMap;
use std::time::Instant;

/// Word-level k-induction on Bitwuzla (with simple-path state uniqueness for
/// pure bit-vector models and pure k-induction without array extensionality
/// simple-path when `Sort::Array` states are present).
pub struct WordKind {
    /// Optional fixed depth ceiling overriding `CheckRequest::max_depth`.
    pub max_depth: Option<usize>,
}

impl Engine for WordKind {
    fn name(&self) -> &str {
        "informal-wkind"
    }
    fn capabilities(&self) -> Capabilities {
        Capabilities {
            formats: vec![ModelFormat::Btor2],
            proves: true,
            finds_bugs: true,
            domain: EngineDomain::WordLevel,
            kind: EngineKind::KInduction,
            arrays: true,
            min_effort: Effort::Low,
            ..Default::default()
        }
    }
    fn shed_rank(&self) -> u32 {
        3
    }
    fn check(&self, req: &CheckRequest, ctx: &RunContext) -> anyhow::Result<EngineResult> {
        let t0 = Instant::now();
        let text = std::fs::read_to_string(&req.model)?;
        let m = informal_ir::parse(&text)?;
        let eff_max = self.max_depth.or_else(|| req.max_depth.map(|d| d as usize));
        let (verdict, witness) = run_kind(&m, ctx, eff_max, self.name())?;
        Ok(EngineResult {
            engine: self.name().into(),
            verdict,
            wall_ms: t0.elapsed().as_millis(),
            witness,
            certificate: None,
        })
    }
}

#[cfg(not(informal_bitwuzla))]
fn run_kind(
    _: &Model,
    _: &RunContext,
    _: Option<usize>,
    _: &str,
) -> anyhow::Result<(Verdict, Option<String>)> {
    Ok((
        Verdict::Unknown {
            reason: "built without Bitwuzla".into(),
        },
        None,
    ))
}

#[cfg(informal_bitwuzla)]
fn run_kind(
    m: &Model,
    ctx: &RunContext,
    max: Option<usize>,
    name: &str,
) -> anyhow::Result<(Verdict, Option<String>)> {
    if m.with_op(Op::Bad).next().is_none() {
        return Ok((
            Verdict::Unknown {
                reason: "model has no bad-state property".into(),
            },
            None,
        ));
    }
    if m.with_op(Op::Fair).next().is_some() || m.with_op(Op::Justice).next().is_some() {
        return Ok((
            Verdict::Unknown {
                reason: "liveness is not supported by this engine".into(),
            },
            None,
        ));
    }
    with_cancel(ctx, |left, cancel| {
        let bz_base = Bz::new_models(left, cancel)?;
        let bz_step = Bz::new(left, cancel)?;
        unroll_kind(m, &bz_base, &bz_step, ctx, max, name)
    })
}

#[cfg(informal_bitwuzla)]
fn unroll_kind(
    m: &Model,
    bz_base: &Bz,
    bz_step: &Bz,
    ctx: &RunContext,
    max: Option<usize>,
    name: &str,
) -> anyhow::Result<(Verdict, Option<String>)> {
    let sorts_base = build_sorts(m, bz_base)?;
    let sorts_step = build_sorts(m, bz_step)?;
    let next = collect_state_map(m, Op::Next)?;
    let init = collect_state_map(m, Op::Init)?;
    let uctx_base = UnrollCtx {
        model: m,
        bz: bz_base,
        sorts: &sorts_base,
        init: &init,
        next: &next,
    };
    let uctx_step = UnrollCtx {
        model: m,
        bz: bz_step,
        sorts: &sorts_step,
        init: &init,
        next: &next,
    };
    let state_ids: Vec<u32> = m.with_op(Op::State).map(|l| l.id).collect();
    let has_array_states = m
        .with_op(Op::State)
        .any(|l| matches!(l.sort.and_then(|sid| m.sort(sid)), Some(Sort::Array { .. })));

    let mut prev_base: HashMap<u32, T> = HashMap::new();
    let mut frames_base: Vec<HashMap<u32, T>> = Vec::new();
    let mut prev_step: HashMap<u32, T> = HashMap::new();
    let mut step_states: Vec<Vec<T>> = Vec::new();
    let mut k = 0usize;

    loop {
        if ctx.should_stop() {
            return Ok((
                Verdict::Unknown {
                    reason: ctx.stop_reason().into(),
                },
                None,
            ));
        }
        if max.is_some_and(|d| k > d) {
            return Ok((
                Verdict::Unknown {
                    reason: format!("bound {} reached", k - 1),
                },
                None,
            ));
        }

        let (f_base, bad_base) = unroll_step(&uctx_base, &prev_base, k, true)?;
        frames_base.push(f_base.clone());
        match bz_base.solve(&[bad_base])? {
            10 => {
                let witness =
                    extract_named_witness(m, bz_base, &sorts_base, &init, &frames_base, k).ok();
                return Ok((
                    Verdict::Unsafe {
                        depth: Some(k as u32),
                    },
                    witness,
                ));
            }
            20 => {
                if state_ids.is_empty() {
                    return Ok((Verdict::Safe, None));
                }
                let nb = bz_base.op("not", &[bad_base], 0, 0)?;
                bz_base.assert(nb)?;
            }
            _ => {
                return Ok((
                    Verdict::Unknown {
                        reason: ctx.stop_reason().into(),
                    },
                    None,
                ))
            }
        }
        prev_base = f_base;

        let (f_step, bad_step) = unroll_step(&uctx_step, &prev_step, k, false)?;
        // Simple-path uniqueness is ONLY asserted for pure bit-vector models:
        // when `Sort::Array` states exist, omitting simple-path avoids quadratic
        // `(not (= mem_i mem_j))` array-extensionality blowup while remaining
        // 100% sound (and never asserting unsound BV-only uniqueness).
        if !has_array_states && !state_ids.is_empty() && k <= 32 {
            let cur_snap: Vec<T> = state_ids
                .iter()
                .map(|s| {
                    f_step
                        .get(s)
                        .copied()
                        .ok_or_else(|| anyhow::anyhow!("missing state term n{s}"))
                })
                .collect::<anyhow::Result<_>>()?;
            for earlier in &step_states {
                let mut diffs = Vec::with_capacity(state_ids.len());
                for (&t_old, &t_new) in earlier.iter().zip(&cur_snap) {
                    let eq = bz_step.op("eq", &[t_old, t_new], 0, 0)?;
                    diffs.push(bz_step.op("not", &[eq], 0, 0)?);
                }
                let mut any_diff = diffs[0];
                for &d in &diffs[1..] {
                    any_diff = bz_step.op("or", &[any_diff, d], 0, 0)?;
                }
                bz_step.assert(any_diff)?;
            }
            step_states.push(cur_snap);
        }

        match bz_step.solve(&[bad_step])? {
            20 => return Ok((Verdict::Safe, None)),
            10 => {
                let nb = bz_step.op("not", &[bad_step], 0, 0)?;
                bz_step.assert(nb)?;
            }
            _ => {
                return Ok((
                    Verdict::Unknown {
                        reason: ctx.stop_reason().into(),
                    },
                    None,
                ))
            }
        }

        ctx.report(Progress {
            engine: name.into(),
            bound: Some(k as u32),
            note: String::new(),
            output: None,
        });
        prev_step = f_step;
        k += 1;
    }
}
