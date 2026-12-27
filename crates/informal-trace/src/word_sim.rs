//! Word-level Btor2 trace replay for counterexamples on models containing
//! unblasted `Sort::Array` states (produced by word-level SMT engines such as
//! `informal-wkind`, `informal-wbmc`, and `informal-ic3sa`).

use crate::word_val::{
    eval_const, has_bv_key, lookup_array_init, lookup_bv, ArrVal, Bv, Val,
};
use crate::{split_index, TraceData, TraceVar, Witness, HALF_CYCLE};
use anyhow::{anyhow, bail, Context, Result};
use informal_ir::{Line, Model, Op, Sort};
use std::collections::{BTreeMap, HashMap};
use std::path::Path;

fn req_arg(l: &Line, idx: usize) -> Result<i64> {
    l.args
        .get(idx)
        .copied()
        .ok_or_else(|| anyhow!("line {}: missing arg {idx}", l.id))
}

/// Evaluate all non-control lines of `m` for one frame given `state_vals` and
/// `frame_in`. When `apply_inits` is `true`, updates `state_vals` and `env`
/// from `Op::Init` assignments and returns whether any state changed.
fn eval_frame(
    m: &Model,
    state_vals: &mut HashMap<u32, Val>,
    frame_in: &HashMap<String, bool>,
    apply_inits: bool,
) -> Result<(HashMap<u32, Val>, bool)> {
    let mut env: HashMap<u32, Val> = HashMap::new();
    for l in m.lines() {
        if l.op == Op::State {
            if let Some(v) = state_vals.get(&l.id) {
                env.insert(l.id, v.clone());
            }
        }
    }
    let get_val = |env: &HashMap<u32, Val>, arg: i64| -> Result<Val> {
        let base = env
            .get(&(arg.unsigned_abs() as u32))
            .ok_or_else(|| anyhow!("node {} used before definition", arg.abs()))?;
        if arg < 0 {
            Ok(Val::Bv(base.as_bv()?.not()))
        } else {
            Ok(base.clone())
        }
    };
    let mut init_changed = false;
    for l in m.lines() {
        match l.op {
            Op::State => continue,
            Op::Input => {
                let sid = l.sort.ok_or_else(|| anyhow!("input {} missing sort", l.id))?;
                let bw = m
                    .width(sid)
                    .ok_or_else(|| anyhow!("input {} must be bitvec", l.id))?
                    as usize;
                let name = l.symbol.as_deref().unwrap_or("");
                env.insert(l.id, Val::Bv(lookup_bv(frame_in, name, bw)));
            }
            Op::Zero | Op::One | Op::Ones | Op::Const | Op::Constd | Op::Consth => {
                let sid = l.sort.ok_or_else(|| anyhow!("const {} missing sort", l.id))?;
                let bw = m.width(sid).ok_or_else(|| anyhow!("const must be bv"))? as usize;
                env.insert(l.id, Val::Bv(eval_const(l, bw)?));
            }
            Op::Init => {
                if apply_inits && l.args.len() >= 2 && l.args[0] > 0 {
                    let st_id = l.args[0] as u32;
                    let rhs = get_val(&env, l.args[1])?;
                    let st_sort = m.line(st_id).and_then(|sl| sl.sort).and_then(|s| m.sort(s));
                    let init_val = match (st_sort, rhs) {
                        (Some(Sort::Array { .. }), Val::Bv(fill)) => Val::Arr(ArrVal {
                            default: fill,
                            entries: HashMap::new(),
                        }),
                        (_, v) => v,
                    };
                    if state_vals.get(&st_id) != Some(&init_val) {
                        init_changed = true;
                    }
                    env.insert(st_id, init_val.clone());
                    state_vals.insert(st_id, init_val);
                }
            }
            Op::Next | Op::Bad | Op::Constraint | Op::Output | Op::Fair | Op::Justice => {
                continue
            }
            _ => {
                let v = eval_op(m, l, &env, &get_val)?;
                env.insert(l.id, v);
            }
        }
    }
    Ok((env, init_changed))
}

/// Replay `w` on a Btor2 model containing `Sort::Array` states and emit
/// [`TraceData`] for all bit-vector inputs, bit-vector states, and named
/// bit-vector `output` aliases.
pub(crate) fn replay_btor2_word(
    model_path: &Path,
    w: &Witness,
    prop: &str,
    clocks: &[&str],
) -> Result<TraceData> {
    if w.frames.len() <= w.depth {
        bail!(
            "witness has {} frames, need at least {}",
            w.frames.len(),
            w.depth + 1
        );
    }
    let text = std::fs::read_to_string(model_path)
        .with_context(|| format!("reading {}", model_path.display()))?;
    let m = informal_ir::parse(&text)
        .map_err(|e| anyhow!("parsing {}: {e}", model_path.display()))?;

    let mut next_map: HashMap<u32, i64> = HashMap::new();
    for l in m.lines() {
        if l.op == Op::Next && l.args.len() >= 2 && l.args[0] > 0 {
            next_map.insert(l.args[0] as u32, l.args[1]);
        }
    }

    let mut state_vals: HashMap<u32, Val> = HashMap::new();
    for l in m.with_op(Op::State) {
        let sid = l.sort.ok_or_else(|| anyhow!("state {} missing sort", l.id))?;
        let name = l.symbol.as_deref().unwrap_or("");
        let val = match m.sort(sid) {
            Some(Sort::BitVec(bw)) => Val::Bv(lookup_bv(&w.init, name, bw as usize)),
            Some(Sort::Array { index, element }) => {
                let iw = m.width(index).unwrap_or(1) as usize;
                let ew = m.width(element).unwrap_or(1) as usize;
                Val::Arr(lookup_array_init(&w.init, name, iw, ew))
            }
            None => bail!("state {} unknown sort {sid}", l.id),
        };
        state_vals.insert(l.id, val);
    }

    let get_val = |env: &HashMap<u32, Val>, arg: i64| -> Result<Val> {
        let base = env
            .get(&(arg.unsigned_abs() as u32))
            .ok_or_else(|| anyhow!("node {} used before definition", arg.abs()))?;
        if arg < 0 {
            Ok(Val::Bv(base.as_bv()?.not()))
        } else {
            Ok(base.clone())
        }
    };

    let init_passes = m.with_op(Op::Init).count().clamp(1, 64);
    let n_frames = w.depth + 1;
    let mut frame_envs: Vec<HashMap<u32, Val>> = Vec::with_capacity(n_frames);
    let mut bad_by_frame: Vec<bool> = Vec::with_capacity(n_frames);

    for (f_idx, frame_in) in w.frames.iter().enumerate().take(n_frames) {
        // On frame 0, resolve ALL `Op::Init` assignments first so any combinational
        // or `Op::Read` node appearing earlier in Btor2 line order sees the
        // initialized array/state value in the final frame-0 evaluation pass.
        if f_idx == 0 {
            for _ in 0..init_passes {
                let (_, changed) = eval_frame(&m, &mut state_vals, frame_in, true)?;
                if !changed {
                    break;
                }
            }
        }
        let (env, _) = eval_frame(&m, &mut state_vals, frame_in, false)?;

        // Check all constraints at frame `f_idx`.
        for (ci, l) in m.with_op(Op::Constraint).enumerate() {
            let c = get_val(&env, req_arg(l, 0)?)?.as_bv()?.as_bool();
            if !c {
                bail!("the witness breaks constraint {ci} at frame {f_idx}");
            }
        }
        let mut any_bad = false;
        for l in m.with_op(Op::Bad) {
            if get_val(&env, req_arg(l, 0)?)?.as_bv()?.as_bool() {
                any_bad = true;
            }
        }
        bad_by_frame.push(any_bad);

        // Advance states to next frame.
        let mut next_states = HashMap::new();
        for l in m.with_op(Op::State) {
            if let Some(&n_arg) = next_map.get(&l.id) {
                next_states.insert(l.id, get_val(&env, n_arg)?);
            } else if let (Some(name), Some(Sort::BitVec(bw))) =
                (l.symbol.as_deref(), l.sort.and_then(|sid| m.sort(sid)))
            {
                let free_key = format!("{name}$next_free");
                if has_bv_key(frame_in, &free_key, bw as usize) {
                    next_states.insert(l.id, Val::Bv(lookup_bv(frame_in, &free_key, bw as usize)));
                } else if let Some(cur) = env.get(&l.id) {
                    next_states.insert(l.id, cur.clone());
                }
            } else if let Some(cur) = env.get(&l.id) {
                next_states.insert(l.id, cur.clone());
            }
        }
        state_vals = next_states;
        frame_envs.push(env);
    }

    if !bad_by_frame[w.depth] {
        bail!(
            "the witness does not reach the property at depth {}",
            w.depth
        );
    }

    let half_cycle = m.with_op(Op::State).any(|l| {
        l.symbol
            .as_deref()
            .is_some_and(|n| split_index(n).0 == HALF_CYCLE)
    });
    let mut clock_leaves: Vec<&str> = Vec::new();
    for &c in clocks {
        let leaf = c.rsplit('.').next().unwrap_or(c);
        if !leaf.is_empty() && !clock_leaves.contains(&leaf) {
            clock_leaves.push(leaf);
        }
    }
    if clock_leaves.is_empty() {
        clock_leaves.push("clk");
    }

    let mut clock_ids: Vec<Option<u32>> = vec![None; clock_leaves.len()];
    let mut sig_order: Vec<(String, u32)> = Vec::new();
    let mut seen_names: BTreeMap<String, ()> = BTreeMap::new();
    for l in m.lines() {
        if !matches!(l.op, Op::Input | Op::State) {
            continue;
        }
        let Some(name) = l.symbol.as_deref() else {
            continue;
        };
        if !matches!(l.sort.and_then(|s| m.sort(s)), Some(Sort::BitVec(_))) {
            continue;
        }
        if half_cycle {
            if let Some(ci) = clock_leaves.iter().position(|&leaf| {
                name == leaf || name.split_once('.').is_some_and(|(_, tail)| tail == leaf)
            }) {
                clock_ids[ci] = Some(l.id);
                continue;
            }
        }
        if seen_names.insert(name.to_string(), ()).is_none() {
            sig_order.push((name.to_string(), l.id));
        }
    }

    let top = sig_order
        .iter()
        .find_map(|(n, _)| n.split_once('.').map(|(t, _)| t.to_string()))
        .unwrap_or_else(|| "top".into());

    let extract_bits = |id: u32, neg: bool| -> Vec<Vec<Option<bool>>> {
        frame_envs
            .iter()
            .map(|env| match env.get(&id) {
                Some(Val::Bv(bv)) => bv.0.iter().map(|&b| Some(b ^ neg)).collect(),
                _ => vec![None],
            })
            .collect()
    };

    let mut vars = vec![TraceVar {
        scope: vec![top.clone()],
        name: clock_leaves[0].to_string(),
        bits: clock_ids[0].map_or_else(Vec::new, |id| extract_bits(id, false)),
    }];
    for (&leaf, cid) in clock_leaves.iter().zip(&clock_ids).skip(1) {
        if let Some(id) = *cid {
            vars.push(TraceVar {
                scope: vec![top.clone()],
                name: leaf.to_string(),
                bits: extract_bits(id, false),
            });
        }
    }

    let split_scope = |full: &str, remap_sva: bool| -> (Vec<String>, String) {
        let mut parts: Vec<String> = full.split('.').map(str::to_string).collect();
        let leaf = parts.pop().unwrap_or_default();
        if remap_sva && (leaf.starts_with("informal_") || leaf.starts_with("_sva_")) {
            parts = vec!["informal".into()];
        } else if parts.is_empty() {
            parts.push(top.clone());
        }
        (parts, leaf)
    };

    for (full, id) in &sig_order {
        let (scope, name) = split_scope(full, true);
        vars.push(TraceVar {
            scope,
            name,
            bits: extract_bits(*id, false),
        });
    }
    for l in m.with_op(Op::Output) {
        let Some(full) = l.symbol.as_deref() else {
            continue;
        };
        if seen_names.contains_key(full) {
            continue;
        }
        let Some(&arg) = l.args.first() else {
            continue;
        };
        let aid = arg.unsigned_abs() as u32;
        if !matches!(frame_envs.first().and_then(|e| e.get(&aid)), Some(Val::Bv(_))) {
            continue;
        }
        let (scope, name) = split_scope(full, false);
        if name.starts_with("informal_") {
            continue;
        }
        vars.push(TraceVar {
            scope,
            name,
            bits: extract_bits(aid, arg < 0),
        });
    }
    vars.push(TraceVar {
        scope: vec!["informal".into()],
        name: prop.to_string(),
        bits: bad_by_frame.iter().map(|&b| vec![Some(b)]).collect(),
    });

    Ok(TraceData {
        prop: prop.to_string(),
        frames: n_frames,
        half_cycle,
        vars,
        notes: Vec::new(),
    })
}

type ValLookup<'a> = &'a dyn Fn(&HashMap<u32, Val>, i64) -> Result<Val>;

fn eval_op(m: &Model, l: &Line, env: &HashMap<u32, Val>, get: ValLookup<'_>) -> Result<Val> {
    let bv = |i: usize| -> Result<Bv> {
        let arg = req_arg(l, i)?;
        Ok(get(env, arg)?.as_bv()?.clone())
    };
    let num = |i: usize| -> Result<usize> {
        l.nums
            .get(i)
            .ok_or_else(|| anyhow!("line {}: missing num {i}", l.id))?
            .parse::<usize>()
            .map_err(|e| anyhow!("line {}: bad num: {e}", l.id))
    };

    Ok(match l.op {
        Op::Not => Val::Bv(bv(0)?.not()),
        Op::Inc => {
            let a = bv(0)?;
            Val::Bv(a.add(&Bv::one(a.width())))
        }
        Op::Dec => {
            let a = bv(0)?;
            Val::Bv(a.sub(&Bv::one(a.width())))
        }
        Op::Neg => Val::Bv(bv(0)?.neg()),
        Op::Redand => Val::Bv(Bv::from_bool(bv(0)?.0.iter().all(|&b| b))),
        Op::Redor => Val::Bv(Bv::from_bool(bv(0)?.0.iter().any(|&b| b))),
        Op::Redxor => Val::Bv(Bv::from_bool(bv(0)?.0.iter().fold(false, |a, &b| a ^ b))),
        Op::Slice => {
            let a = bv(0)?;
            let hi = num(0)?;
            let lo = num(1)?;
            if lo > hi || hi >= a.width() {
                bail!("line {}: slice [{hi}:{lo}] out of bounds", l.id);
            }
            Val::Bv(Bv(a.0[lo..=hi].to_vec()))
        }
        Op::Uext => {
            let mut a = bv(0)?.0;
            a.extend(std::iter::repeat_n(false, num(0)?));
            Val::Bv(Bv(a))
        }
        Op::Sext => {
            let a = bv(0)?;
            let s = a.sign_bit();
            let mut bits = a.0;
            bits.extend(std::iter::repeat_n(s, num(0)?));
            Val::Bv(Bv(bits))
        }
        Op::Concat => {
            // Btor2 concat(hi, lo): `lo` occupies LSBs, `hi` occupies MSBs.
            let hi = bv(0)?;
            let lo = bv(1)?;
            let mut bits = lo.0;
            bits.extend(hi.0);
            Val::Bv(Bv(bits))
        }
        Op::Ite => {
            let cond = bv(0)?.as_bool();
            let branch = if cond { req_arg(l, 1)? } else { req_arg(l, 2)? };
            get(env, branch)?
        }
        Op::Eq => {
            let a = get(env, req_arg(l, 0)?)?;
            let b = get(env, req_arg(l, 1)?)?;
            Val::Bv(Bv::from_bool(a.eq_val(&b)?))
        }
        Op::Neq => {
            let a = get(env, req_arg(l, 0)?)?;
            let b = get(env, req_arg(l, 1)?)?;
            Val::Bv(Bv::from_bool(!a.eq_val(&b)?))
        }
        Op::Iff => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv::from_bool(a.as_bool() == b.as_bool()))
        }
        Op::Implies => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv::from_bool(!a.as_bool() || b.as_bool()))
        }
        Op::And => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv(a.0.iter().zip(&b.0).map(|(&x, &y)| x && y).collect()))
        }
        Op::Nand => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv(a.0.iter().zip(&b.0).map(|(&x, &y)| !(x && y)).collect()))
        }
        Op::Or => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv(a.0.iter().zip(&b.0).map(|(&x, &y)| x || y).collect()))
        }
        Op::Nor => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv(a.0.iter().zip(&b.0).map(|(&x, &y)| !(x || y)).collect()))
        }
        Op::Xor => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv(a.0.iter().zip(&b.0).map(|(&x, &y)| x ^ y).collect()))
        }
        Op::Xnor => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv(a.0.iter().zip(&b.0).map(|(&x, &y)| x == y).collect()))
        }
        Op::Ult => Val::Bv(Bv::from_bool(bv(0)?.ult(&bv(1)?))),
        Op::Ulte => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv::from_bool(a.ult(&b) || a == b))
        }
        Op::Ugt => Val::Bv(Bv::from_bool(bv(1)?.ult(&bv(0)?))),
        Op::Ugte => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv::from_bool(!a.ult(&b)))
        }
        Op::Slt => Val::Bv(Bv::from_bool(bv(0)?.slt(&bv(1)?))),
        Op::Slte => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv::from_bool(a.slt(&b) || a == b))
        }
        Op::Sgt => Val::Bv(Bv::from_bool(bv(1)?.slt(&bv(0)?))),
        Op::Sgte => {
            let (a, b) = (bv(0)?, bv(1)?);
            Val::Bv(Bv::from_bool(!a.slt(&b)))
        }
        Op::Add => Val::Bv(bv(0)?.add(&bv(1)?)),
        Op::Sub => Val::Bv(bv(0)?.sub(&bv(1)?)),
        Op::Mul => Val::Bv(bv(0)?.mul(&bv(1)?)),
        Op::Udiv => Val::Bv(bv(0)?.udiv_urem(&bv(1)?).0),
        Op::Urem => Val::Bv(bv(0)?.udiv_urem(&bv(1)?).1),
        Op::Sdiv => Val::Bv(bv(0)?.sdiv_srem(&bv(1)?).0),
        Op::Srem => Val::Bv(bv(0)?.sdiv_srem(&bv(1)?).1),
        Op::Smod => {
            let (a, b) = (bv(0)?, bv(1)?);
            let (_, r) = a.sdiv_srem(&b);
            let zero = Bv::zero(r.width());
            if r != zero && (r.sign_bit() != b.sign_bit()) {
                Val::Bv(r.add(&b))
            } else {
                Val::Bv(r)
            }
        }
        Op::Sll => Val::Bv(bv(0)?.sll(&bv(1)?)),
        Op::Srl => Val::Bv(bv(0)?.srl(&bv(1)?)),
        Op::Sra => Val::Bv(bv(0)?.sra(&bv(1)?)),
        Op::Rol => Val::Bv(bv(0)?.rol(&bv(1)?)),
        Op::Ror => Val::Bv(bv(0)?.ror(&bv(1)?)),
        Op::Uaddo => {
            let (a, b) = (bv(0)?, bv(1)?);
            let s = a.add(&b);
            Val::Bv(Bv::from_bool(s.ult(&a)))
        }
        Op::Saddo => {
            let (a, b) = (bv(0)?, bv(1)?);
            let s = a.add(&b);
            Val::Bv(Bv::from_bool(
                (a.sign_bit() == b.sign_bit()) && (s.sign_bit() != a.sign_bit()),
            ))
        }
        Op::Usubo => Val::Bv(Bv::from_bool(bv(0)?.ult(&bv(1)?))),
        Op::Ssubo => {
            let (a, b) = (bv(0)?, bv(1)?);
            let s = a.sub(&b);
            Val::Bv(Bv::from_bool(
                (a.sign_bit() != b.sign_bit()) && (s.sign_bit() != a.sign_bit()),
            ))
        }
        Op::Umulo => {
            let (a, b) = (bv(0)?, bv(1)?);
            let w = a.width();
            let mut ea = a.0;
            ea.resize(w * 2, false);
            let mut eb = b.0;
            eb.resize(w * 2, false);
            let prod = Bv(ea).mul(&Bv(eb));
            Val::Bv(Bv::from_bool(prod.0[w..].iter().any(|&bit| bit)))
        }
        Op::Smulo => {
            let (a, b) = (bv(0)?, bv(1)?);
            let w = a.width();
            if w == 0 {
                return Ok(Val::Bv(Bv::from_bool(false)));
            }
            let (sa, sb) = (a.sign_bit(), b.sign_bit());
            let mut ea = a.0;
            ea.resize(w * 2, sa);
            let mut eb = b.0;
            eb.resize(w * 2, sb);
            let prod = Bv(ea).mul(&Bv(eb));
            let sign = prod.0[w - 1];
            Val::Bv(Bv::from_bool(prod.0[w..].iter().any(|&bit| bit != sign)))
        }
        Op::Sdivo => {
            let (a, b) = (bv(0)?, bv(1)?);
            let w = a.width();
            let mut min_s = vec![false; w];
            if w > 0 {
                min_s[w - 1] = true;
            }
            Val::Bv(Bv::from_bool(a == Bv(min_s) && b == Bv::ones(w)))
        }
        Op::Udivo => Val::Bv(Bv::from_bool(false)),
        Op::Read => {
            let arr = get(env, req_arg(l, 0)?)?;
            let idx = bv(1)?;
            Val::Bv(arr.as_arr()?.read(&idx))
        }
        Op::Write => {
            let arr = get(env, req_arg(l, 0)?)?;
            let idx = bv(1)?;
            let val = bv(2)?;
            Val::Arr(arr.as_arr()?.write(idx, val))
        }
        other => {
            let _ = m;
            bail!("unsupported Btor2 op `{}` in word replay", other.name());
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parse_witness, replay_witness};

    #[test]
    fn word_replay_handles_initialized_and_uninitialized_arrays_and_rejects_bad_witness() {
        let dir =
            std::env::temp_dir().join(format!("informal-trace-arr-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();

        let init_arr = "\
1 sort bitvec 4
2 sort bitvec 8
3 sort bitvec 1
4 sort array 1 2
5 zero 2
6 state 4 top.mem
7 init 4 6 5
8 input 1 top.a
9 input 1 top.b
10 constd 2 42
11 write 4 6 8 10
12 next 4 6 11
13 read 2 6 9
14 eq 3 13 10
15 bad 14 p_arr
";
        let p1 = dir.join("init_arr.btor2");
        std::fs::write(&p1, init_arr).unwrap();
        let w_ok = parse_witness(
            "informalw 1\ndepth 1\ninit\n\
             @0 top.a[0]=1 top.a[1]=0 top.a[2]=0 top.a[3]=0 top.b[0]=0 top.b[1]=0 top.b[2]=0 top.b[3]=0\n\
             @1 top.a[0]=0 top.a[1]=0 top.a[2]=0 top.a[3]=0 top.b[0]=1 top.b[1]=0 top.b[2]=0 top.b[3]=0\n",
        )
        .unwrap();
        let td = replay_witness(&p1, &w_ok, "p_arr", "clk").unwrap();
        let vcd = td.to_vcd();
        assert!(vcd.contains("$var reg 1"), "{vcd}");
        assert!(vcd.contains("p_arr"), "{vcd}");

        let w_bad = parse_witness(
            "informalw 1\ndepth 1\ninit\n\
             @0 top.a[0]=1 top.a[1]=0 top.a[2]=0 top.a[3]=0\n\
             @1 top.b[0]=0 top.b[1]=1 top.b[2]=0 top.b[3]=0\n",
        )
        .unwrap();
        assert!(replay_witness(&p1, &w_bad, "p_arr", "clk").is_err());

        let uninit_arr = "\
1 sort bitvec 4
2 sort bitvec 8
3 sort bitvec 1
4 sort array 1 2
5 state 4 top.mem
6 input 1 top.raddr
7 read 2 5 6
8 constd 2 5
9 eq 3 7 8
10 bad 9 p_uninit
";
        let p2 = dir.join("uninit_arr.btor2");
        std::fs::write(&p2, uninit_arr).unwrap();
        let w_uninit = parse_witness(
            "informalw 1\ndepth 0\ninit top.mem@0011[0]=1 top.mem@0011[2]=1\n\
             @0 top.raddr[0]=1 top.raddr[1]=1 top.raddr[2]=0 top.raddr[3]=0\n",
        )
        .unwrap();
        let td2 = replay_witness(&p2, &w_uninit, "p_uninit", "clk").unwrap();
        assert!(td2.to_vcd().contains("p_uninit"));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn word_replay_handles_init_after_read_truncated_witness_nextless_state_and_dup_sorts() {
        let dir =
            std::env::temp_dir().join(format!("informal-trace-edge-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();

        // 1. `Op::Init` appearing AFTER `Op::Read` in line order: frame-0 read MUST see
        //    the initialized fill value `7` rather than default 0.
        let init_after_read = "\
1 sort bitvec 4
2 sort bitvec 8
3 sort bitvec 1
4 sort array 1 2
5 state 4 top.mem
6 input 1 top.addr
7 read 2 5 6
8 constd 2 7
9 init 4 5 8
10 eq 3 7 8
11 bad 10 p_init_after
";
        let p1 = dir.join("init_after_read.btor2");
        std::fs::write(&p1, init_after_read).unwrap();
        let w1 = parse_witness("informalw 1\ndepth 0\ninit\n@0 top.addr[0]=1\n").unwrap();
        let td1 = replay_witness(&p1, &w1, "p_init_after", "clk").unwrap();
        assert!(td1.to_vcd().contains("p_init_after"));

        // 2. Truncated witness (`frames.len() <= depth`) must return `Err`, never panic.
        let trunc = Witness {
            depth: 2,
            init: HashMap::new(),
            frames: vec![HashMap::new()],
        };
        assert!(replay_btor2_word(&p1, &trunc, "p_init_after", &["clk"]).is_err());

        // 3. `next`-less `BitVec` state advances via `<name>$next_free` emitted in frame k,
        //    and live array reads using duplicate bitvec sort IDs of equal width replay cleanly.
        let nextless = "\
1 sort bitvec 4
2 sort bitvec 4
3 sort bitvec 8
4 sort bitvec 1
5 sort array 1 3
6 state 5 top.mem
7 state 2 top.free_reg
8 zero 2
9 init 2 7 8
10 read 3 6 7
11 constd 3 9
12 eq 4 10 11
13 bad 12 p_nextless
";
        let p2 = dir.join("nextless.btor2");
        std::fs::write(&p2, nextless).unwrap();
        let w2 = parse_witness(
            "informalw 1\ndepth 1\ninit top.mem@0101[0]=1 top.mem@0101[3]=1\n\
             @0 top.free_reg$next_free[0]=1 top.free_reg$next_free[1]=0 top.free_reg$next_free[2]=1 top.free_reg$next_free[3]=0\n\
             @1\n",
        )
        .unwrap();
        let td2 = replay_witness(&p2, &w2, "p_nextless", "clk").unwrap();
        assert!(td2.to_vcd().contains("p_nextless"));

        // 4. `Bv::rol` / `Bv::ror` on >128-bit values compute exact shift modulo width.
        let mut wide = vec![false; 130];
        wide[0] = true;
        let mut sh = vec![false; 130];
        sh[129] = true; // 2^129 mod 130 == 122
        let rot = Bv(wide.clone()).rol(&Bv(sh.clone()));
        assert!(rot.0[122], "2^129 mod 130 == 122");
        let unrot = rot.ror(&Bv(sh));
        assert_eq!(unrot.0, wide);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
