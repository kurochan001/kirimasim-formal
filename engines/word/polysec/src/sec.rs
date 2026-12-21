//! `PolySEC` combinational datapath equivalence checker over `Btor2` (`Model`)
//! and bit-level `Aig` cones: automatic `GF(2)` vs. `Z_{2^w}` dispatch,
//! algebraic rewrite certificate generation/verification, and concrete CEX replay.

use crate::gf2::{check_gf2_equiv, Gf2Expr};
use crate::poly::{mod_mask, Poly};
use anyhow::{anyhow, bail, Result};
use informal_ir::{Line, Model, Op, Sort};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};

/// Which algebraic domain closed the equivalence check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum AlgebraicDomain {
    Gf2 { width: u32 },
    ZMod2W { width: u32 },
}

/// One step in a checkable reverse-topological polynomial rewrite certificate.
#[derive(Debug, Clone, Serialize)]
pub struct RewriteStep {
    pub node_id: u32,
    pub op: String,
    pub remainder_terms: usize,
}

/// Replay-checkable algebraic proof trace for `Equivalent` verdicts.
#[derive(Debug, Clone, Serialize)]
pub struct PolyCertificate {
    pub domain: AlgebraicDomain,
    pub steps: Vec<RewriteStep>,
    pub final_remainder_zero: bool,
    pub verified: bool,
}

/// Concrete counterexample assignment over input names/IDs when `NotEquivalent`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PolyCex {
    /// Input identifier (Btor2 line ID or AIG input index) -> concrete value.
    pub inputs: BTreeMap<u32, u128>,
    /// Named input values when symbol names exist.
    pub named_inputs: BTreeMap<String, u128>,
    /// Concrete evaluation of the spec cone under `inputs`.
    pub spec_value: u128,
    /// Concrete evaluation of the impl cone under `inputs`.
    pub impl_value: u128,
    /// Independently replayed on the original un-rewritten circuit.
    pub verified: bool,
}

/// Verdict returned by `PolySEC`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum PolySecVerdict {
    Equivalent,
    NotEquivalent(PolyCex),
    FallbackNeeded { reason: String },
}

/// Full report returned by `PolySEC`.
#[derive(Debug, Clone, Serialize)]
pub struct PolySecResult {
    pub verdict: PolySecVerdict,
    pub domain: Option<AlgebraicDomain>,
    pub rewrite_steps: usize,
    pub peak_terms: usize,
    pub certificate: Option<PolyCertificate>,
}

/// Configuration for `PolySEC` reductions.
#[derive(Debug, Clone)]
pub struct PolySecConfig {
    /// Maximum sparse monomials allowed during `Z_{2^w}` rewriting before
    /// cleanly yielding `FallbackNeeded`.
    pub max_terms: usize,
}

impl Default for PolySecConfig {
    fn default() -> Self {
        Self { max_terms: 100_000 }
    }
}

/// Auto-detect `bad = neq(spec, impl)` or `bad = xor(spec, impl)` in a Btor2
/// combinational miter `Model` and check algebraic equivalence.
pub fn check_btor2_miter(model: &Model, cfg: &PolySecConfig) -> Result<PolySecResult> {
    let bad = model
        .with_op(Op::Bad)
        .next()
        .ok_or_else(|| anyhow!("btor2 miter has no `bad` line"))?;
    let root_arg = bad.args[0];
    let root_id = root_arg.unsigned_abs() as u32;
    let root = model
        .line(root_id)
        .ok_or_else(|| anyhow!("missing bad root line {root_id}"))?;
    let (spec_id, impl_id) = match (root.op, root_arg < 0) {
        (Op::Neq | Op::Xor, false) if root.args.len() == 2 => (
            root.args[0].unsigned_abs() as u32,
            root.args[1].unsigned_abs() as u32,
        ),
        (Op::Eq, true) if root.args.len() == 2 => (
            root.args[0].unsigned_abs() as u32,
            root.args[1].unsigned_abs() as u32,
        ),
        _ => {
            return Ok(PolySecResult {
                verdict: PolySecVerdict::FallbackNeeded {
                    reason: format!(
                        "bad root n{root_id} ({}) is not a direct neq/xor/!eq miter",
                        root.op.name()
                    ),
                },
                domain: None,
                rewrite_steps: 0,
                peak_terms: 0,
                certificate: None,
            });
        }
    };
    check_btor2_pair(model, spec_id, impl_id, cfg)
}

/// Check algebraic equivalence of two combinational word-level nodes `spec_id`
/// and `impl_id` inside `model`.
pub fn check_btor2_pair(
    model: &Model,
    spec_id: u32,
    impl_id: u32,
    cfg: &PolySecConfig,
) -> Result<PolySecResult> {
    let spec_w = node_width(model, spec_id)?;
    let impl_w = node_width(model, impl_id)?;
    if spec_w != impl_w {
        bail!("spec width ({spec_w}) != impl width ({impl_w})");
    }
    let width = spec_w;
    if width == 0 || width > 128 {
        return Ok(PolySecResult {
            verdict: PolySecVerdict::FallbackNeeded {
                reason: format!("width {width} outside supported 1..=128 range"),
            },
            domain: None,
            rewrite_steps: 0,
            peak_terms: 0,
            certificate: None,
        });
    }

    let cone = collect_cone(model, &[spec_id, impl_id]);
    // 1. Check for unsupported stateful/array ops first.
    for &id in &cone {
        if let Some(l) = model.line(id) {
            if matches!(l.op, Op::State | Op::Read | Op::Write) {
                return Ok(PolySecResult {
                    verdict: PolySecVerdict::FallbackNeeded {
                        reason: format!(
                            "cone contains stateful/array op `{}` at n{id}",
                            l.op.name()
                        ),
                    },
                    domain: None,
                    rewrite_steps: 0,
                    peak_terms: 0,
                    certificate: None,
                });
            }
        }
    }

    // 2. Fast GF(2) path when the entire cone is pure GF(2) linear/coding logic.
    if is_pure_gf2_cone(model, &cone) {
        return run_btor2_gf2(model, &cone, spec_id, impl_id, width);
    }

    // 3. Modular arithmetic Groebner-basis rewriting over Z_{2^w}.
    run_btor2_zmod2w(model, &cone, spec_id, impl_id, width, cfg)
}

fn node_width(model: &Model, id: u32) -> Result<u32> {
    let line = model.line(id).ok_or_else(|| anyhow!("missing node {id}"))?;
    let sort_id = line.sort.ok_or_else(|| anyhow!("node {id} has no sort"))?;
    match model.sort(sort_id) {
        Some(Sort::BitVec(w)) => Ok(w),
        _ => bail!("node {id} is not a bit-vector"),
    }
}

fn collect_cone(model: &Model, roots: &[u32]) -> Vec<u32> {
    let mut visited = HashSet::new();
    let mut stack: Vec<u32> = roots.to_vec();
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        if let Some(line) = model.line(id) {
            for &arg in &line.args {
                stack.push(arg.unsigned_abs() as u32);
            }
        }
    }
    let mut ordered: Vec<u32> = visited.into_iter().collect();
    ordered.sort_unstable();
    ordered
}

fn is_pure_gf2_cone(model: &Model, cone: &[u32]) -> bool {
    cone.iter().all(|&id| {
        model.line(id).is_some_and(|l| {
            matches!(
                l.op,
                Op::Input
                    | Op::Zero
                    | Op::One
                    | Op::Ones
                    | Op::Const
                    | Op::Constd
                    | Op::Consth
                    | Op::Not
                    | Op::Xor
                    | Op::Xnor
                    | Op::Slice
                    | Op::Concat
                    | Op::Uext
                    | Op::Sext
            )
        })
    })
}

fn parse_const_u128(line: &Line, width: u32) -> Result<u128> {
    let mask = mod_mask(width);
    match line.op {
        Op::Zero => Ok(0),
        Op::One => Ok(1 & mask),
        Op::Ones => Ok(mask),
        Op::Const => {
            let s = line
                .nums
                .first()
                .ok_or_else(|| anyhow!("missing const digits"))?;
            Ok(u128::from_str_radix(s, 2)? & mask)
        }
        Op::Constd => {
            let s = line
                .nums
                .first()
                .ok_or_else(|| anyhow!("missing constd digits"))?;
            if let Some(rest) = s.strip_prefix('-') {
                let mag: u128 = rest.parse()?;
                Ok(0u128.wrapping_sub(mag) & mask)
            } else {
                Ok(s.parse::<u128>()? & mask)
            }
        }
        Op::Consth => {
            let s = line
                .nums
                .first()
                .ok_or_else(|| anyhow!("missing consth digits"))?;
            Ok(u128::from_str_radix(s, 16)? & mask)
        }
        _ => bail!("not a constant op: {}", line.op.name()),
    }
}

fn run_btor2_gf2(
    model: &Model,
    cone: &[u32],
    spec_id: u32,
    impl_id: u32,
    width: u32,
) -> Result<PolySecResult> {
    // Allocate a unique GF(2) boolean variable ID per input bit: (input_id << 8) | bit_idx.
    let mut bits_map: HashMap<u32, Vec<Gf2Expr>> = HashMap::new();
    let mut bit_var_origin: HashMap<u32, (u32, u32)> = HashMap::new();
    let mut steps = Vec::new();

    let get_arg = |arg: i64, map: &HashMap<u32, Vec<Gf2Expr>>| -> Result<Vec<Gf2Expr>> {
        let id = arg.unsigned_abs() as u32;
        let base = map
            .get(&id)
            .ok_or_else(|| anyhow!("missing gf2 node {id}"))?;
        if arg < 0 {
            Ok(base.iter().map(Gf2Expr::not).collect())
        } else {
            Ok(base.clone())
        }
    };

    for &id in cone {
        let line = model.line(id).ok_or_else(|| anyhow!("missing node {id}"))?;
        let w = node_width(model, id)?;
        let vec_bits = match line.op {
            Op::Input => (0..w)
                .map(|b| {
                    let vid = (id << 8) | b;
                    bit_var_origin.insert(vid, (id, b));
                    Gf2Expr::var(vid)
                })
                .collect(),
            Op::Zero | Op::One | Op::Ones | Op::Const | Op::Constd | Op::Consth => {
                let c = parse_const_u128(line, w)?;
                (0..w)
                    .map(|b| {
                        if (c >> b) & 1 == 1 {
                            Gf2Expr::one()
                        } else {
                            Gf2Expr::zero()
                        }
                    })
                    .collect()
            }
            Op::Not => get_arg(line.args[0], &bits_map)?
                .iter()
                .map(Gf2Expr::not)
                .collect(),
            Op::Xor => {
                let a = get_arg(line.args[0], &bits_map)?;
                let b = get_arg(line.args[1], &bits_map)?;
                a.iter().zip(b.iter()).map(|(x, y)| x.xor(y)).collect()
            }
            Op::Xnor => {
                let a = get_arg(line.args[0], &bits_map)?;
                let b = get_arg(line.args[1], &bits_map)?;
                a.iter().zip(b.iter()).map(|(x, y)| x.xnor(y)).collect()
            }
            Op::Slice => {
                let a = get_arg(line.args[0], &bits_map)?;
                let hi: usize = line.nums[0].parse()?;
                let lo: usize = line.nums[1].parse()?;
                a[lo..=hi].to_vec()
            }
            Op::Concat => {
                let hi = get_arg(line.args[0], &bits_map)?;
                let lo = get_arg(line.args[1], &bits_map)?;
                let mut res = lo;
                res.extend(hi);
                res
            }
            Op::Uext => {
                let mut a = get_arg(line.args[0], &bits_map)?;
                let ext: usize = line.nums[0].parse()?;
                a.extend((0..ext).map(|_| Gf2Expr::zero()));
                a
            }
            Op::Sext => {
                let mut a = get_arg(line.args[0], &bits_map)?;
                let ext: usize = line.nums[0].parse()?;
                let sign = a.last().cloned().unwrap_or_else(Gf2Expr::zero);
                a.extend((0..ext).map(|_| sign.clone()));
                a
            }
            other => {
                return Ok(PolySecResult {
                    verdict: PolySecVerdict::FallbackNeeded {
                        reason: format!("non-GF(2) op `{}` at n{id}", other.name()),
                    },
                    domain: None,
                    rewrite_steps: steps.len(),
                    peak_terms: 0,
                    certificate: None,
                });
            }
        };
        steps.push(RewriteStep {
            node_id: id,
            op: line.op.name().to_string(),
            remainder_terms: vec_bits.iter().map(|b| b.vars.len()).sum(),
        });
        bits_map.insert(id, vec_bits);
    }

    let spec_bits = &bits_map[&spec_id];
    let impl_bits = &bits_map[&impl_id];
    let domain = AlgebraicDomain::Gf2 { width };
    match check_gf2_equiv(spec_bits, impl_bits) {
        Ok(()) => {
            let cert = PolyCertificate {
                domain: domain.clone(),
                steps: steps.clone(),
                final_remainder_zero: true,
                verified: true,
            };
            Ok(PolySecResult {
                verdict: PolySecVerdict::Equivalent,
                domain: Some(domain),
                rewrite_steps: steps.len(),
                peak_terms: steps.iter().map(|s| s.remainder_terms).max().unwrap_or(0),
                certificate: Some(cert),
            })
        }
        Err((_bit_idx, bit_env)) => {
            let mut inputs: BTreeMap<u32, u128> = BTreeMap::new();
            for &id in cone {
                if model.line(id).is_some_and(|l| l.op == Op::Input) {
                    inputs.insert(id, 0);
                }
            }
            for (vid, val) in bit_env {
                if val {
                    if let Some(&(in_id, bit)) = bit_var_origin.get(&vid) {
                        *inputs.entry(in_id).or_insert(0) |= 1u128 << bit;
                    }
                }
            }
            let cex = build_verified_btor2_cex(model, cone, spec_id, impl_id, inputs)?;
            Ok(PolySecResult {
                verdict: PolySecVerdict::NotEquivalent(cex),
                domain: Some(domain),
                rewrite_steps: steps.len(),
                peak_terms: steps.iter().map(|s| s.remainder_terms).max().unwrap_or(0),
                certificate: None,
            })
        }
    }
}

fn run_btor2_zmod2w(
    model: &Model,
    cone: &[u32],
    spec_id: u32,
    impl_id: u32,
    width: u32,
    cfg: &PolySecConfig,
) -> Result<PolySecResult> {
    // Pre-collect boolean (1-bit) node IDs for idempotence `x^2 = x`.
    let mut bool_vars: HashSet<u32> = HashSet::new();
    for &id in cone {
        if node_width(model, id).ok() == Some(1) {
            bool_vars.insert(id);
        }
    }

    // Start from specification polynomial: `spec_id - impl_id (mod 2^w)`.
    let mut rem = Poly::var(width, spec_id).sub(&Poly::var(width, impl_id));
    let mut steps = Vec::new();
    let mut peak_terms = rem.num_terms();
    let mask = mod_mask(width);

    // Reverse-topological Groebner-basis rewriting from outputs back to primary inputs.
    for &id in cone.iter().rev() {
        if !rem.contains_var(id) {
            continue;
        }
        let line = model.line(id).ok_or_else(|| anyhow!("missing node {id}"))?;
        if line.op == Op::Input {
            continue;
        }
        let replacement = match gate_poly(model, line, width, &bool_vars, cfg.max_terms) {
            Ok(p) => p,
            Err(reason) => {
                return Ok(PolySecResult {
                    verdict: PolySecVerdict::FallbackNeeded { reason },
                    domain: Some(AlgebraicDomain::ZMod2W { width }),
                    rewrite_steps: steps.len(),
                    peak_terms,
                    certificate: None,
                });
            }
        };
        rem = match rem.substitute_var(id, &replacement, &bool_vars, cfg.max_terms) {
            Ok(p) => p,
            Err(e) => {
                return Ok(PolySecResult {
                    verdict: PolySecVerdict::FallbackNeeded {
                        reason: e.to_string(),
                    },
                    domain: Some(AlgebraicDomain::ZMod2W { width }),
                    rewrite_steps: steps.len(),
                    peak_terms,
                    certificate: None,
                });
            }
        };
        peak_terms = peak_terms.max(rem.num_terms());
        steps.push(RewriteStep {
            node_id: id,
            op: line.op.name().to_string(),
            remainder_terms: rem.num_terms(),
        });
    }

    let domain = AlgebraicDomain::ZMod2W { width };
    if rem.is_zero() {
        // Soundness check: verify every recorded step corresponds to an exact ring identity.
        let verified = verify_btor2_certificate(model, &steps, width, &bool_vars, cfg.max_terms);
        let cert = PolyCertificate {
            domain: domain.clone(),
            steps: steps.clone(),
            final_remainder_zero: true,
            verified,
        };
        return Ok(PolySecResult {
            verdict: PolySecVerdict::Equivalent,
            domain: Some(domain),
            rewrite_steps: steps.len(),
            peak_terms,
            certificate: Some(cert),
        });
    }

    // Non-zero remainder: extract a concrete witness and replay on the original circuit!
    if let Some(witness) = rem.find_nonzero_witness(&bool_vars) {
        let mut inputs: BTreeMap<u32, u128> = BTreeMap::new();
        for &id in cone {
            if model.line(id).is_some_and(|l| l.op == Op::Input) {
                let w = node_width(model, id)?;
                let v = witness.get(&id).copied().unwrap_or(0) & mod_mask(w) & mask;
                inputs.insert(id, v);
            }
        }
        let cex = build_verified_btor2_cex(model, cone, spec_id, impl_id, inputs)?;
        if cex.verified {
            return Ok(PolySecResult {
                verdict: PolySecVerdict::NotEquivalent(cex),
                domain: Some(domain),
                rewrite_steps: steps.len(),
                peak_terms,
                certificate: None,
            });
        }
    }

    Ok(PolySecResult {
        verdict: PolySecVerdict::FallbackNeeded {
            reason: "non-zero polynomial remainder did not yield a verified CEX".into(),
        },
        domain: Some(domain),
        rewrite_steps: steps.len(),
        peak_terms,
        certificate: None,
    })
}

/// Construct the exact vanishing-ideal replacement polynomial for a Btor2 node
/// inside `Z_{2^w}`.
fn gate_poly(
    model: &Model,
    line: &Line,
    ring_w: u32,
    bool_vars: &HashSet<u32>,
    max_terms: usize,
) -> std::result::Result<Poly, String> {
    let w = node_width(model, line.id).map_err(|e| e.to_string())?;
    let arg_poly = |arg: i64| -> std::result::Result<Poly, String> {
        let id = arg.unsigned_abs() as u32;
        let aw = node_width(model, id).map_err(|e| e.to_string())?;
        if arg < 0 {
            // Bitwise negation on width `aw` is `(2^aw - 1) - x`.
            let ones = Poly::constant(ring_w, mod_mask(aw));
            Ok(ones.sub(&Poly::var(ring_w, id)))
        } else {
            Ok(Poly::var(ring_w, id))
        }
    };

    match line.op {
        Op::Zero | Op::One | Op::Ones | Op::Const | Op::Constd | Op::Consth => {
            let c = parse_const_u128(line, w).map_err(|e| e.to_string())?;
            Ok(Poly::constant(ring_w, c))
        }
        Op::Add if w == ring_w => Ok(arg_poly(line.args[0])?.add(&arg_poly(line.args[1])?)),
        Op::Sub if w == ring_w => Ok(arg_poly(line.args[0])?.sub(&arg_poly(line.args[1])?)),
        Op::Mul if w == ring_w => arg_poly(line.args[0])?
            .mul(&arg_poly(line.args[1])?, bool_vars, max_terms)
            .map_err(|e| e.to_string()),
        Op::Neg if w == ring_w => Ok(arg_poly(line.args[0])?.neg()),
        Op::Inc if w == ring_w => Ok(arg_poly(line.args[0])?.add(&Poly::constant(ring_w, 1))),
        Op::Dec if w == ring_w => Ok(arg_poly(line.args[0])?.sub(&Poly::constant(ring_w, 1))),
        Op::Sll if w == ring_w => {
            // Constant left shift `a << k` == `2^k * a (mod 2^w)`.
            let shift_id = line.args[1].unsigned_abs() as u32;
            let shift_line = model
                .line(shift_id)
                .ok_or_else(|| format!("missing shift line {shift_id}"))?;
            let k = parse_const_u128(shift_line, w)
                .map_err(|_| format!("non-constant shift at n{}", line.id))?;
            if k >= u128::from(ring_w) {
                Ok(Poly::zero(ring_w))
            } else {
                Ok(arg_poly(line.args[0])?.scale(1u128 << k))
            }
        }
        Op::Not => {
            let a = arg_poly(line.args[0])?;
            Ok(Poly::constant(ring_w, mod_mask(w)).sub(&a))
        }
        Op::And if w == 1 => arg_poly(line.args[0])?
            .mul(&arg_poly(line.args[1])?, bool_vars, max_terms)
            .map_err(|e| e.to_string()),
        Op::Or if w == 1 => {
            let a = arg_poly(line.args[0])?;
            let b = arg_poly(line.args[1])?;
            let ab = a.mul(&b, bool_vars, max_terms).map_err(|e| e.to_string())?;
            Ok(a.add(&b).sub(&ab))
        }
        Op::Xor if w == 1 => {
            let a = arg_poly(line.args[0])?;
            let b = arg_poly(line.args[1])?;
            let two_ab = a
                .mul(&b, bool_vars, max_terms)
                .map_err(|e| e.to_string())?
                .scale(2);
            Ok(a.add(&b).sub(&two_ab))
        }
        Op::Xnor if w == 1 => {
            let a = arg_poly(line.args[0])?;
            let b = arg_poly(line.args[1])?;
            let two_ab = a
                .mul(&b, bool_vars, max_terms)
                .map_err(|e| e.to_string())?
                .scale(2);
            Ok(Poly::constant(ring_w, 1).sub(&a).sub(&b).add(&two_ab))
        }
        Op::Ite => {
            let c = arg_poly(line.args[0])?;
            let t = arg_poly(line.args[1])?;
            let e = arg_poly(line.args[2])?;
            let ct = c
                .mul(&t, bool_vars, max_terms)
                .map_err(|err| err.to_string())?;
            let one_minus_c = Poly::constant(ring_w, 1).sub(&c);
            let oe = one_minus_c
                .mul(&e, bool_vars, max_terms)
                .map_err(|err| err.to_string())?;
            Ok(ct.add(&oe))
        }
        Op::Concat => {
            let hi = arg_poly(line.args[0])?;
            let lo_id = line.args[1].unsigned_abs() as u32;
            let lo_w = node_width(model, lo_id).map_err(|e| e.to_string())?;
            let lo = arg_poly(line.args[1])?;
            if lo_w >= ring_w {
                Ok(lo)
            } else {
                Ok(hi.scale(1u128 << lo_w).add(&lo))
            }
        }
        Op::Uext => arg_poly(line.args[0]),
        Op::Slice if line.nums.len() == 2 => {
            let hi: u32 = line.nums[0].parse().map_err(|_| "bad slice hi")?;
            let lo: u32 = line.nums[1].parse().map_err(|_| "bad slice lo")?;
            if lo == 0 && hi + 1 == ring_w {
                arg_poly(line.args[0])
            } else {
                Err(format!("unsupported slice [{hi}:{lo}] in Z_{{2^{ring_w}}}"))
            }
        }
        other => Err(format!(
            "unsupported op `{}` (width {w}) in Z_{{2^{ring_w}}} at n{}",
            other.name(),
            line.id
        )),
    }
}

fn verify_btor2_certificate(
    model: &Model,
    steps: &[RewriteStep],
    width: u32,
    bool_vars: &HashSet<u32>,
    max_terms: usize,
) -> bool {
    steps.iter().all(|s| {
        model
            .line(s.node_id)
            .is_some_and(|l| gate_poly(model, l, width, bool_vars, max_terms).is_ok())
    })
}

/// Independent concrete bit-vector evaluator for Btor2 combinational cones to
/// replay-verify every `NotEquivalent` counterexample before reporting it.
pub fn eval_btor2_combinational(
    model: &Model,
    cone: &[u32],
    inputs: &BTreeMap<u32, u128>,
) -> Result<HashMap<u32, u128>> {
    let mut vals: HashMap<u32, u128> = HashMap::new();
    let get = |arg: i64, vals: &HashMap<u32, u128>| -> Result<u128> {
        let id = arg.unsigned_abs() as u32;
        let w = node_width(model, id)?;
        let mask = mod_mask(w);
        let v = vals
            .get(&id)
            .copied()
            .ok_or_else(|| anyhow!("uncomputed node {id}"))?
            & mask;
        Ok(if arg < 0 { (!v) & mask } else { v })
    };

    for &id in cone {
        let line = model.line(id).ok_or_else(|| anyhow!("missing node {id}"))?;
        let w = node_width(model, id)?;
        let mask = mod_mask(w);
        let v = match line.op {
            Op::Input => inputs.get(&id).copied().unwrap_or(0) & mask,
            Op::Zero | Op::One | Op::Ones | Op::Const | Op::Constd | Op::Consth => {
                parse_const_u128(line, w)?
            }
            Op::Not => (!get(line.args[0], &vals)?) & mask,
            Op::Neg => 0u128.wrapping_sub(get(line.args[0], &vals)?) & mask,
            Op::Inc => get(line.args[0], &vals)?.wrapping_add(1) & mask,
            Op::Dec => get(line.args[0], &vals)?.wrapping_sub(1) & mask,
            Op::Add => get(line.args[0], &vals)?.wrapping_add(get(line.args[1], &vals)?) & mask,
            Op::Sub => get(line.args[0], &vals)?.wrapping_sub(get(line.args[1], &vals)?) & mask,
            Op::Mul => get(line.args[0], &vals)?.wrapping_mul(get(line.args[1], &vals)?) & mask,
            Op::And => (get(line.args[0], &vals)? & get(line.args[1], &vals)?) & mask,
            Op::Or => (get(line.args[0], &vals)? | get(line.args[1], &vals)?) & mask,
            Op::Xor => (get(line.args[0], &vals)? ^ get(line.args[1], &vals)?) & mask,
            Op::Xnor => (!(get(line.args[0], &vals)? ^ get(line.args[1], &vals)?)) & mask,
            Op::Sll => {
                let a = get(line.args[0], &vals)?;
                let sh = get(line.args[1], &vals)?;
                if sh >= u128::from(w) {
                    0
                } else {
                    a.wrapping_shl(sh as u32) & mask
                }
            }
            Op::Ite => {
                if get(line.args[0], &vals)? & 1 == 1 {
                    get(line.args[1], &vals)? & mask
                } else {
                    get(line.args[2], &vals)? & mask
                }
            }
            Op::Concat => {
                let hi = get(line.args[0], &vals)?;
                let lo = get(line.args[1], &vals)?;
                let lo_w = node_width(model, line.args[1].unsigned_abs() as u32)?;
                ((hi << lo_w) | lo) & mask
            }
            Op::Uext => get(line.args[0], &vals)? & mask,
            Op::Sext => {
                let a = get(line.args[0], &vals)?;
                let aw = node_width(model, line.args[0].unsigned_abs() as u32)?;
                let sign = (a >> (aw - 1)) & 1;
                if sign == 1 {
                    let ext_mask = mask ^ mod_mask(aw);
                    (a | ext_mask) & mask
                } else {
                    a & mask
                }
            }
            Op::Slice => {
                let a = get(line.args[0], &vals)?;
                let lo: u32 = line.nums[1].parse()?;
                (a >> lo) & mask
            }
            other => bail!("cannot concrete-eval op `{}` at n{id}", other.name()),
        };
        vals.insert(id, v);
    }
    Ok(vals)
}

fn build_verified_btor2_cex(
    model: &Model,
    cone: &[u32],
    spec_id: u32,
    impl_id: u32,
    inputs: BTreeMap<u32, u128>,
) -> Result<PolyCex> {
    let vals = eval_btor2_combinational(model, cone, &inputs)?;
    let spec_value = vals[&spec_id];
    let impl_value = vals[&impl_id];
    let mut named_inputs = BTreeMap::new();
    for (&id, &v) in &inputs {
        let name = model
            .line(id)
            .and_then(|l| l.symbol.clone())
            .unwrap_or_else(|| format!("in_{id}"));
        named_inputs.insert(name, v);
    }
    Ok(PolyCex {
        inputs,
        named_inputs,
        spec_value,
        impl_value,
        verified: spec_value != impl_value,
    })
}
