//! Arbitrary-width bit-vector and array value primitives for word-level Btor2
//! trace replay (`word_sim`).

use crate::split_index;
use anyhow::{anyhow, bail, Result};
use informal_ir::{Line, Op};
use std::collections::HashMap;

/// LSB-first arbitrary-width bit-vector value.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct Bv(pub(crate) Vec<bool>);

impl Bv {
    pub(crate) fn zero(w: usize) -> Self {
        Bv(vec![false; w])
    }
    pub(crate) fn one(w: usize) -> Self {
        let mut v = vec![false; w];
        if w > 0 {
            v[0] = true;
        }
        Bv(v)
    }
    pub(crate) fn ones(w: usize) -> Self {
        Bv(vec![true; w])
    }
    pub(crate) fn from_bool(b: bool) -> Self {
        Bv(vec![b])
    }
    pub(crate) fn as_bool(&self) -> bool {
        self.0.first().copied().unwrap_or(false)
    }
    pub(crate) fn width(&self) -> usize {
        self.0.len()
    }
    pub(crate) fn sign_bit(&self) -> bool {
        self.0.last().copied().unwrap_or(false)
    }
    pub(crate) fn not(&self) -> Self {
        Bv(self.0.iter().map(|&b| !b).collect())
    }
    pub(crate) fn add(&self, rhs: &Self) -> Self {
        let mut out = Vec::with_capacity(self.0.len());
        let mut carry = false;
        for (&a, &b) in self.0.iter().zip(&rhs.0) {
            out.push(a ^ b ^ carry);
            carry = (a && b) || (a && carry) || (b && carry);
        }
        Bv(out)
    }
    pub(crate) fn neg(&self) -> Self {
        self.not().add(&Self::one(self.width()))
    }
    pub(crate) fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }
    pub(crate) fn ult(&self, rhs: &Self) -> bool {
        for (&a, &b) in self.0.iter().zip(&rhs.0).rev() {
            if a != b {
                return !a && b;
            }
        }
        false
    }
    pub(crate) fn slt(&self, rhs: &Self) -> bool {
        let (sa, sb) = (self.sign_bit(), rhs.sign_bit());
        if sa != sb {
            return sa && !sb;
        }
        self.ult(rhs)
    }
    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        let w = self.width();
        let mut acc = Self::zero(w);
        for (i, &bit) in rhs.0.iter().enumerate() {
            if !bit {
                continue;
            }
            let mut shifted = vec![false; w];
            shifted[i..w].copy_from_slice(&self.0[..(w - i)]);
            acc = acc.add(&Bv(shifted));
        }
        acc
    }
    pub(crate) fn to_u128_clamped(&self) -> Option<u128> {
        if self.width() > 128 && self.0[128..].iter().any(|&b| b) {
            return None;
        }
        let mut v = 0u128;
        for (i, &b) in self.0.iter().take(128).enumerate() {
            if b {
                v |= 1u128 << i;
            }
        }
        Some(v)
    }
    /// Exact bit-by-bit unsigned remainder `self % modulus` for arbitrary width.
    pub(crate) fn rem_usize(&self, modulus: usize) -> usize {
        if modulus == 0 {
            return 0;
        }
        let m = modulus as u128;
        let mut rem = 0u128;
        for &b in self.0.iter().rev() {
            rem = ((rem << 1) | u128::from(b)) % m;
        }
        rem as usize
    }
    pub(crate) fn udiv_urem(&self, rhs: &Self) -> (Self, Self) {
        let w = self.width();
        if rhs.0.iter().all(|&b| !b) {
            return (Self::ones(w), self.clone());
        }
        let mut q = vec![false; w];
        let mut r = Self::zero(w);
        for i in (0..w).rev() {
            for j in (1..w).rev() {
                r.0[j] = r.0[j - 1];
            }
            r.0[0] = self.0[i];
            if !r.ult(rhs) {
                r = r.sub(rhs);
                q[i] = true;
            }
        }
        (Bv(q), r)
    }
    pub(crate) fn sdiv_srem(&self, rhs: &Self) -> (Self, Self) {
        let w = self.width();
        if rhs.0.iter().all(|&b| !b) {
            let q = if self.sign_bit() {
                Self::one(w)
            } else {
                Self::ones(w)
            };
            return (q, self.clone());
        }
        let sa = self.sign_bit();
        let sb = rhs.sign_bit();
        let ua = if sa { self.neg() } else { self.clone() };
        let ub = if sb { rhs.neg() } else { rhs.clone() };
        let (uq, ur) = ua.udiv_urem(&ub);
        let q = if sa ^ sb { uq.neg() } else { uq };
        let r = if sa { ur.neg() } else { ur };
        (q, r)
    }
    pub(crate) fn sll(&self, rhs: &Self) -> Self {
        let w = self.width();
        let Some(sh) = rhs.to_u128_clamped().and_then(|v| usize::try_from(v).ok()) else {
            return Self::zero(w);
        };
        if sh >= w {
            return Self::zero(w);
        }
        let mut out = vec![false; w];
        out[sh..w].copy_from_slice(&self.0[..(w - sh)]);
        Bv(out)
    }
    pub(crate) fn srl(&self, rhs: &Self) -> Self {
        let w = self.width();
        let Some(sh) = rhs.to_u128_clamped().and_then(|v| usize::try_from(v).ok()) else {
            return Self::zero(w);
        };
        if sh >= w {
            return Self::zero(w);
        }
        let mut out = vec![false; w];
        out[..(w - sh)].copy_from_slice(&self.0[sh..w]);
        Bv(out)
    }
    pub(crate) fn sra(&self, rhs: &Self) -> Self {
        let w = self.width();
        let fill = self.sign_bit();
        let Some(sh) = rhs.to_u128_clamped().and_then(|v| usize::try_from(v).ok()) else {
            return Bv(vec![fill; w]);
        };
        if sh >= w {
            return Bv(vec![fill; w]);
        }
        let mut out = vec![fill; w];
        out[..(w - sh)].copy_from_slice(&self.0[sh..w]);
        Bv(out)
    }
    pub(crate) fn rol(&self, rhs: &Self) -> Self {
        let w = self.width();
        if w == 0 {
            return self.clone();
        }
        let sh = rhs.rem_usize(w);
        let mut out = vec![false; w];
        for i in 0..w {
            out[(i + sh) % w] = self.0[i];
        }
        Bv(out)
    }
    pub(crate) fn ror(&self, rhs: &Self) -> Self {
        let w = self.width();
        if w == 0 {
            return self.clone();
        }
        let sh = rhs.rem_usize(w);
        let mut out = vec![false; w];
        for i in 0..w {
            out[i] = self.0[(i + sh) % w];
        }
        Bv(out)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ArrVal {
    pub(crate) default: Bv,
    pub(crate) entries: HashMap<Bv, Bv>,
}

impl ArrVal {
    pub(crate) fn new(elem_w: usize) -> Self {
        Self {
            default: Bv::zero(elem_w),
            entries: HashMap::new(),
        }
    }
    pub(crate) fn read(&self, addr: &Bv) -> Bv {
        self.entries
            .get(addr)
            .cloned()
            .unwrap_or_else(|| self.default.clone())
    }
    pub(crate) fn write(&self, addr: Bv, val: Bv) -> Self {
        let mut next = self.clone();
        next.entries.insert(addr, val);
        next
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Val {
    Bv(Bv),
    Arr(ArrVal),
}

impl Val {
    pub(crate) fn as_bv(&self) -> Result<&Bv> {
        match self {
            Val::Bv(b) => Ok(b),
            Val::Arr(_) => bail!("expected bitvec value, got array"),
        }
    }
    pub(crate) fn as_arr(&self) -> Result<&ArrVal> {
        match self {
            Val::Arr(a) => Ok(a),
            Val::Bv(_) => bail!("expected array value, got bitvec"),
        }
    }
    pub(crate) fn eq_val(&self, other: &Self) -> Result<bool> {
        match (self, other) {
            (Val::Bv(a), Val::Bv(b)) => Ok(a == b),
            (Val::Arr(a), Val::Arr(b)) => {
                if a.default != b.default {
                    return Ok(false);
                }
                for (k, va) in &a.entries {
                    if b.read(k) != *va {
                        return Ok(false);
                    }
                }
                for (k, vb) in &b.entries {
                    if a.read(k) != *vb {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => bail!("type mismatch in eq"),
        }
    }
}

pub(crate) fn eval_const(l: &Line, w: usize) -> Result<Bv> {
    match l.op {
        Op::Zero => Ok(Bv::zero(w)),
        Op::One => Ok(Bv::one(w)),
        Op::Ones => Ok(Bv::ones(w)),
        Op::Const => {
            let raw = l.nums.first().ok_or_else(|| anyhow!("missing const"))?;
            let s = raw.as_bytes();
            Ok(Bv((0..w)
                .map(|i| s.len() > i && s[s.len() - 1 - i] == b'1')
                .collect()))
        }
        Op::Consth => {
            let raw = l.nums.first().ok_or_else(|| anyhow!("missing consth"))?;
            let mut b = Vec::new();
            for ch in raw.chars().rev() {
                let d = ch
                    .to_digit(16)
                    .ok_or_else(|| anyhow!("bad hex constant `{raw}`"))?;
                b.extend((0..4).map(|i| (d >> i) & 1 == 1));
            }
            b.resize(w, false);
            Ok(Bv(b))
        }
        Op::Constd => {
            let raw = l.nums.first().ok_or_else(|| anyhow!("missing constd"))?;
            let (neg, digits) = match raw.strip_prefix('-') {
                Some(d) => (true, d),
                None => (false, raw.as_str()),
            };
            let mut m = vec![false; w];
            for ch in digits.chars() {
                let mut carry = ch
                    .to_digit(10)
                    .ok_or_else(|| anyhow!("bad decimal constant `{raw}`"))?
                    as u64;
                for b in m.iter_mut() {
                    let v = *b as u64 * 10 + carry;
                    *b = v & 1 == 1;
                    carry = v >> 1;
                }
            }
            let bv = Bv(m);
            Ok(if neg { bv.neg() } else { bv })
        }
        _ => bail!("not a constant op"),
    }
}

pub(crate) fn has_bv_key(map: &HashMap<String, bool>, name: &str, width: usize) -> bool {
    if width == 1 {
        map.contains_key(name) || map.contains_key(&format!("{name}[0]"))
    } else {
        (0..width).any(|i| map.contains_key(&format!("{name}[{i}]")))
    }
}

pub(crate) fn lookup_bv(map: &HashMap<String, bool>, name: &str, width: usize) -> Bv {
    if width == 1 {
        let b = map
            .get(name)
            .or_else(|| map.get(&format!("{name}[0]")))
            .copied()
            .unwrap_or(false);
        return Bv(vec![b]);
    }
    let bits = (0..width)
        .map(|i| map.get(&format!("{name}[{i}]")).copied().unwrap_or(false))
        .collect();
    Bv(bits)
}

pub(crate) fn lookup_array_init(
    init_map: &HashMap<String, bool>,
    name: &str,
    idx_w: usize,
    elem_w: usize,
) -> ArrVal {
    let mut arr = ArrVal::new(elem_w);
    let prefix = format!("{name}@");
    let mut addrs: HashMap<&str, Vec<(usize, bool)>> = HashMap::new();
    for (k, &v) in init_map {
        let Some(rest) = k.strip_prefix(&prefix) else {
            continue;
        };
        let (addr_str, bit_idx) = split_index(rest);
        if addr_str.len() == idx_w && addr_str.bytes().all(|b| b == b'0' || b == b'1') {
            addrs.entry(addr_str).or_default().push((bit_idx, v));
        }
    }
    for (addr_msb, bits) in addrs {
        let addr_bv = Bv(addr_msb.bytes().rev().map(|b| b == b'1').collect());
        let mut val_bits = vec![false; elem_w];
        for (bit_idx, v) in bits {
            if bit_idx < elem_w {
                val_bits[bit_idx] = v;
            }
        }
        arr.entries.insert(addr_bv, Bv(val_bits));
    }
    arr
}
