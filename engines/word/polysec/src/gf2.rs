//! Exact `GF(2)` affine-linear algebra reducer for CRC LFSRs, XOR trees, and
//! ECC parity/syndrome equivalence checking.

use std::collections::{BTreeSet, HashMap};

/// An affine-linear expression over `GF(2)`: `constant ^ XOR_{v in vars} x_v`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Gf2Expr {
    pub vars: BTreeSet<u32>,
    pub constant: bool,
}

impl Gf2Expr {
    pub fn zero() -> Self {
        Self {
            vars: BTreeSet::new(),
            constant: false,
        }
    }

    pub fn one() -> Self {
        Self {
            vars: BTreeSet::new(),
            constant: true,
        }
    }

    pub fn var(id: u32) -> Self {
        let mut vars = BTreeSet::new();
        vars.insert(id);
        Self {
            vars,
            constant: false,
        }
    }

    pub fn is_zero(&self) -> bool {
        !self.constant && self.vars.is_empty()
    }

    pub fn not(&self) -> Self {
        let mut out = self.clone();
        out.constant = !out.constant;
        out
    }

    pub fn xor(&self, other: &Gf2Expr) -> Self {
        let mut vars = self.vars.clone();
        for &v in &other.vars {
            if !vars.remove(&v) {
                vars.insert(v);
            }
        }
        Self {
            vars,
            constant: self.constant ^ other.constant,
        }
    }

    pub fn xnor(&self, other: &Gf2Expr) -> Self {
        self.xor(other).not()
    }

    pub fn eval(&self, env: &HashMap<u32, bool>) -> bool {
        let mut acc = self.constant;
        for &v in &self.vars {
            acc ^= env.get(&v).copied().unwrap_or(false);
        }
        acc
    }

    /// If `self != 0`, return a concrete boolean assignment making `self == true`.
    pub fn find_nonzero_witness(&self) -> Option<HashMap<u32, bool>> {
        if self.is_zero() {
            return None;
        }
        let mut env = HashMap::new();
        if !self.constant {
            // Pick the first variable and set it to 1; all others default to 0.
            let &v = self.vars.iter().next()?;
            env.insert(v, true);
        }
        Some(env)
    }
}

/// Compare two equal-width `GF(2)` bit-vectors (LSB first).
/// Returns `Ok(())` when every bit difference is identically zero, or
/// `Err((bit_idx, witness))` with an exact boolean input assignment violating bit `bit_idx`.
pub fn check_gf2_equiv(
    spec_bits: &[Gf2Expr],
    impl_bits: &[Gf2Expr],
) -> Result<(), (usize, HashMap<u32, bool>)> {
    assert_eq!(spec_bits.len(), impl_bits.len());
    for (idx, (s, i)) in spec_bits.iter().zip(impl_bits.iter()).enumerate() {
        let diff = s.xor(i);
        if let Some(witness) = diff.find_nonzero_witness() {
            return Err((idx, witness));
        }
    }
    Ok(())
}
