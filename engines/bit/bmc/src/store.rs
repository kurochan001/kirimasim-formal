//! An invariant store shared by the properties of one design (H15 in
//! docs/ic3-research.md).
//!
//! Many models are one design with different properties: every
//! cv32e40x-pNNN file of HWMCC'24 is the same AIG with another bad output,
//! and an FPV run has hundreds of asserts over one design. An invariant
//! certified for one property holds in every reachable state of the
//! design, so a sibling may assume the part of it that is inductive on
//! its own cone.
//!
//! With `INFORMAL_INV_STORE=<dir>` set, every certified invariant is
//! added to `<dir>/<design hash>.inv` as clauses over the latch indices
//! of the model as loaded, and IC3 imports what is there before it
//! starts. Nothing read from the store is trusted: the importer keeps
//! only what Houdini proves on the new model, and the final certificate
//! checks the whole invariant again.

use informal_aig::{var, Aig, Init, Node};
use informal_engine::{CanonicalClause, LatchKey};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::Mutex;

/// A clause over the loaded model's latches: (latch index, negated).
pub type IdxClause = Vec<(u32, bool)>;

/// At most this many clauses are kept per design.
const MAX_CLAUSES: usize = 200_000;

static WRITE: Mutex<()> = Mutex::new(());

/// The store directory, when the store is on.
pub fn dir() -> Option<PathBuf> {
    std::env::var_os("INFORMAL_INV_STORE")
        .filter(|d| !d.is_empty())
        .map(PathBuf::from)
}

/// A hash of the design: its latches (with inits), its constraints, and
/// the logic their next-state functions and the constraints depend on.
/// The logic that only a bad output depends on is left out, so two
/// properties of one design get the same value. (Leaving out just the
/// bad literal is not enough: in HWMCC'24's cv32e40x family every file
/// has the same bad literal and differs in the few AND gates under it.)
pub fn design_hash(g: &Aig) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    let mut add = |x: u64| {
        h ^= x;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
        h ^= h >> 29;
    };
    // The cone of the transition relation and the constraints.
    let mut need = vec![false; g.nodes.len()];
    let mut stack: Vec<u32> = g.constraints.iter().map(|&c| var(c)).collect();
    for l in &g.latches {
        stack.push(var(l.next));
        if let Init::Expr(e) = l.init {
            stack.push(var(e));
        }
    }
    while let Some(v) = stack.pop() {
        if std::mem::replace(&mut need[v as usize], true) {
            continue;
        }
        if let Node::And(a, b) = g.nodes[v as usize] {
            stack.push(var(a));
            stack.push(var(b));
        }
    }
    add(g.inputs.len() as u64);
    add(g.latches.len() as u64);
    for (v, n) in g.nodes.iter().enumerate() {
        if !need[v] {
            continue;
        }
        add(v as u64);
        match *n {
            Node::Const => add(1),
            Node::Input => add(2),
            Node::Latch => add(3),
            Node::And(a, b) => {
                add(4);
                add(a as u64);
                add(b as u64);
            }
        }
    }
    for l in &g.latches {
        add(l.lit as u64);
        add(l.next as u64);
        match l.init {
            Init::Zero => add(10),
            Init::One => add(11),
            Init::Free => add(12),
            Init::Expr(e) => {
                add(13);
                add(e as u64);
            }
        }
        if let Some(name) = g.names.get(&var(l.lit)) {
            add(14);
            add(name.len() as u64);
            for b in name.bytes() {
                add(b as u64);
            }
        }
    }
    add(g.constraints.len() as u64);
    for &c in &g.constraints {
        add(c as u64);
    }
    h
}

/// A hash of the specific property on top of [`design_hash`]: mixes in
/// `g.bads` and the combinational cone feeding them so sibling properties of
/// the same design get identical [`design_hash`] values but distinct
/// `property_hash` values.
pub fn property_hash(g: &Aig) -> u64 {
    let mut h = design_hash(g) ^ 0x9e37_79b9_7f4a_7c15u64;
    let mut add = |x: u64| {
        h ^= x;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
        h ^= h >> 29;
    };
    let mut need = vec![false; g.nodes.len()];
    let mut stack: Vec<u32> = g.bads.iter().map(|&b| var(b)).collect();
    while let Some(v) = stack.pop() {
        if std::mem::replace(&mut need[v as usize], true) {
            continue;
        }
        if let Node::And(a, b) = g.nodes[v as usize] {
            stack.push(var(a));
            stack.push(var(b));
        }
    }
    add(g.bads.len() as u64);
    for &b in &g.bads {
        add(b as u64);
    }
    for (v, n) in g.nodes.iter().enumerate() {
        if !need[v] {
            continue;
        }
        add(v as u64);
        match *n {
            Node::Const => add(1),
            Node::Input => add(2),
            Node::Latch => add(3),
            Node::And(a, b) => {
                add(4);
                add(a as u64);
                add(b as u64);
            }
        }
    }
    h
}

fn path(dir: &std::path::Path, hash: u64) -> PathBuf {
    dir.join(format!("{hash:016x}.inv"))
}

fn parse_lit(tok: &str) -> Option<(LatchKey, bool)> {
    if let Some(rest) = tok.strip_prefix("!s:") {
        let (name, bit_str) = rest.rsplit_once(':')?;
        let bit = bit_str.parse::<u32>().ok()?;
        return (!name.is_empty()).then(|| (LatchKey::symbol(name, bit), true));
    }
    if let Some(rest) = tok.strip_prefix("s:") {
        let (name, bit_str) = rest.rsplit_once(':')?;
        let bit = bit_str.parse::<u32>().ok()?;
        return (!name.is_empty()).then(|| (LatchKey::symbol(name, bit), false));
    }
    let x: i64 = tok.parse().ok()?;
    (x != 0).then(|| (LatchKey::index((x.unsigned_abs() - 1) as u32), x < 0))
}

fn format_lit(key: &LatchKey, negated: bool) -> String {
    match key {
        LatchKey::Symbol(name, bit) => {
            if negated {
                format!("!s:{name}:{bit}")
            } else {
                format!("s:{name}:{bit}")
            }
        }
        LatchKey::Index(i) => {
            let x = *i as i64 + 1;
            if negated {
                (-x).to_string()
            } else {
                x.to_string()
            }
        }
    }
}

fn parse_canonical(text: &str) -> BTreeSet<CanonicalClause> {
    text.lines()
        .filter_map(|line| {
            let mut c: CanonicalClause = line
                .split_whitespace()
                .map(parse_lit)
                .collect::<Option<_>>()?;
            c.sort_unstable();
            c.dedup();
            (!c.is_empty()).then_some(c)
        })
        .collect()
}

#[cfg(test)]
fn parse(text: &str) -> BTreeSet<IdxClause> {
    parse_canonical(text)
        .into_iter()
        .filter_map(|c| {
            c.into_iter()
                .map(|(k, n)| match k {
                    LatchKey::Index(i) => Some((i, n)),
                    LatchKey::Symbol(_, _) => None,
                })
                .collect()
        })
        .collect()
}

/// The clauses stored for the design (empty when there are none).
pub fn load(hash: u64) -> Vec<IdxClause> {
    load_canonical(hash)
        .into_iter()
        .filter_map(|c| {
            c.into_iter()
                .map(|(k, n)| match k {
                    LatchKey::Index(i) => Some((i, n)),
                    LatchKey::Symbol(_, _) => None,
                })
                .collect()
        })
        .collect()
}

/// Load symbol- or index-keyed canonical clauses stored for `hash`.
pub fn load_canonical(hash: u64) -> Vec<CanonicalClause> {
    let Some(dir) = dir() else {
        return Vec::new();
    };
    std::fs::read_to_string(path(&dir, hash))
        .map(|t| parse_canonical(&t).into_iter().collect())
        .unwrap_or_default()
}

/// Add `clauses` to the design's file (a union with what is there),
/// written to a temporary file and renamed so a reader never sees half
/// of it. Returns how many clauses the file holds afterwards.
pub fn save(hash: u64, clauses: &[IdxClause]) -> std::io::Result<usize> {
    let canonical: Vec<CanonicalClause> = clauses
        .iter()
        .map(|c| c.iter().map(|&(i, n)| (LatchKey::index(i), n)).collect())
        .collect();
    save_canonical(hash, &canonical)
}

/// Save canonical (symbol- or index-keyed) clauses to the design's store file.
pub fn save_canonical(hash: u64, clauses: &[CanonicalClause]) -> std::io::Result<usize> {
    let Some(dir) = dir() else {
        return Ok(0);
    };
    // INFORMAL_INV_STORE_READONLY: import only (for measurements, so that
    // one run's proofs do not help the next).
    if std::env::var_os("INFORMAL_INV_STORE_READONLY").is_some() {
        return Ok(0);
    }
    let _guard = WRITE.lock().unwrap_or_else(|p| p.into_inner());
    std::fs::create_dir_all(&dir)?;
    let file = path(&dir, hash);
    let mut all = std::fs::read_to_string(&file)
        .map(|t| parse_canonical(&t))
        .unwrap_or_default();
    for c in clauses {
        if all.len() >= MAX_CLAUSES {
            break;
        }
        let mut c = c.clone();
        c.sort_unstable();
        c.dedup();
        if !c.is_empty() {
            all.insert(c);
        }
    }
    let mut text = String::new();
    for c in &all {
        for (k, (key, n)) in c.iter().enumerate() {
            if k > 0 {
                text.push(' ');
            }
            text.push_str(&format_lit(key, *n));
        }
        text.push('\n');
    }
    let tmp = file.with_extension(format!("tmp{}", std::process::id()));
    std::fs::write(&tmp, text)?;
    std::fs::rename(&tmp, &file)?;
    Ok(all.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use informal_aig::neg;

    #[test]
    fn hash_ignores_the_property_and_sees_the_design() {
        let mut g = Aig::new();
        let a = g.latch(Init::Zero);
        let b = g.latch(Init::Zero);
        g.set_next(a, neg(a));
        g.set_next(b, a);
        let mut p1 = g.clone();
        p1.bads.push(a);
        let mut p2 = g.clone();
        p2.bads.push(b);
        assert_eq!(design_hash(&p1), design_hash(&p2));
        // A property with logic of its own (an AND only the bad output
        // uses) is still the same design.
        let mut p3 = g.clone();
        let both = p3.and(a, b);
        p3.bads.push(both);
        assert_eq!(design_hash(&p1), design_hash(&p3));
        let mut other = g.clone();
        other.set_next(b, neg(a));
        other.bads.push(a);
        assert_ne!(design_hash(&p1), design_hash(&other));
    }

    #[test]
    fn clauses_round_trip_through_the_text_format() {
        let text = "1 -3\n-2\n\n7 8 -9\n";
        let got: Vec<IdxClause> = parse(text).into_iter().collect();
        assert!(got.contains(&vec![(0, false), (2, true)]));
        assert!(got.contains(&vec![(1, true)]));
        assert!(got.contains(&vec![(6, false), (7, false), (8, true)]));
        assert_eq!(got.len(), 3);

        let sym_text = "s:top.cnt:0 !s:top.cnt:2\n!s:u_core.flag:0\n";
        let got_sym: Vec<CanonicalClause> = parse_canonical(sym_text).into_iter().collect();
        assert!(got_sym.contains(&vec![
            (LatchKey::symbol("top.cnt", 0), false),
            (LatchKey::symbol("top.cnt", 2), true),
        ]));
        assert!(got_sym.contains(&vec![(LatchKey::symbol("u_core.flag", 0), true)]));
    }
}
