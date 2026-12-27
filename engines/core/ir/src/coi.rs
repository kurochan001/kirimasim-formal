//! Exact backward Cone-of-Influence (COI) pruning and topological `1..=K`
//! renumbering for word-level Btor2 [`Model`]s.
//!
//! # Soundness contract
//!
//! Roots include **every** `Bad`, `Justice`, `Constraint`, and `Fair` line in
//! the model. Whenever any `State` node is reached, **all** of its `Init` and
//! `Next` update lines are pulled into the backward fixed-point closure so no
//! state dependency, environment constraint, or fairness condition can ever be
//! dropped. `Output` nodes (trace aliases) are excluded from the solver COI;
//! callers that need full-design trace signals retain the unpruned model.

use crate::{Entry, Line, Model, Op, Sort};
use std::collections::{HashMap, HashSet};

/// Prune `model` to the exact backward COI of its `Bad`, `Justice`,
/// `Constraint`, and `Fair` roots (see [`prune_coi`]), and additionally retain
/// any `Output` trace alias whose backward cone introduces **zero** new `State`
/// nodes.
///
/// Used for liveness (`Justice`) trace models so liveness-to-safety (`l2s`)
/// loop closure compares the exact same state set as the solver model while
/// preserving combinational trace nets over those states.
pub fn prune_coi_with_comb_outputs(model: &Model) -> Model {
    let (mut reached, mut sort_todo) = compute_coi_reached(model);

    // Memoize whether a node's backward cone stays free of non-COI states.
    let mut comb_ok: HashMap<u32, bool> = HashMap::new();
    fn check_no_extra_state(
        model: &Model,
        id: u32,
        reached: &HashSet<u32>,
        memo: &mut HashMap<u32, bool>,
    ) -> bool {
        if reached.contains(&id) {
            return true;
        }
        if let Some(&ok) = memo.get(&id) {
            return ok;
        }
        let Some(l) = model.line(id) else {
            return false;
        };
        if matches!(l.op, Op::State | Op::Init | Op::Next) {
            memo.insert(id, false);
            return false;
        }
        // Prevent cycles (shouldn't exist in valid Btor2, but stay safe).
        memo.insert(id, false);
        let ok = l
            .args
            .iter()
            .all(|&a| check_no_extra_state(model, a.unsigned_abs() as u32, reached, memo));
        memo.insert(id, ok);
        ok
    }

    let mut extra_todo: Vec<u32> = Vec::new();
    for l in model.with_op(Op::Output) {
        if l.args
            .iter()
            .all(|&a| check_no_extra_state(model, a.unsigned_abs() as u32, &reached, &mut comb_ok))
        {
            extra_todo.push(l.id);
        }
    }
    while let Some(id) = extra_todo.pop() {
        if !reached.insert(id) {
            continue;
        }
        let Some(l) = model.line(id) else { continue };
        if let Some(sid) = l.sort {
            sort_todo.push(sid);
        }
        for &a in &l.args {
            let aid = a.unsigned_abs() as u32;
            if !reached.contains(&aid) {
                extra_todo.push(aid);
            }
        }
    }
    while let Some(sid) = sort_todo.pop() {
        if !reached.insert(sid) {
            continue;
        }
        if let Some(Sort::Array { index, element }) = model.sort(sid) {
            sort_todo.push(index);
            sort_todo.push(element);
        }
    }

    rebuild_renumbered(model, &reached)
}

fn compute_coi_reached(model: &Model) -> (HashSet<u32>, Vec<u32>) {
    let mut state_updates: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut todo: Vec<u32> = Vec::new();
    for l in model.lines() {
        match l.op {
            Op::Init | Op::Next => {
                if let Some(&st) = l.args.first() {
                    state_updates
                        .entry(st.unsigned_abs() as u32)
                        .or_default()
                        .push(l.id);
                }
            }
            Op::Bad | Op::Justice | Op::Constraint | Op::Fair => {
                todo.push(l.id);
            }
            _ => {}
        }
    }

    let mut reached: HashSet<u32> = HashSet::new();
    let mut sort_todo: Vec<u32> = Vec::new();
    while let Some(id) = todo.pop() {
        if !reached.insert(id) {
            continue;
        }
        let Some(l) = model.line(id) else { continue };
        if let Some(sid) = l.sort {
            sort_todo.push(sid);
        }
        for &a in &l.args {
            let aid = a.unsigned_abs() as u32;
            if !reached.contains(&aid) {
                todo.push(aid);
            }
        }
        if l.op == Op::State {
            if let Some(upds) = state_updates.get(&id) {
                for &uid in upds {
                    if !reached.contains(&uid) {
                        todo.push(uid);
                    }
                }
            }
        }
    }
    (reached, sort_todo)
}

fn rebuild_renumbered(model: &Model, reached: &HashSet<u32>) -> Model {
    let mut remap: HashMap<u32, u32> = HashMap::with_capacity(reached.len());
    let mut out = Model::default();

    let map_signed = |a: i64, remap: &HashMap<u32, u32>| -> i64 {
        let m = remap.get(&(a.unsigned_abs() as u32)).copied().unwrap_or(0) as i64;
        if a < 0 {
            -m
        } else {
            m
        }
    };

    for entry in model.entries() {
        match entry {
            Entry::Sort { id, sort, symbol } if reached.contains(id) => {
                let nid = (remap.len() as u32) + 1;
                remap.insert(*id, nid);
                let new_sort = match *sort {
                    Sort::BitVec(w) => Sort::BitVec(w),
                    Sort::Array { index, element } => Sort::Array {
                        index: remap.get(&index).copied().unwrap_or(0),
                        element: remap.get(&element).copied().unwrap_or(0),
                    },
                };
                out.push_sort(nid, new_sort, symbol.clone());
            }
            Entry::Line(l) if reached.contains(&l.id) => {
                let nid = (remap.len() as u32) + 1;
                remap.insert(l.id, nid);
                let sort = l.sort.map(|sid| remap.get(&sid).copied().unwrap_or(0));
                let args = l.args.iter().map(|&a| map_signed(a, &remap)).collect();
                out.push_line(Line {
                    id: nid,
                    op: l.op,
                    sort,
                    args,
                    nums: l.nums.clone(),
                    symbol: l.symbol.clone(),
                });
            }
            _ => {}
        }
    }

    out
}

/// Prune `model` to the exact backward Cone-of-Influence of its `Bad`,
/// `Justice`, `Constraint`, and `Fair` roots, excluding `Output` lines, and
/// renumber all surviving sorts and lines `1..=K` in topological file order.
pub fn prune_coi(model: &Model) -> Model {
    let (mut reached, mut sort_todo) = compute_coi_reached(model);
    while let Some(sid) = sort_todo.pop() {
        if !reached.insert(sid) {
            continue;
        }
        if let Some(Sort::Array { index, element }) = model.sort(sid) {
            sort_todo.push(index);
            sort_todo.push(element);
        }
    }
    rebuild_renumbered(model, &reached)
}

/// Isolate a single named `Bad` or `Justice` target `keep` from `model`
/// (dropping unrelated targets, dropping `Fair` lines for safety `Bad` targets,
/// and dropping named `Constraint`/`Fair` lines in `drop_assumptions`), then
/// prune to its exact backward COI via [`prune_coi`].
///
/// Returns `None` if `model` has no `Bad` or `Justice` target named `keep`.
pub fn isolate_target_and_prune(
    model: &Model,
    keep: &str,
    drop_assumptions: &[String],
) -> Option<Model> {
    let mut found = false;
    let mut liveness = false;
    for l in model.lines() {
        if matches!(l.op, Op::Bad | Op::Justice) && l.symbol.as_deref() == Some(keep) {
            found = true;
            if l.op == Op::Justice {
                liveness = true;
            }
        }
    }
    if !found {
        return None;
    }

    let mut filtered = Model::default();
    for entry in model.entries() {
        match entry {
            Entry::Sort { id, sort, symbol } => {
                filtered.push_sort(*id, *sort, symbol.clone());
            }
            Entry::Line(l) => {
                let keep_line = match l.op {
                    Op::Bad | Op::Justice => l.symbol.as_deref() == Some(keep),
                    Op::Fair => {
                        liveness
                            && l.symbol
                                .as_deref()
                                .is_none_or(|sym| !drop_assumptions.iter().any(|d| d == sym))
                    }
                    Op::Constraint => l
                        .symbol
                        .as_deref()
                        .is_none_or(|sym| !drop_assumptions.iter().any(|d| d == sym)),
                    _ => true,
                };
                if keep_line {
                    filtered.push_line(l.clone());
                }
            }
        }
    }
    Some(prune_coi(&filtered))
}

/// Isolate a set of named safety `Bad` targets `keep` from `model` (dropping
/// unrelated `Bad` lines, all `Justice` and `Fair` lines, and named `Constraint`
/// lines in `drop_assumptions`), prune to the union backward COI via [`prune_coi`],
/// and return `(pruned_model, ordered_kept_bad_symbols)` aligned 1-to-1 with
/// `Op::Bad` lines (and thus `Aig::bads`) in `pruned_model`.
///
/// Returns `None` if no `Op::Bad` line in `model` matches any symbol in `keep`.
pub fn isolate_targets_and_prune(
    model: &Model,
    keep: &[&str],
    drop_assumptions: &[String],
) -> Option<(Model, Vec<String>)> {
    if keep.is_empty() {
        return None;
    }
    let keep_set: HashSet<&str> = keep.iter().copied().collect();
    let drop_set: HashSet<&str> = drop_assumptions.iter().map(String::as_str).collect();
    let mut kept_syms: Vec<String> = Vec::new();
    let mut filtered = Model::default();

    for entry in model.entries() {
        match entry {
            Entry::Sort { id, sort, symbol } => {
                filtered.push_sort(*id, *sort, symbol.clone());
            }
            Entry::Line(l) => {
                let keep_line = match l.op {
                    Op::Bad => {
                        if let Some(sym) = l.symbol.as_deref().filter(|s| keep_set.contains(*s)) {
                            kept_syms.push(sym.to_string());
                            true
                        } else {
                            false
                        }
                    }
                    Op::Justice | Op::Fair => false,
                    Op::Constraint => l.symbol.as_deref().is_none_or(|sym| !drop_set.contains(sym)),
                    _ => true,
                };
                if keep_line {
                    filtered.push_line(l.clone());
                }
            }
        }
    }
    if kept_syms.is_empty() {
        return None;
    }
    Some((prune_coi(&filtered), kept_syms))
}

/// Collect all `Op::State` node IDs in the backward COI of the named `Op::Bad`
/// target `keep` (following every reached `Op::State` through its `Op::Init` and
/// `Op::Next` definitions, excluding global `Op::Constraint` cones so Jaccard
/// overlap reflects functional target sharing).
pub fn bad_state_cone(model: &Model, keep: &str) -> HashSet<u32> {
    let mut state_updates: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut todo: Vec<u32> = Vec::new();
    for l in model.lines() {
        match l.op {
            Op::Init | Op::Next => {
                if let Some(&st) = l.args.first() {
                    state_updates
                        .entry(st.unsigned_abs() as u32)
                        .or_default()
                        .push(l.id);
                }
            }
            Op::Bad if l.symbol.as_deref() == Some(keep) => {
                todo.push(l.id);
            }
            _ => {}
        }
    }

    let mut visited: HashSet<u32> = HashSet::new();
    let mut states: HashSet<u32> = HashSet::new();
    while let Some(id) = todo.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(l) = model.line(id) else { continue };
        for &a in &l.args {
            let aid = a.unsigned_abs() as u32;
            if !visited.contains(&aid) {
                todo.push(aid);
            }
        }
        if l.op == Op::State {
            states.insert(id);
            if let Some(upds) = state_updates.get(&id) {
                for &uid in upds {
                    if !visited.contains(&uid) {
                        todo.push(uid);
                    }
                }
            }
        }
    }
    states
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parse, print, Features};

    #[test]
    fn prune_coi_eliminates_huge_dead_array_and_outputs_while_preserving_target() {
        // Model with a huge dead 8 x 2197-bit array state + dead 256-bit state + trace output,
        // alongside a tiny 3-bit live counter checked by `bad`.
        let btor = "\
1 sort bitvec 3
2 sort bitvec 2197
3 sort array 1 2
4 sort bitvec 1
5 sort bitvec 256
6 state 3 dead_sram
7 input 1 wr_addr
8 input 2 wr_data
9 write 3 6 7 8
10 next 3 6 9
11 state 5 dead_wide_reg
12 input 5 dead_in
13 next 5 11 12
14 output 11 dead_wide_out
15 zero 1
16 one 1
17 state 1 cnt
18 init 1 17 15
19 add 1 17 16
20 next 1 17 19
21 constd 1 7
22 eq 4 17 21
23 bad 22 p_cnt
24 output 17 trace_cnt
";
        let full = parse(btor).unwrap();
        let full_feat = Features::of(&full);
        assert_eq!(full_feat.array_states, 1);
        assert!(full_feat.state_bits >= 256 + 3);

        let pruned = prune_coi(&full);
        let pruned_text = print(&pruned);
        let reparsed = parse(&pruned_text).unwrap();
        assert_eq!(pruned, reparsed);

        let pruned_feat = Features::of(&pruned);
        assert_eq!(pruned_feat.array_states, 0);
        assert_eq!(pruned_feat.state_bits, 3);
        assert_eq!(pruned_feat.states, 1);
        assert_eq!(pruned_feat.bad, 1);
        assert_eq!(pruned.with_op(Op::Output).count(), 0);
        assert!(pruned
            .with_op(Op::State)
            .all(|l| l.symbol.as_deref() == Some("cnt")));
    }

    #[test]
    fn prune_coi_preserves_transitive_state_chains_constraints_and_fair_justice() {
        let btor = "\
1 sort bitvec 1
2 sort bitvec 4
3 zero 1
4 one 1
5 state 1 s_dead
6 next 1 5 -5
7 state 1 s_c2
8 init 1 7 3
9 next 1 7 7
10 state 1 s_c1
11 init 1 10 3
12 and 1 10 7
13 next 1 10 12
14 state 1 s_fair
15 init 1 14 4
16 next 1 14 -14
17 constraint -10
18 fair 14
19 justice 1 14 live_p
";
        let m = parse(btor).unwrap();
        let pruned = prune_coi(&m);
        let reparsed = parse(&print(&pruned)).unwrap();
        assert_eq!(pruned, reparsed);

        let state_syms: Vec<&str> = pruned
            .with_op(Op::State)
            .filter_map(|l| l.symbol.as_deref())
            .collect();
        assert_eq!(state_syms, vec!["s_c2", "s_c1", "s_fair"]);
        assert_eq!(pruned.with_op(Op::Constraint).count(), 1);
        assert_eq!(pruned.with_op(Op::Fair).count(), 1);
        assert_eq!(pruned.with_op(Op::Justice).count(), 1);
    }

    #[test]
    fn isolate_target_and_prune_keeps_only_target_cone_and_drops_self_helpers() {
        let btor = "\
1 sort bitvec 1
2 zero 1
3 state 1 a
4 init 1 3 2
5 next 1 3 -3
6 state 1 b
7 init 1 6 2
8 next 1 6 -6
9 constraint -3 helper_a
10 constraint -6 other_env
11 bad 3 p_a
12 bad 6 p_b
";
        let m = parse(btor).unwrap();
        let iso = isolate_target_and_prune(&m, "p_a", &["helper_a".to_string()]).unwrap();
        let bad_syms: Vec<&str> = iso
            .with_op(Op::Bad)
            .filter_map(|l| l.symbol.as_deref())
            .collect();
        assert_eq!(bad_syms, vec!["p_a"]);
        let constr_syms: Vec<&str> = iso
            .with_op(Op::Constraint)
            .filter_map(|l| l.symbol.as_deref())
            .collect();
        assert_eq!(constr_syms, vec!["other_env"]);
        assert!(isolate_target_and_prune(&m, "missing", &[]).is_none());
    }

    #[test]
    fn isolate_targets_and_bad_state_cone_cluster_and_order_bads() {
        let btor = "\
1 sort bitvec 1
2 zero 1
3 state 1 s_a
4 init 1 3 2
5 next 1 3 -3
6 state 1 s_b
7 init 1 6 2
8 next 1 6 -6
9 state 1 s_dead
10 init 1 9 2
11 next 1 9 -9
12 and 1 3 6
13 constraint -9 env_c
14 fair 3 f_live
15 bad 3 p_a
16 bad 12 p_ab
17 bad 6 p_b
18 justice 1 3 p_live
";
        let m = parse(btor).unwrap();
        let cone_a = bad_state_cone(&m, "p_a");
        let cone_ab = bad_state_cone(&m, "p_ab");
        let cone_b = bad_state_cone(&m, "p_b");
        assert_eq!(cone_a, HashSet::from([3]));
        assert_eq!(cone_b, HashSet::from([6]));
        assert_eq!(cone_ab, HashSet::from([3, 6]));
        assert!(!cone_a.contains(&9), "global constraint state excluded from bad_state_cone");

        let (pruned, syms) =
            isolate_targets_and_prune(&m, &["p_b", "p_a"], &["env_c".to_string()]).unwrap();
        // Order follows file order of `Op::Bad`, aligned 1-to-1 with `Aig::bads`.
        assert_eq!(syms, vec!["p_a", "p_b"]);
        assert_eq!(pruned.with_op(Op::Bad).count(), 2);
        assert_eq!(pruned.with_op(Op::Justice).count(), 0);
        assert_eq!(pruned.with_op(Op::Fair).count(), 0);
        assert_eq!(pruned.with_op(Op::Constraint).count(), 0);
        assert!(pruned
            .with_op(Op::State)
            .all(|l| l.symbol.as_deref() != Some("s_dead")));
        assert!(isolate_targets_and_prune(&m, &["p_live"], &[]).is_none());
    }
}
