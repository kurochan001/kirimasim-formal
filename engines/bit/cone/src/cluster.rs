//! Cone-of-Influence (COI) analysis and Jaccard clustering of multi-target AIGs.

use informal_aig::{var, Aig, Lit, Node};
use std::collections::{BTreeSet, HashMap, VecDeque};

/// One cluster of targets sharing high COI latch overlap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConeCluster {
    /// Indices into `Aig::bads`.
    pub targets: Vec<usize>,
    /// Union of latch indices reachable backward from `targets`.
    pub union_latches: BTreeSet<usize>,
}

/// Compute the set of latch indices (`0..g.latches.len()`) in the backward COI of `root`.
pub fn coi_latches(g: &Aig, root: Lit) -> BTreeSet<usize> {
    let latch_idx_of_var: HashMap<u32, usize> = g
        .latches
        .iter()
        .enumerate()
        .map(|(i, l)| (var(l.lit), i))
        .collect();

    let mut visited = vec![false; g.nodes.len()];
    let mut queue = VecDeque::new();
    let mut latches = BTreeSet::new();

    let enqueue = |lit: Lit, visited: &mut [bool], queue: &mut VecDeque<u32>| {
        let v = var(lit) as usize;
        if v < visited.len() && !visited[v] {
            visited[v] = true;
            queue.push_back(v as u32);
        }
    };

    enqueue(root, &mut visited, &mut queue);
    for &c in &g.constraints {
        enqueue(c, &mut visited, &mut queue);
    }

    while let Some(v) = queue.pop_front() {
        match g.nodes[v as usize] {
            Node::And(a, b) => {
                enqueue(a, &mut visited, &mut queue);
                enqueue(b, &mut visited, &mut queue);
            }
            Node::Latch => {
                if let Some(&idx) = latch_idx_of_var.get(&v) {
                    latches.insert(idx);
                    enqueue(g.latches[idx].next, &mut visited, &mut queue);
                    if let informal_aig::Init::Expr(e) = g.latches[idx].init {
                        enqueue(e, &mut visited, &mut queue);
                    }
                }
            }
            Node::Const | Node::Input => {}
        }
    }

    latches
}

/// Jaccard similarity `|A ∩ B| / |A ∪ B|` (returns `1.0` when both sets are empty).
pub fn jaccard(a: &BTreeSet<usize>, b: &BTreeSet<usize>) -> f64 {
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    let inter = a.intersection(b).count();
    let union = a.union(b).count();
    if union == 0 {
        1.0
    } else {
        inter as f64 / union as f64
    }
}

/// Partition `0..g.bads.len()` into COI clusters with Jaccard overlap `>= min_jaccard`
/// and at most `max_cluster_size` targets per cluster.
pub fn cluster_targets(g: &Aig, min_jaccard: f64, max_cluster_size: usize) -> Vec<ConeCluster> {
    let cap = max_cluster_size.max(1);
    let cones: Vec<BTreeSet<usize>> = g.bads.iter().map(|&b| coi_latches(g, b)).collect();
    let mut clusters: Vec<ConeCluster> = Vec::new();

    for (tid, cone) in cones.into_iter().enumerate() {
        let best = clusters
            .iter()
            .enumerate()
            .filter(|(_, c)| c.targets.len() < cap)
            .map(|(ci, c)| (ci, jaccard(&c.union_latches, &cone)))
            .filter(|(_, sim)| *sim >= min_jaccard)
            .max_by(|(_, a), (_, b)| a.total_cmp(b));

        if let Some((ci, _)) = best {
            clusters[ci].targets.push(tid);
            clusters[ci].union_latches.extend(cone);
        } else {
            clusters.push(ConeCluster {
                targets: vec![tid],
                union_latches: cone,
            });
        }
    }

    clusters
}
