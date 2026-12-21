//! CTI hot-cut register ranking: aggregates latch frequency across recurring
//! IC3 CTI / blocked cubes and maps top registers to canonical RTL names.

use informal_aig::{is_neg, var, Aig, Lit};
use serde::Serialize;
use std::collections::HashMap;

/// A latch ranked by its frequency in recurring CTI / blocked cubes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct HotLatch {
    /// Positive AIG literal of the latch (`2 * var`).
    pub latch_lit: Lit,
    /// 0-based index in `Aig::latches`.
    pub latch_idx: usize,
    /// Canonical RTL signal name from `Aig::names` (or `latch_<idx>` fallback).
    pub signal_name: String,
    /// Total occurrences across all supplied CTI cubes.
    pub frequency: usize,
    /// Occurrences with positive polarity.
    pub polarity_pos: usize,
    /// Occurrences with negative polarity.
    pub polarity_neg: usize,
}

/// Rank the top `top_k` latches appearing most frequently across `cti_cubes`.
///
/// If `cti_cubes` is empty (e.g. cold-start before IC3 accumulates cubes),
/// falls back to selecting up to `top_k` latches in declaration order so
/// downstream helper synthesis still has a deterministic seed cut.
pub fn rank_hot_cut(g: &Aig, cti_cubes: &[Vec<Lit>], top_k: usize) -> Vec<HotLatch> {
    let mut var_to_idx: HashMap<u32, usize> = HashMap::with_capacity(g.latches.len());
    for (idx, latch) in g.latches.iter().enumerate() {
        var_to_idx.insert(var(latch.lit), idx);
    }

    let mut pos_counts = vec![0usize; g.latches.len()];
    let mut neg_counts = vec![0usize; g.latches.len()];

    for cube in cti_cubes {
        for &lit in cube {
            if let Some(&idx) = var_to_idx.get(&var(lit)) {
                if is_neg(lit) {
                    neg_counts[idx] += 1;
                } else {
                    pos_counts[idx] += 1;
                }
            }
        }
    }

    let mut ranked: Vec<HotLatch> = g
        .latches
        .iter()
        .enumerate()
        .map(|(idx, latch)| {
            let v = var(latch.lit);
            let signal_name = g
                .names
                .get(&v)
                .cloned()
                .unwrap_or_else(|| format!("latch_{idx}"));
            let polarity_pos = pos_counts[idx];
            let polarity_neg = neg_counts[idx];
            HotLatch {
                latch_lit: latch.lit,
                latch_idx: idx,
                signal_name,
                frequency: polarity_pos + polarity_neg,
                polarity_pos,
                polarity_neg,
            }
        })
        .collect();

    if !cti_cubes.is_empty() {
        ranked.retain(|h| h.frequency > 0);
    }

    ranked.sort_by(|a, b| {
        b.frequency
            .cmp(&a.frequency)
            .then_with(|| a.latch_idx.cmp(&b.latch_idx))
    });
    ranked.truncate(top_k);
    ranked
}
