//! `informal-cone`: COI-clustered multi-property IC3 for bulk COV/UNR (RFC-007b).

pub mod cluster;
pub mod sim;
pub mod solver;

pub use cluster::{cluster_targets, coi_latches, jaccard, ConeCluster};
pub use sim::sim_sweep_cluster;
pub use solver::{solve_multi_target, ConeConfig, ConeOutcome, TargetResult, TargetStatus};
