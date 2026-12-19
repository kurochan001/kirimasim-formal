//! `informal-split` (`Split-IC3`): Coupled control-bit / datapath-word
//! co-proving IC3 with lazy relational predicate synthesis ([RFC-002]).

pub mod engine;
pub mod partition;
pub mod refine;
pub mod solver;

pub use engine::{engines, SplitEngine};

pub use partition::{
    build_control_abstraction, partition_model, AbstractModel, InterfacePred, PartitionConfig,
    ProvedAxiom, SplitPartition,
};
pub use refine::{
    check_concrete_cex, synthesize_interface_axioms, synthesize_word_invariants, WordInvariant,
};
pub use solver::{solve_split_ic3, SplitConfig, SplitReport, SplitResult};
