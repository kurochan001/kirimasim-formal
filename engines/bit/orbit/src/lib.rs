//! `informal-orbit`: Symmetry-quotiented / orbit-projecting IC3 (RFC-001).

pub mod automorphism;
pub mod orbit;
pub mod solver;

pub use automorphism::{
    discover_indexed_candidates, verify_automorphism, AigPermutation, AutomorphismAudit,
};
pub use orbit::OrbitProjector;
pub use solver::{solve_orbit, OrbitConfig, OrbitOutcome, OrbitStats};
