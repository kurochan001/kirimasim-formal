//! `informal_engine::Engine` adapter for `Orbit-IC3` (`orbit`).

use crate::solver::{solve_orbit, OrbitConfig};
use informal_bmc::{load_aig, result, unknown, FORMATS};
use informal_engine::{
    Capabilities, CheckRequest, Effort, Engine, EngineDomain, EngineKind, EngineResult, RunContext,
};
use std::sync::Arc;
use std::time::Instant;

/// Symmetry-quotiented / orbit-projecting IC3 engine (`orbit`).
pub struct OrbitEngine;

impl Engine for OrbitEngine {
    fn name(&self) -> &str {
        "orbit"
    }

    fn capabilities(&self) -> Capabilities {
        Capabilities {
            formats: FORMATS.to_vec(),
            proves: true,
            finds_bugs: true,
            liveness: false,
            domain: EngineDomain::BitLevel,
            kind: EngineKind::Ic3,
            min_effort: Effort::Standard,
            certifies: true,
            ..Default::default()
        }
    }

    fn check(&self, req: &CheckRequest, ctx: &RunContext) -> anyhow::Result<EngineResult> {
        let t0 = Instant::now();
        let g = match load_aig(&req.model) {
            Ok(g) => g,
            Err(e) => return Ok(result(self.name(), unknown(format!("{e:#}")), t0)),
        };
        let outcome = solve_orbit(&g, &OrbitConfig::default(), informal_sat::best, ctx);
        Ok(result(self.name(), outcome.verdict, t0))
    }
}

/// Standalone `Orbit-IC3` engine entry (`orbit`).
pub fn engines() -> Vec<Arc<dyn Engine>> {
    vec![Arc::new(OrbitEngine)]
}
