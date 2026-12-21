//! `informal-kind`: bit-level $k$-induction (`KInduction`) and
//! IC3-strengthened $k$-induction (`KindIc3`) engines ([RFC-000]).

use informal_engine::Engine;
use std::sync::Arc;

pub use informal_bmc::kind::{KInduction, KindIc3};

/// Standalone $k$-induction engine family (`informal-kind`, `informal-kind-ic3`).
pub fn engines() -> Vec<Arc<dyn Engine>> {
    if informal_sat::Cadical::signature().is_none() {
        return Vec::new();
    }
    vec![
        Arc::new(KInduction { max_depth: None }),
        Arc::new(KindIc3 { ic3_share: 0.5 }),
    ]
}
