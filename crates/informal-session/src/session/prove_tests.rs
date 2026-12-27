use super::*;
use crate::progress::{ProveProgress, ProveSink};
use crate::stats::ProofStats;
use informal_engine::portfolio::RunOutcome;
use std::path::PathBuf;
use std::sync::Mutex;

#[derive(Default)]
struct CaptureSink {
    events: Mutex<Vec<ProveProgress>>,
}

impl ProveSink for CaptureSink {
    fn progress(&self, p: &ProveProgress) {
        self.events.lock().unwrap().push(p.clone());
    }
}

fn make_session_with_props(names: &[&str]) -> Session {
    let mut s = Session::new(Vec::new(), PathBuf::from("/tmp/informal_prove_test"));
    for &name in names {
        s.add_property(Kind::Assert, Some(name.to_string()), "1'b1")
            .unwrap();
        let p = s.props.last_mut().unwrap();
        p.engines.push(EngineRun {
            engine: "stale-bmc".to_string(),
            outcome: RunOutcome::Won,
            ms: 42,
            depth: Some(7),
        });
        p.stats = Some(ProofStats::default());
        p.certificate = Some(informal_engine::Certificate::Trace {
            init: String::new(),
            inputs: Vec::new(),
        });
    }
    s
}

#[test]
fn mark_stopped_notifies_tracker_and_clears_state() {
    let mut s = make_session_with_props(&["p0", "p1"]);
    let sink = Arc::new(CaptureSink::default());
    let tracker = Tracker::start(
        sink.clone(),
        [("p0".to_string(), "assert"), ("p1".to_string(), "assert")],
    );

    s.mark_stopped(&[0, 1], Some(&tracker), 0);

    for p in s.props.iter().take(2) {
        assert_eq!(
            p.status,
            Status::Undetermined {
                reason: "stopped".to_string()
            }
        );
        assert!(p.engines.is_empty());
        assert!(p.stats.is_none());
        assert!(p.certificate.is_none());
    }
    let events = sink.events.lock().unwrap();
    let last = events.last().unwrap();
    assert_eq!(last.done, 2);
    for p in &last.props {
        assert_eq!(p.status, "undetermined");
        assert_eq!(p.reason.as_deref(), Some("stopped"));
        assert!(p.engines.is_empty());
    }
}

#[test]
fn mark_total_timeout_clears_stale_engines_and_stats() {
    let mut s = make_session_with_props(&["p0", "p1"]);
    let sink = Arc::new(CaptureSink::default());
    let tracker = Tracker::start(
        sink.clone(),
        [("p0".to_string(), "assert"), ("p1".to_string(), "assert")],
    );

    s.mark_total_timeout(&[1], Some(&tracker), 1);

    assert_eq!(
        s.props[1].status,
        Status::Undetermined {
            reason: "total time limit".to_string()
        }
    );
    assert!(s.props[1].engines.is_empty());
    assert!(s.props[1].stats.is_none());
    assert!(s.props[1].certificate.is_none());
    let events = sink.events.lock().unwrap();
    let last = events.last().unwrap();
    assert_eq!(last.done, 1);
    assert_eq!(last.props[1].status, "undetermined");
    assert_eq!(last.props[1].reason.as_deref(), Some("total time limit"));
    assert!(last.props[1].engines.is_empty());
}
