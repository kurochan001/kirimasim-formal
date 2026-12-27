//! Integration tests for Stage B (shared-frame multi-property IC3/PDR) and
//! SVA lowering semantics (reset-cycle `$past(rst)` and `IsUnknownMode::SvaTwoStateKnown`).

use informal_engine::{Engine, LemmaHub};
use informal_fpv::compat::{Flavor, Shell};
use informal_fpv::progress::{ProveProgress, ProveSink};
use informal_fpv::session::{Clock, Orchestration};
use informal_fpv::{Session, Status};
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

struct LogSink(Mutex<Vec<String>>);

impl ProveSink for LogSink {
    fn progress(&self, _p: &ProveProgress) {}
    fn line(&self, text: &str, _err: bool) {
        self.0.lock().unwrap().push(text.to_string());
    }
}

fn temp_dir(tag: &str) -> PathBuf {
    static SEQ: AtomicUsize = AtomicUsize::new(0);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!(
        "informal-w3sb-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

fn bit_engines() -> Option<Vec<Arc<dyn Engine>>> {
    let e = informal_bmc::engines();
    if e.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return None;
    }
    Some(e)
}

#[test]
fn stage_b_shared_frame_multi_ic3_settles_cluster_normal_and_certified() {
    let Some(eng) = bit_engines() else { return };
    let dir = temp_dir("stage_b_cluster");
    let sv = dir.join("stage_b_dut.sv");
    // Shared COI cluster with 5 safety assertions:
    // - 4 inductive safe invariants over coupled state registers `(a, b, state_cnt)`
    // - 1 failing assertion that fires after 5 post-reset cycles (`state_cnt == 5`)
    // Restricting `engine_filter` to `["informal-ic3"]` exercises Stage B shared-frame
    // multi-property IC3 cleanly without Pass 0 BMC preempting the failing target.
    std::fs::write(
        &sv,
        r#"
module stage_b_dut (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       inc,
  output logic [3:0] state_cnt,
  output logic [3:0] shadow_cnt,
  output logic       parity
);
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      state_cnt  <= 4'd0;
      shadow_cnt <= 4'd0;
      parity     <= 1'b0;
    end else if (inc) begin
      state_cnt  <= (state_cnt == 4'd6) ? 4'd0 : (state_cnt + 4'd1);
      shadow_cnt <= (shadow_cnt == 4'd6) ? 4'd0 : (shadow_cnt + 4'd1);
      parity     <= (state_cnt == 4'd6) ? 1'b0 : ~parity;
    end
  end

  a_bound_state:  assert property (@(posedge clk) disable iff (!rst_n) state_cnt <= 4'd6);
  a_bound_shadow: assert property (@(posedge clk) disable iff (!rst_n) shadow_cnt <= 4'd6);
  a_lockstep:     assert property (@(posedge clk) disable iff (!rst_n) state_cnt == shadow_cnt);
  a_parity_lsb:   assert property (@(posedge clk) disable iff (!rst_n) parity == state_cnt[0]);
  a_hit_five:     assert property (@(posedge clk) disable iff (!rst_n) state_cnt != 4'd5);
endmodule
"#,
    )
    .unwrap();

    // 1. Direct shared-frame multi-IC3 check on the cluster model via `check_multi_ic3_model`.
    let req = informal_svlang::Request {
        files: vec![sv.clone()],
        top: Some("stage_b_dut".into()),
        clocks: vec![("clk".into(), 1, 0)],
        reset: Some("!rst_n".into()),
        ..Default::default()
    };
    let lowered = informal_svlang::lower(&req);
    assert!(lowered.ok, "lowering failed: {:?}", lowered.errors);
    let (engine_btor, _) = informal_svlang::split_trace(&lowered.btor2);
    let model = informal_ir::parse(engine_btor).unwrap();
    let bad_syms: Vec<String> = model
        .with_op(informal_ir::Op::Bad)
        .filter_map(|l| l.symbol.clone())
        .collect();
    assert_eq!(bad_syms.len(), 5);

    let hub = Arc::new(LemmaHub::new());
    let mut settled_map: HashMap<String, informal_bmc::MultiIc3Settled> = HashMap::new();
    let out = informal_bmc::check_multi_ic3_model(
        &model,
        Duration::from_secs(20),
        None,
        Some(hub),
        &mut |ev| {
            let idx = match &ev {
                informal_bmc::MultiIc3Settled::Safe { bad_idx, .. }
                | informal_bmc::MultiIc3Settled::Unsafe { bad_idx, .. } => *bad_idx,
            };
            settled_map.insert(bad_syms[idx].clone(), ev);
        },
    )
    .unwrap();
    assert!(
        out.surviving.is_empty(),
        "direct check_multi_ic3_model must settle all 5 targets, surviving: {:?}",
        out.surviving
    );
    for safe_suffix in ["a_bound_state", "a_bound_shadow", "a_lockstep", "a_parity_lsb"] {
        let (_, ev) = settled_map
            .iter()
            .find(|(k, _)| k.ends_with(safe_suffix))
            .unwrap();
        assert!(
            matches!(ev, informal_bmc::MultiIc3Settled::Safe { .. }),
            "{safe_suffix} should settle Safe, got {ev:?}"
        );
    }
    let (_, hit_ev) = settled_map
        .iter()
        .find(|(k, _)| k.ends_with("a_hit_five"))
        .unwrap();
    assert!(
        matches!(hit_ev, informal_bmc::MultiIc3Settled::Unsafe { depth: 6, .. }),
        "a_hit_five should settle Unsafe at depth 6, got {hit_ev:?}"
    );

    // 2. End-to-end Session::prove in both normal mode and certificate mode.
    for with_cert in [false, true] {
        let tag = if with_cert { "cert" } else { "normal" };
        let work = dir.join(format!("work_{tag}"));
        let cert_dir = dir.join(format!("certs_{tag}"));
        let mut sess = Session::new(eng.clone(), work);
        if with_cert {
            sess.certificates = Some(cert_dir.clone());
        }
        sess.design.files.push(sv.clone());
        sess.elaborate(Some("stage_b_dut".into())).unwrap();
        sess.clocks.push(Clock {
            signal: "clk".into(),
            edge: "posedge",
            factor: 1,
            phase: 0,
        });
        sess.reset = Some("!rst_n".into());
        sess.orchestration = Orchestration::On;
        sess.engine_filter = vec!["informal-ic3".into()];
        sess.time_limit = Duration::from_secs(20);
        sess.prove(&[]).unwrap();

        let find = |suffix: &str| {
            sess.props
                .iter()
                .find(|p| p.name.ends_with(suffix))
                .unwrap()
        };
        for safe_suffix in ["a_bound_state", "a_bound_shadow", "a_lockstep", "a_parity_lsb"] {
            assert!(
                matches!(find(safe_suffix).status, Status::Proven { .. }),
                "[{tag}] {safe_suffix} expected Proven, got {:?}",
                find(safe_suffix).status
            );
        }
        let hit = find("a_hit_five");
        assert!(
            matches!(hit.status, Status::Cex { depth: Some(6), .. }),
            "[{tag}] a_hit_five expected Cex depth 6, got {:?}",
            hit.status
        );
        assert!(hit.trace.is_some(), "[{tag}] a_hit_five must produce a VCD trace");
        if with_cert {
            assert!(cert_dir.exists(), "certificate directory must exist");
            let cert_files = std::fs::read_dir(&cert_dir)
                .unwrap()
                .filter_map(Result::ok)
                .count();
            assert!(
                cert_files >= 5,
                "expected at least 5 certificate files, found {cert_files}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn past_rst_reset_cycle_semantics_single_and_multiclock() {
    let Some(eng) = bit_engines() else { return };
    let dir = temp_dir("past_rst");

    // 1. Single-clock: `cfg` loads on reset and remains constant afterward.
    //    `!$past(rst) |-> $stable(cfg)` must be Proven (no false depth-1 CEX!).
    let sv_single = dir.join("past_rst_single.sv");
    std::fs::write(
        &sv_single,
        r#"
module past_rst_single (
  input  logic       clk,
  input  logic       rst,
  input  logic [7:0] init_val,
  input  logic       bad_mut,
  output logic [7:0] cfg,
  output logic [7:0] mut_cfg
);
  always_ff @(posedge clk) begin
    if (rst) begin
      cfg     <= init_val;
      mut_cfg <= init_val;
    end else begin
      cfg     <= cfg;
      mut_cfg <= bad_mut ? (mut_cfg + 8'd1) : mut_cfg;
    end
  end

  a_cfg_stable: assert property (@(posedge clk) disable iff (rst) !$past(rst) |-> $stable(cfg));
  a_mut_cex:    assert property (@(posedge clk) disable iff (rst) !$past(rst) |-> $stable(mut_cfg));
endmodule
"#,
    )
    .unwrap();

    let mut s1 = Session::new(eng.clone(), dir.join("work_single"));
    s1.design.files.push(sv_single);
    s1.elaborate(Some("past_rst_single".into())).unwrap();
    s1.clocks.push(Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    s1.reset = Some("rst".into());
    s1.time_limit = Duration::from_secs(15);
    s1.prove(&[]).unwrap();

    let p_stable = s1
        .props
        .iter()
        .find(|p| p.name.ends_with("a_cfg_stable"))
        .unwrap();
    assert!(
        matches!(p_stable.status, Status::Proven { .. }),
        "single-clock !$past(rst) |-> $stable(cfg) must prove, got {:?}",
        p_stable.status
    );
    let p_mut = s1
        .props
        .iter()
        .find(|p| p.name.ends_with("a_mut_cex"))
        .unwrap();
    assert!(
        matches!(p_mut.status, Status::Cex { .. }),
        "single-clock mutable register must produce Cex, got {:?}",
        p_mut.status
    );

    // 2. Multi-clock / half-cycle: `clk_fast` (factor 1) + `clk_slow` (factor 2).
    //    Both domains check `!$past(rst) |-> $stable(cfg)` -> Proven!
    let sv_multi = dir.join("past_rst_multi.sv");
    std::fs::write(
        &sv_multi,
        r#"
module past_rst_multi (
  input  logic       clk_fast,
  input  logic       clk_slow,
  input  logic       rst,
  input  logic [7:0] init_val,
  output logic [7:0] cfg_fast,
  output logic [7:0] cfg_slow
);
  always_ff @(posedge clk_fast) begin
    if (rst) cfg_fast <= init_val;
    else     cfg_fast <= cfg_fast;
  end

  always_ff @(posedge clk_slow) begin
    if (rst) cfg_slow <= init_val;
    else     cfg_slow <= cfg_slow;
  end

  a_fast_stable: assert property (@(posedge clk_fast) disable iff (rst) !$past(rst) |-> $stable(cfg_fast));
  a_slow_stable: assert property (@(posedge clk_slow) disable iff (rst) !$past(rst) |-> $stable(cfg_slow));
endmodule
"#,
    )
    .unwrap();

    let mut s2 = Session::new(eng, dir.join("work_multi"));
    s2.design.files.push(sv_multi);
    s2.elaborate(Some("past_rst_multi".into())).unwrap();
    s2.clocks.push(Clock {
        signal: "clk_fast".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    s2.clocks.push(Clock {
        signal: "clk_slow".into(),
        edge: "posedge",
        factor: 2,
        phase: 0,
    });
    s2.reset = Some("rst".into());
    s2.time_limit = Duration::from_secs(15);
    s2.prove(&[]).unwrap();

    for name in ["a_fast_stable", "a_slow_stable"] {
        let p = s2.props.iter().find(|p| p.name.ends_with(name)).unwrap();
        assert!(
            matches!(p.status, Status::Proven { .. }),
            "multi-clock {name} must prove, got {:?}",
            p.status
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn isunknown_sva_two_state_known_default_rtl_reject_and_strict_tcl() {
    let Some(eng) = bit_engines() else { return };
    let dir = temp_dir("isunknown_mode");

    // 1. Default 2-state FPV: inline SVA `!$isunknown(sig)` lowers and proves cleanly
    //    with the diagnostic note surfaced in session logs.
    let sv_sva = dir.join("sva_known.sv");
    std::fs::write(
        &sv_sva,
        r#"
module sva_known (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] sig,
  output logic [7:0] q
);
  always_ff @(posedge clk) begin
    if (!rst_n) q <= 8'd0;
    else        q <= sig;
  end

  a_no_x_sig: assert property (@(posedge clk) disable iff (!rst_n) !$isunknown(sig));
  a_no_x_q:   assert property (@(posedge clk) disable iff (!rst_n) !$isunknown(q));
endmodule
"#,
    )
    .unwrap();

    let sink = Arc::new(LogSink(Mutex::new(Vec::new())));
    let mut sess_default = Session::new(eng.clone(), dir.join("work_default"));
    sess_default.sink = Some(sink.clone());
    let sh_default = Shell::new(sess_default, Flavor::Jg);
    sh_default
        .eval(&format!(
            "analyze -sv {{{}}}; elaborate -top sva_known; clock clk; reset -expression {{!rst_n}}; prove -all",
            sv_sva.display()
        ))
        .unwrap();
    {
        let s = sh_default.session.borrow();
        for name in ["a_no_x_sig", "a_no_x_q"] {
            let p = s.props.iter().find(|p| p.name.ends_with(name)).unwrap();
            assert!(
                matches!(p.status, Status::Proven { .. }),
                "SVA $isunknown should prove by default, got {:?}",
                p.status
            );
        }
        let logs = sink.0.lock().unwrap();
        assert!(
            logs.iter().any(|l| {
                l.contains("$isunknown() call(s) in SVA properties lowered as 1'b0 in 2-state mode")
            }),
            "expected diagnostic note in session logs, got: {:?}",
            *logs
        );
    }

    // 2. `set_lowering strict_isunknown on/off` Tcl contract & rejection of SVA `$isunknown`.
    let sh_strict = Shell::new(Session::new(eng.clone(), dir.join("work_strict")), Flavor::Jg);
    assert_eq!(
        sh_strict.eval("set_lowering strict_isunknown").unwrap(),
        "off"
    );
    assert!(
        !sh_strict
            .eval("set_lowering")
            .unwrap()
            .contains("strict_isunknown")
    );
    sh_strict.eval("set_lowering strict_isunknown on").unwrap();
    assert_eq!(
        sh_strict.eval("set_lowering strict_isunknown").unwrap(),
        "on"
    );
    assert!(
        sh_strict
            .eval("set_lowering")
            .unwrap()
            .contains("strict_isunknown on")
    );
    let strict_err = sh_strict
        .eval(&format!(
            "analyze -sv {{{}}}; elaborate -top sva_known; clock clk; reset -expression {{!rst_n}}; prove -all",
            sv_sva.display()
        ))
        .expect_err("strict_isunknown on must reject SVA $isunknown")
        .to_string();
    assert!(
        strict_err.contains("$isunknown"),
        "expected $isunknown error under strict_isunknown on, got: {strict_err}"
    );
    sh_strict.eval("set_lowering strict_isunknown off").unwrap();
    assert_eq!(
        sh_strict.eval("set_lowering strict_isunknown").unwrap(),
        "off"
    );
    sh_strict
        .eval("elaborate -top sva_known; clock clk; reset -expression {!rst_n}; prove -all")
        .unwrap();
    {
        let s = sh_strict.session.borrow();
        let p = s
            .props
            .iter()
            .find(|p| p.name.ends_with("a_no_x_sig"))
            .unwrap();
        assert!(matches!(p.status, Status::Proven { .. }));
    }

    // 3. RTL datapath `assign y = $isunknown(a);` still rejects cleanly by default,
    //    and proves when `set_lowering isunknown_is_false on`.
    let sv_rtl = dir.join("rtl_isunknown.sv");
    std::fs::write(
        &sv_rtl,
        r#"
module rtl_isunknown (
  input  logic       clk,
  input  logic [3:0] a,
  output logic       y
);
  assign y = $isunknown(a);
  a_y_zero: assert property (@(posedge clk) !y);
endmodule
"#,
    )
    .unwrap();

    let sh_rtl = Shell::new(Session::new(eng, dir.join("work_rtl")), Flavor::Jg);
    sh_rtl
        .eval(&format!(
            "analyze -sv {{{}}}; elaborate -top rtl_isunknown; clock clk; prove -all",
            sv_rtl.display()
        ))
        .unwrap();
    {
        let s = sh_rtl.session.borrow();
        let task_err = s.tasks[0]
            .task_error
            .as_deref()
            .expect("RTL datapath $isunknown must record task_error by default");
        assert!(
            task_err.contains("$isunknown")
                && task_err.contains("RTL datapath")
                && task_err.contains("isunknown_is_false on"),
            "expected actionable hint for RTL $isunknown, got: {task_err}"
        );
        let p = s
            .props
            .iter()
            .find(|p| p.name.ends_with("a_y_zero"))
            .unwrap();
        assert!(
            matches!(&p.status, Status::Error { message } if message.contains("$isunknown")),
            "expected Status::Error for RTL datapath $isunknown, got {:?}",
            p.status
        );
    }

    sh_rtl.eval("set_lowering isunknown_is_false on").unwrap();
    sh_rtl
        .eval("elaborate -top rtl_isunknown; clock clk; prove -all")
        .unwrap();
    {
        let s = sh_rtl.session.borrow();
        let p = s
            .props
            .iter()
            .find(|p| p.name.ends_with("a_y_zero"))
            .unwrap();
        assert!(
            matches!(p.status, Status::Proven { .. }),
            "RTL $isunknown with isunknown_is_false on should prove, got {:?}",
            p.status
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}
