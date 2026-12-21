//! Integration tests for temporal liveness & Buchi fairness with certified lasso
//! replay, Sequential Equivalence Checking (RTL X-as-don't-care vs strict 4-state
//! dual-rail, ICG clock-gating equivalence, and pipeline retiming latency mapping),
//! and formal COI structural coverage, mutation fault-injection coverage, vacuity,
//! and automated over-constraint assumption detection across all 4 certification modes.

use informal_engine::{CheckRequest, Engine, ModelFormat, RunContext, Verdict};
use informal_fpv::cov::{CovModel, CovStatus};
use informal_fpv::sec::{MutantBatchReport, SecStatus};
use informal_fpv::{Fairness, Flavor, Session, Shell, Status, Vacuity};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "informal-live-sec-cov-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn core_engines() -> Option<Vec<Arc<dyn Engine>>> {
    let mut e = informal_bmc::engines();
    if e.is_empty() {
        informal_engine::tool_missing("needs in-house SAT engines (CaDiCaL)");
        return None;
    }
    e.extend(informal_liveness::engines());
    e.extend(informal_bitwuzla::engines());
    Some(e)
}

fn find_tool(rel: &str) -> Option<PathBuf> {
    if let Ok(dir) = std::env::var("INFORMAL_TOOLS_DIR") {
        let p = PathBuf::from(dir).join(rel);
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

fn verify_certifaiger_dir(cert_dir: &Path) -> usize {
    let summaries = informal_bmc::certificate::summaries(cert_dir)
        .expect("certificate summaries must be readable");
    let mut verified_safe = 0usize;
    for (_, sum) in summaries {
        if sum.verdict != "safe" || sum.checker.is_none() {
            continue;
        }
        assert_eq!(
            sum.checker.as_deref(),
            Some("certifaiger"),
            "expected certifaiger checker for safe verdict: {sum:?}"
        );
        let cert_file = cert_dir.join(
            sum.file
                .as_deref()
                .expect("safe certificate must name witness .cert.aig"),
        );
        let model_file = cert_dir.join(
            sum.bit_level_model
                .as_deref()
                .expect("Btor2 safe certificate must emit .model.aig"),
        );
        assert!(cert_file.is_file(), "missing {}", cert_file.display());
        assert!(model_file.is_file(), "missing {}", model_file.display());
        let parsed = informal_aig::load(&cert_file).expect("valid AIGER witness circuit");
        assert!(!parsed.bads.is_empty());

        if let Some(cf) = find_tool("certifaiger/bin/certifaiger") {
            let check_aig = cert_dir.join(format!(
                "cf_check_{}_{}.aig",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
            let out = Command::new(&cf)
                .arg(&model_file)
                .arg(&cert_file)
                .arg(&check_aig)
                .output()
                .expect("failed to execute certifaiger");
            assert!(
                out.status.success(),
                "certifaiger rejected {}: {}",
                cert_file.display(),
                String::from_utf8_lossy(&out.stderr)
            );
            let bmc0 = informal_bmc::Bmc {
                max_depth: Some(0),
                step: 1,
            };
            let req = CheckRequest::new(check_aig.clone(), ModelFormat::Aiger, Duration::from_secs(15));
            let res = bmc0
                .check(&req, &RunContext::new(Duration::from_secs(15)))
                .expect("combinational check of certifaiger obligation");
            let _ = std::fs::remove_file(&check_aig);
            assert!(
                matches!(res.verdict, Verdict::Safe)
                    || matches!(&res.verdict, Verdict::Unknown { reason } if reason.starts_with("bound")),
                "certifaiger combinational obligation must be UNSAT, got {:?}",
                res.verdict
            );
        }
        verified_safe += 1;
    }
    verified_safe
}

fn verify_aigsim_traces_dir(cert_dir: &Path) -> usize {
    let summaries = informal_bmc::certificate::summaries(cert_dir)
        .expect("certificate summaries must be readable");
    let mut verified_cex = 0usize;
    for (_, sum) in summaries {
        if sum.verdict != "unsafe" || sum.checker.as_deref() != Some("aigsim") {
            continue;
        }
        let trace_file = cert_dir.join(sum.file.as_deref().expect("trace file"));
        let model_file = cert_dir.join(sum.bit_level_model.as_deref().expect("model.aig"));
        assert!(trace_file.is_file(), "missing {}", trace_file.display());
        assert!(model_file.is_file(), "missing {}", model_file.display());
        if let Some(aigsim) = find_tool("aiger/aigsim") {
            let out = Command::new(&aigsim)
                .arg("-c")
                .arg(&model_file)
                .arg(&trace_file)
                .output()
                .expect("failed to execute aigsim");
            assert!(
                out.status.success(),
                "aigsim rejected trace {}: {}",
                trace_file.display(),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        verified_cex += 1;
    }
    verified_cex
}

fn prop_status(sh: &Shell, name: &str) -> Status {
    sh.session
        .borrow()
        .props
        .iter()
        .find(|p| p.name == name)
        .unwrap_or_else(|| panic!("property `{name}` not found"))
        .status
        .clone()
}

// ============================================================================
// Domain 5: Liveness, Buchi Fairness, k-Liveness / rLive / l2s, & Lasso Replay
// ============================================================================

#[test]
fn liveness_fairness_klive_rlive_l2s_lasso_replay_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("liveness_lasso_fair");

    let sv = dir.join("live_arb.sv");
    std::fs::write(
        &sv,
        r#"
module live_arb (
  input  logic clk,
  input  logic rst_n,
  input  logic req,
  input  logic stall,
  output logic gnt
);
  logic [1:0] st;
  assign gnt = (st == 2'd3);

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      st <= 2'd0;
    end else if (st == 2'd0) begin
      if (req) st <= 2'd1;
    end else if (st == 2'd2) begin
      if (!stall) st <= 2'd3;
    end else if (st == 2'd3) begin
      st <= 2'd0;
    end else begin
      st <= st + 2'd1;
    end
  end

  a_req_live: assert property (@(posedge clk) disable iff (!rst_n)
    (req && st == 2'd0) |-> s_eventually gnt);
endmodule
"#,
    )
    .unwrap();

    // 1. Without fairness: `stall` can hold forever -> certified stem + loop lasso counterexample!
    //    Test across `informal-klive`, `informal-rlive`, and explicit `l2s::to_safety` + `informal-bmc`
    //    with `aigsim` trace certificate AND explicit `informal_aig::l2s::check_lasso` verification!
    for eng_name in ["informal-klive", "informal-rlive", "informal-bmc"] {
        let cdir = dir.join(format!("certs_cex_{eng_name}"));
        let mut s = Session::new(eng.clone(), dir.join(format!("work_cex_{eng_name}")));
        s.certificates = Some(cdir.clone());
        let sh = Shell::new(s, Flavor::Jg);
        sh.eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top live_arb\n\
             clock clk; reset {{!rst_n}}\n\
             set_engines {eng_name}; set_prove_time_limit 30s\n\
             prove -property live_arb.a_req_live",
            sv.display()
        ))
        .unwrap();
        assert_eq!(
            prop_status(&sh, "live_arb.a_req_live").word(),
            "cex",
            "{eng_name} must find a lasso CEX without fairness"
        );
        {
            let sess = sh.session.borrow();
            let p = sess
                .props
                .iter()
                .find(|p| p.name == "live_arb.a_req_live")
                .unwrap();
            assert!(
                p.trace.is_some(),
                "{eng_name} must replay lasso counterexample to VCD"
            );
            // Explicitly verify stem + loop lasso on the raw pre-l2s AIG!
            let btor = sess.model_for(0).unwrap();
            let raw_btor_path = dir.join(format!("raw_live_{eng_name}.btor2"));
            std::fs::write(&raw_btor_path, &btor).unwrap();
            let raw_aig = informal_aig::load_raw(&raw_btor_path).unwrap();
            assert!(!raw_aig.justice.is_empty(), "model must carry justice liveness target");
            let mut l2s_aig = raw_aig.clone();
            informal_aig::l2s::to_safety(&mut l2s_aig);
            let save_idx = l2s_aig
                .inputs
                .iter()
                .position(|i| {
                    l2s_aig
                        .names
                        .get(&informal_aig::var(*i))
                        .is_some_and(|n| n == informal_aig::l2s::SAVE)
                })
                .expect("l2s SAVE input");
            if let Some(informal_engine::Certificate::Trace { init, inputs }) = &p.certificate {
                let picks: Vec<bool> = inputs
                    .iter()
                    .map(|row| row.as_bytes().get(save_idx).copied() == Some(b'1'))
                    .collect();
                let loop_start = informal_aig::l2s::lasso(&picks)
                    .expect("lasso trace must mark loop-start step via SAVE");
                let raw_init: Vec<bool> = init
                    .bytes()
                    .take(raw_aig.latches.len())
                    .map(|b| b == b'1')
                    .collect();
                let raw_steps: Vec<Vec<bool>> = inputs[..inputs.len() - 1]
                    .iter()
                    .map(|row| {
                        row.bytes()
                            .take(raw_aig.inputs.len())
                            .map(|b| b == b'1')
                            .collect()
                    })
                    .collect();
                assert!(loop_start < raw_steps.len());
                informal_aig::l2s::check_lasso(&raw_aig, 0, &raw_init, &raw_steps, loop_start)
                    .expect("stem + loop lasso must verify on original justice AIG");
            }
        }
        assert!(
            verify_aigsim_traces_dir(&cdir) >= 1,
            "{eng_name} lasso CEX must pass aigsim verification"
        );
    }

    // 2. With Buchi fairness (`s_eventually !stall`):
    //    `informal-klive`, `informal-rlive`, AND `l2s + informal-ic3` all prove unbounded `proven`!
    //    And `l2s + informal-ic3` emits a Certifaiger witness circuit verified by `certifaiger`!
    for eng_name in ["informal-klive", "informal-rlive", "informal-ic3"] {
        let cdir = dir.join(format!("certs_safe_{eng_name}"));
        let mut s = Session::new(eng.clone(), dir.join(format!("work_safe_{eng_name}")));
        s.certificates = Some(cdir.clone());
        let sh = Shell::new(s, Flavor::Jg);
        sh.eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top live_arb\n\
             clock clk; reset {{!rst_n}}\n\
             assume -name m_fair_unstall {{disable iff (!rst_n) s_eventually !stall}}\n\
             set_engines {eng_name}; set_prove_time_limit 30s\n\
             prove -property live_arb.a_req_live",
            sv.display()
        ))
        .unwrap();
        assert_eq!(
            prop_status(&sh, "live_arb.a_req_live").word(),
            "proven",
            "{eng_name} must prove unbounded liveness under fairness"
        );
        if eng_name == "informal-ic3" {
            assert!(
                verify_certifaiger_dir(&cdir) >= 1,
                "l2s + informal-ic3 unbounded liveness proof must pass Certifaiger"
            );
        }
    }
}

// ============================================================================
// Domain 6: SEC RTL X-as-Don't-Care vs Strict 4-State Dual-Rail Mode
// ============================================================================

#[test]
fn sec_x_careset_vs_strict_dualrail_bounded_ic3_miter_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("sec_x_dualrail");

    // Case A: `spec` outputs `4'hx` when `sel == 1`, `imp_refined` refines that don't-care to `4'hA`.
    // -> PASSES `care_set` (RTL X-as-don't-care), FAILS `dual_rail` (strict 4-state dual-rail)!
    let spec_comb = dir.join("spec_comb.sv");
    std::fs::write(
        &spec_comb,
        r#"
module x_alu (
  input  logic       sel,
  input  logic [3:0] a,
  output logic [3:0] y
);
  assign y = sel ? 4'hx : a;
endmodule
"#,
    )
    .unwrap();

    let imp_refined = dir.join("imp_refined.sv");
    std::fs::write(
        &imp_refined,
        r#"
module x_alu (
  input  logic       sel,
  input  logic [3:0] a,
  output logic [3:0] y
);
  assign y = sel ? 4'hA : a;
endmodule
"#,
    )
    .unwrap();

    // Case B: `imp_same_x` preserves `'x` in the exact same branch and refactors known cone `~(~a)`.
    // -> PASSES BOTH `care_set` AND `dual_rail`!
    let imp_same_x = dir.join("imp_same_x.sv");
    std::fs::write(
        &imp_same_x,
        r#"
module x_alu (
  input  logic       sel,
  input  logic [3:0] a,
  output logic [3:0] y
);
  assign y = sel ? 4'hx : (~(~a));
endmodule
"#,
    )
    .unwrap();

    // Case C: `imp_inject_x` injects `'x` when `sel == 0` where `spec` is KNOWN!
    // -> FAILS BOTH `care_set` AND `dual_rail`!
    let imp_inject_x = dir.join("imp_inject_x.sv");
    std::fs::write(
        &imp_inject_x,
        r#"
module x_alu (
  input  logic       sel,
  input  logic [3:0] a,
  output logic [3:0] y
);
  assign y = sel ? 4'hA : 4'hx;
endmodule
"#,
    )
    .unwrap();

    // 1. Case A under `care_set`: PROVEN + Certifaiger witness!
    let cdir_cs = dir.join("certs_care_set");
    let mut s_cs = Session::new(eng.clone(), dir.join("work_cs"));
    s_cs.certificates = Some(cdir_cs.clone());
    let sh_cs = Shell::new(s_cs, Flavor::Jg);
    sh_cs
        .eval(&format!(
            "set_engines informal-ic3; set_prove_time_limit 20s\n\
             check_sec -setup -x_mode care_set -spec {{{}}} -imp {{{}}} -prove",
            spec_comb.display(),
            imp_refined.display()
        ))
        .unwrap();
    assert_eq!(sh_cs.session.borrow().sec.checks[0].status, SecStatus::Proven);
    assert!(verify_certifaiger_dir(&cdir_cs) >= 1);

    // 2. Case A under `dual_rail`: CEX + side-by-side VCD replay + `why_cex` slice!
    let sh_dr_a = Shell::new(Session::new(eng.clone(), dir.join("work_dr_a")), Flavor::Jg);
    sh_dr_a
        .eval(&format!(
            "set_engines informal-bmc; set_prove_time_limit 20s\n\
             check_sec -setup -x_mode dual_rail -spec {{{}}} -imp {{{}}} -prove",
            spec_comb.display(),
            imp_refined.display()
        ))
        .unwrap();
    {
        let sess = sh_dr_a.session.borrow();
        assert!(
            matches!(sess.sec.checks[0].status, SecStatus::Cex { .. }),
            "refining 'x to 4'hA must fail strict dual_rail: {:?}",
            sess.sec.checks[0]
        );
        let vcd = std::fs::read_to_string(sess.sec.checks[0].trace.as_ref().unwrap()).unwrap();
        assert!(vcd.contains("$scope module shared $end"));
        assert!(vcd.contains("$scope module spec $end"));
        assert!(vcd.contains("$scope module imp $end"));
    }
    let slice_json = sh_dr_a.eval("why_cex -json sec_out_y").unwrap();
    let parsed: serde_json::Value = serde_json::from_str(&slice_json).unwrap();
    assert_eq!(parsed["status"], "cex");

    // 3. Case B: PASSES BOTH `care_set` AND `dual_rail` (and emits Certifaiger witnesses)!
    let cdir_b_cs = dir.join("certs_b_care_set");
    let mut s_b_cs = Session::new(eng.clone(), dir.join("work_b_cs"));
    s_b_cs.certificates = Some(cdir_b_cs.clone());
    let sh_b_cs = Shell::new(s_b_cs, Flavor::Jg);
    sh_b_cs
        .eval(&format!(
            "set_engines informal-ic3; set_prove_time_limit 20s\n\
             check_sec -setup -x_mode care_set -spec {{{}}} -imp {{{}}} -prove",
            spec_comb.display(),
            imp_same_x.display()
        ))
        .unwrap();
    assert_eq!(sh_b_cs.session.borrow().sec.checks[0].status, SecStatus::Proven);
    assert!(verify_certifaiger_dir(&cdir_b_cs) >= 1);

    let cdir_b_dr = dir.join("certs_b_dual_rail");
    let mut s_b_dr = Session::new(eng.clone(), dir.join("work_b_dr"));
    s_b_dr.certificates = Some(cdir_b_dr.clone());
    let sh_b_dr = Shell::new(s_b_dr, Flavor::Jg);
    sh_b_dr
        .eval(&format!(
            "set_engines informal-ic3; set_prove_time_limit 20s\n\
             check_sec -setup -x_mode dual_rail -spec {{{}}} -imp {{{}}} -prove",
            spec_comb.display(),
            imp_same_x.display()
        ))
        .unwrap();
    assert_eq!(sh_b_dr.session.borrow().sec.checks[0].status, SecStatus::Proven);
    assert!(verify_certifaiger_dir(&cdir_b_dr) >= 1);

    // 4. Case C: injecting X where spec is known FAILS BOTH `care_set` and `dual_rail`!
    let sh_c = Shell::new(Session::new(eng.clone(), dir.join("work_c")), Flavor::Jg);
    for mode in ["care_set", "dual_rail"] {
        sh_c.eval(&format!(
            "check_sec -setup -x_mode {mode} -spec {{{}}} -imp {{{}}} -prove",
            spec_comb.display(),
            imp_inject_x.display()
        ))
        .unwrap();
        assert!(
            matches!(sh_c.session.borrow().sec.checks[0].status, SecStatus::Cex { .. }),
            "imp injecting X on known spec output must fail {mode}"
        );
    }

    // 5. Sequential uninitialized data flop behind reset-cleared valid bit:
    //    Clean imp passes BOTH `care_set` and `dual_rail` via IC3/PDR + Certifaiger;
    //    buggy imp omitting valid gating leaks uninitialized X and fails BOTH!
    let seq_spec = dir.join("seq_spec.sv");
    std::fs::write(
        &seq_spec,
        r#"
module seq_valid_data (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       we,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  logic       valid_q;
  logic [7:0] data_q; // intentionally uninitialized at power-on!
  always_ff @(posedge clk) begin
    if (!rst_n)
      valid_q <= 1'b0;
    else if (we) begin
      valid_q <= 1'b1;
      data_q  <= din;
    end
  end
  assign dout = valid_q ? data_q : 8'h00;
endmodule
"#,
    )
    .unwrap();
    let seq_imp_ok = dir.join("seq_imp_ok.sv");
    std::fs::write(
        &seq_imp_ok,
        r#"
module seq_valid_data (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       we,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  logic       valid_q;
  logic [7:0] data_q;
  always_ff @(posedge clk) begin
    if (!rst_n)
      valid_q <= 1'b0;
    else if (we) begin
      valid_q <= 1'b1;
      data_q  <= ~(~din);
    end
  end
  assign dout = valid_q ? data_q : 8'h00;
endmodule
"#,
    )
    .unwrap();
    let seq_imp_leak = dir.join("seq_imp_leak.sv");
    std::fs::write(
        &seq_imp_leak,
        r#"
module seq_valid_data (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       we,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  logic       valid_q;
  logic [7:0] data_q;
  always_ff @(posedge clk) begin
    if (!rst_n)
      valid_q <= 1'b0;
    else if (we) begin
      valid_q <= 1'b1;
      data_q  <= din;
    end
  end
  // Bug: omits valid_q gate, leaking uninitialized X on cycle 1 after reset!
  assign dout = data_q;
endmodule
"#,
    )
    .unwrap();

    for mode in ["care_set", "dual_rail"] {
        let cdir_seq = dir.join(format!("certs_seq_{mode}"));
        let mut s_seq = Session::new(eng.clone(), dir.join(format!("work_seq_{mode}")));
        s_seq.certificates = Some(cdir_seq.clone());
        let sh_seq = Shell::new(s_seq, Flavor::Jg);
        sh_seq
            .eval(&format!(
                "set_engines informal-ic3; set_prove_time_limit 30s\n\
                 check_sec -setup -x_mode {mode} -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove",
                seq_spec.display(),
                seq_imp_ok.display()
            ))
            .unwrap();
        assert_eq!(sh_seq.session.borrow().sec.checks[0].status, SecStatus::Proven);
        assert!(verify_certifaiger_dir(&cdir_seq) >= 1);
    }

    let sh_leak = Shell::new(Session::new(eng, dir.join("work_seq_leak")), Flavor::Jg);
    sh_leak
        .eval(&format!(
            "set_engines informal-bmc\n\
             check_sec -setup -x_mode care_set -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove",
            seq_spec.display(),
            seq_imp_leak.display()
        ))
        .unwrap();
    assert!(matches!(
        sh_leak.session.borrow().sec.checks[0].status,
        SecStatus::Cex { .. }
    ));
}

// ============================================================================
// Domain 7: SEC Clock-Gating (ICG) Equivalence & Pipeline Retiming Latency Map
// ============================================================================

#[test]
fn sec_clock_gating_icg_equivalence_bounded_ic3_miter_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("sec_icg");

    // Ungated golden RTL: registered enable `en_q` on `posedge clk` gating datapath `acc_q`.
    let spec_ungated = dir.join("ungated.sv");
    std::fs::write(
        &spec_ungated,
        r#"
module reg_bank (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       en,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  logic       en_q;
  logic [7:0] acc_q;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      en_q  <= 1'b0;
      acc_q <= 8'd0;
    end else begin
      en_q  <= en;
      if (en_q)
        acc_q <= acc_q + din;
    end
  end
  assign dout = acc_q;
endmodule
"#,
    )
    .unwrap();

    // True latch-based ICG clock-gated implementation (`always_latch` + `gclk = clk & en_l`):
    // `en_q` runs on root `posedge clk`, while `acc_q` runs on ICG-gated `posedge gclk`
    // with reset bypass (`en_eff = en_q || !rst_n`).
    let imp_icg_ok = dir.join("icg_ok.sv");
    std::fs::write(
        &imp_icg_ok,
        r#"
module reg_bank (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       en,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  logic       en_q;
  logic       en_l;
  logic       gclk;
  logic [7:0] acc_q;

  always_ff @(posedge clk) begin
    if (!rst_n) en_q <= 1'b0;
    else        en_q <= en;
  end

  wire en_eff = en_q || !rst_n;
  always_latch if (!clk) en_l <= en_eff;
  assign gclk = clk & en_l;

  always_ff @(posedge gclk) begin
    if (!rst_n)
      acc_q <= 8'd0;
    else
      acc_q <= acc_q + din;
  end
  assign dout = acc_q;
endmodule
"#,
    )
    .unwrap();

    // Buggy ICG implementation: inverted enable polarity on the ICG cell!
    let imp_icg_bug = dir.join("icg_bug.sv");
    std::fs::write(
        &imp_icg_bug,
        r#"
module reg_bank (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       en,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  logic       en_q;
  logic       en_l;
  logic       gclk;
  logic [7:0] acc_q;

  always_ff @(posedge clk) begin
    if (!rst_n) en_q <= 1'b0;
    else        en_q <= en;
  end

  // Bug: inverted enable polarity on ICG cell!
  wire en_eff = (!en_q) || !rst_n;
  always_latch if (!clk) en_l <= en_eff;
  assign gclk = clk & en_l;

  always_ff @(posedge gclk) begin
    if (!rst_n)
      acc_q <= 8'd0;
    else
      acc_q <= acc_q + din;
  end
  assign dout = acc_q;
endmodule
"#,
    )
    .unwrap();

    // 1. Unbounded IC3/PDR + SEC half-cycle alignment miter + Certifaiger witness!
    let cdir = dir.join("certs_icg");
    let mut s = Session::new(eng.clone(), dir.join("work_icg_ok"));
    s.certificates = Some(cdir.clone());
    let sh = Shell::new(s, Flavor::Jg);
    sh.eval(&format!(
        "set_engines informal-ic3; set_prove_time_limit 30s\n\
         check_sec -setup -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove",
        spec_ungated.display(),
        imp_icg_ok.display()
    ))
    .unwrap();
    assert_eq!(sh.session.borrow().sec.checks[0].status, SecStatus::Proven);
    assert!(
        verify_certifaiger_dir(&cdir) >= 1,
        "ungated vs ICG clock-gated SEC proof must pass Certifaiger"
    );

    // 2. Buggy ICG caught via bounded CEX + side-by-side VCD replay!
    let sh_bug = Shell::new(Session::new(eng, dir.join("work_icg_bug")), Flavor::Jg);
    sh_bug
        .eval(&format!(
            "set_engines informal-bmc; set_prove_time_limit 20s\n\
             check_sec -setup -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove",
            spec_ungated.display(),
            imp_icg_bug.display()
        ))
        .unwrap();
    {
        let sess = sh_bug.session.borrow();
        assert!(matches!(sess.sec.checks[0].status, SecStatus::Cex { .. }));
        let vcd = std::fs::read_to_string(sess.sec.checks[0].trace.as_ref().unwrap()).unwrap();
        assert!(vcd.contains("$scope module shared $end"));
        assert!(vcd.contains("$scope module spec $end"));
        assert!(vcd.contains("$scope module imp $end"));
    }
}

#[test]
fn sec_pipeline_retiming_latency_mapping_bounded_ic3_miter_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("sec_retime");

    // Golden 1-stage design with two outputs: `fast_out` (0 extra latency) and `pipe_out`
    // (will be retimed with +1 cycle pipeline stage in `imp`).
    let spec_sv = dir.join("pipe_spec.sv");
    std::fs::write(
        &spec_sv,
        r#"
module pipe_dut (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] a,
  input  logic [7:0] b,
  output logic [7:0] fast_out,
  output logic [7:0] pipe_out
);
  logic [7:0] sum_q;
  always_ff @(posedge clk) begin
    if (!rst_n) sum_q <= 8'd0;
    else        sum_q <= (a + b) ^ 8'h5A;
  end
  assign fast_out = a ^ b;
  assign pipe_out = sum_q;
endmodule
"#,
    )
    .unwrap();

    // Retimed implementation: splits `(a + b) ^ 8'h5A` across two pipeline registers
    // (`stage1_q <= a + b`, `stage2_q <= stage1_q ^ 8'h5A`), shifting `pipe_out` by +1 cycle
    // while keeping `fast_out` at 0 extra latency!
    let imp_retimed = dir.join("pipe_retimed.sv");
    std::fs::write(
        &imp_retimed,
        r#"
module pipe_dut (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] a,
  input  logic [7:0] b,
  output logic [7:0] fast_out,
  output logic [7:0] pipe_out
);
  logic [7:0] stage1_q;
  logic [7:0] stage2_q;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      // Retimed reset value: 8'h5A ^ 8'h5A == 8'h00, preserving reset equivalence!
      stage1_q <= 8'h5A;
      stage2_q <= 8'd0;
    end else begin
      stage1_q <= a + b;
      stage2_q <= stage1_q ^ 8'h5A;
    end
  end
  assign fast_out = a ^ b;
  assign pipe_out = stage2_q;
endmodule
"#,
    )
    .unwrap();

    // 1. Per-output latency mapping (`fast_out: 0`, `pipe_out: 1`) proved via IC3/PDR + Certifaiger!
    let cdir = dir.join("certs_retime");
    let mut s = Session::new(eng.clone(), dir.join("work_retime_ok"));
    s.certificates = Some(cdir.clone());
    let sh = Shell::new(s, Flavor::Jg);
    sh.eval(&format!(
        "set_engines informal-ic3; set_prove_time_limit 30s\n\
         check_sec -setup -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}}\n\
         check_sec -map -output_latency fast_out 0 -output_latency pipe_out 1 -prove",
        spec_sv.display(),
        imp_retimed.display()
    ))
    .unwrap();
    {
        let sess = sh.session.borrow();
        assert_eq!(sess.sec.checks.len(), 2);
        assert!(
            sess.sec.checks.iter().all(|c| c.status == SecStatus::Proven),
            "{:?}",
            sess.sec.checks
        );
        let pipe_chk = sess
            .sec
            .checks
            .iter()
            .find(|c| c.imp_sig == "pipe_out")
            .unwrap();
        assert_eq!(pipe_chk.latency, 1);
    }
    assert!(verify_certifaiger_dir(&cdir) >= 2);

    // 2. Wrong latency mapping (`-latency 0` on retimed `pipe_out`) caught as bounded CEX + VCD!
    let sh_bad = Shell::new(Session::new(eng, dir.join("work_retime_bad")), Flavor::Jg);
    sh_bad
        .eval(&format!(
            "set_prove_time_limit 20s\n\
             check_sec -setup -latency 0 -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove",
            spec_sv.display(),
            imp_retimed.display()
        ))
        .unwrap();
    {
        let sess = sh_bad.session.borrow();
        let fast_chk = sess
            .sec
            .checks
            .iter()
            .find(|c| c.imp_sig == "fast_out")
            .unwrap();
        let pipe_chk = sess
            .sec
            .checks
            .iter()
            .find(|c| c.imp_sig == "pipe_out")
            .unwrap();
        assert_eq!(fast_chk.status, SecStatus::Proven);
        assert!(matches!(pipe_chk.status, SecStatus::Cex { .. }));
        assert!(pipe_chk.trace.is_some());
    }
}

// ============================================================================
// Domain 8: Formal COI Structural Coverage, Mutation Fault Injection,
//           Vacuity, & Automated Over-Constraint Detection
// ============================================================================

#[test]
fn coi_structural_and_mutation_fault_coverage_bounded_ic3_sec_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("coi_mut_cov");

    // Golden RTL with observed datapath (`ctrl_q`, `out_q`) and an unobserved shadow flop (`dead_shadow_q`).
    let golden_sv = dir.join("fsm_cov.sv");
    std::fs::write(
        &golden_sv,
        r#"
module fsm_cov (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       req,
  input  logic [3:0] din,
  output logic       valid_q,
  output logic [3:0] dout_q
);
  logic [3:0] dead_shadow_q;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid_q       <= 1'b0;
      dout_q        <= 4'd0;
      dead_shadow_q <= 4'd0;
    end else begin
      valid_q       <= req;
      dout_q        <= req ? (din ^ 4'h3) : dout_q;
      dead_shadow_q <= din + 4'd1; // outside assertion COI!
    end
  end

  a_valid_tracks_req: assert property (@(posedge clk) disable iff (!rst_n)
    req |=> valid_q);
  a_data_xforms: assert property (@(posedge clk) disable iff (!rst_n)
    req |=> (dout_q == ($past(din) ^ 4'h3)));
endmodule
"#,
    )
    .unwrap();

    // 1. COI structural coverage + prove-based proof core + IC3/PDR + Certifaiger!
    let cdir = dir.join("certs_coi");
    let mut s_cov = Session::new(eng.clone(), dir.join("work_coi"));
    s_cov.certificates = Some(cdir.clone());
    let sh_cov = Shell::new(s_cov, Flavor::Jg);
    sh_cov
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top fsm_cov\n\
             clock clk; reset {{!rst_n}}\n\
             set_engines informal-ic3; set_prove_time_limit 30s\n\
             prove -all\n\
             check_cov -init -model coi -enable_prove_based_proof_core\n\
             check_cov -measure",
            golden_sv.display()
        ))
        .unwrap();
    assert_eq!(
        prop_status(&sh_cov, "fsm_cov.a_valid_tracks_req").word(),
        "proven"
    );
    assert_eq!(
        prop_status(&sh_cov, "fsm_cov.a_data_xforms").word(),
        "proven"
    );
    assert!(verify_certifaiger_dir(&cdir) >= 2);
    {
        let sess = sh_cov.session.borrow();
        let coi_items: Vec<_> = sess
            .cov
            .items
            .iter()
            .filter(|it| it.model == CovModel::Coi)
            .collect();
        assert!(
            coi_items
                .iter()
                .any(|it| it.name.contains("dout_q") && it.status == CovStatus::Covered),
            "observed register dout_q must be COI-covered: {coi_items:?}"
        );
        assert!(
            coi_items
                .iter()
                .any(|it| it.name.contains("dead_shadow_q") && it.status == CovStatus::Uncovered),
            "unobserved register dead_shadow_q must be COI-uncovered: {coi_items:?}"
        );
    }

    // 2. Assertion-based mutation fault-injection coverage:
    //    - Stuck-at-0 mutant on `valid_q` -> KILLED by `a_valid_tracks_req` (bounded CEX + VCD!)
    //    - Inverted-condition mutant (`!req` instead of `req`) -> KILLED by `a_data_xforms`!
    //    - Shadow-only mutant (`dead_shadow_q <= 4'hF`) -> SURVIVES assertion suite (not in COI)!
    let mut_sa0 = dir.join("mut_sa0.sv");
    std::fs::write(
        &mut_sa0,
        r#"
module fsm_cov (
  input  logic clk, rst_n, req,
  input  logic [3:0] din,
  output logic valid_q,
  output logic [3:0] dout_q
);
  logic [3:0] dead_shadow_q;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid_q <= 1'b0; dout_q <= 4'd0; dead_shadow_q <= 4'd0;
    end else begin
      valid_q <= 1'b0; // stuck-at-0 fault!
      dout_q <= req ? (din ^ 4'h3) : dout_q;
      dead_shadow_q <= din + 4'd1;
    end
  end
  a_valid_tracks_req: assert property (@(posedge clk) disable iff (!rst_n) req |=> valid_q);
  a_data_xforms: assert property (@(posedge clk) disable iff (!rst_n) req |=> (dout_q == ($past(din) ^ 4'h3)));
endmodule
"#,
    )
    .unwrap();
    let mut_inv = dir.join("mut_inv.sv");
    std::fs::write(
        &mut_inv,
        r#"
module fsm_cov (
  input  logic clk, rst_n, req,
  input  logic [3:0] din,
  output logic valid_q,
  output logic [3:0] dout_q
);
  logic [3:0] dead_shadow_q;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid_q <= 1'b0; dout_q <= 4'd0; dead_shadow_q <= 4'd0;
    end else begin
      valid_q <= req;
      dout_q <= (!req) ? (din ^ 4'h3) : dout_q; // inverted-condition fault!
      dead_shadow_q <= din + 4'd1;
    end
  end
  a_valid_tracks_req: assert property (@(posedge clk) disable iff (!rst_n) req |=> valid_q);
  a_data_xforms: assert property (@(posedge clk) disable iff (!rst_n) req |=> (dout_q == ($past(din) ^ 4'h3)));
endmodule
"#,
    )
    .unwrap();
    let mut_surv = dir.join("mut_surv.sv");
    std::fs::write(
        &mut_surv,
        r#"
module fsm_cov (
  input  logic clk, rst_n, req,
  input  logic [3:0] din,
  output logic valid_q,
  output logic [3:0] dout_q
);
  logic [3:0] dead_shadow_q;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid_q <= 1'b0; dout_q <= 4'd0; dead_shadow_q <= 4'd0;
    end else begin
      valid_q <= req;
      dout_q <= req ? (din ^ 4'h3) : dout_q;
      dead_shadow_q <= 4'hF; // stuck-at-1 on unobserved shadow register -> survives!
    end
  end
  a_valid_tracks_req: assert property (@(posedge clk) disable iff (!rst_n) req |=> valid_q);
  a_data_xforms: assert property (@(posedge clk) disable iff (!rst_n) req |=> (dout_q == ($past(din) ^ 4'h3)));
endmodule
"#,
    )
    .unwrap();

    let run_mutant = |tag: &str, path: &Path| -> (bool, bool) {
        let sh = Shell::new(Session::new(eng.clone(), dir.join(tag)), Flavor::Jg);
        sh.eval(&format!(
            "analyze -sv12 {{{}}}; elaborate -top fsm_cov; clock clk; reset {{!rst_n}}; prove -all",
            path.display()
        ))
        .unwrap();
        let s = sh.session.borrow();
        let killed = s
            .props
            .iter()
            .any(|p| matches!(p.status, Status::Cex { .. }));
        let has_trace = s.props.iter().any(|p| p.trace.is_some());
        (killed, has_trace)
    };
    let (sa0_killed, sa0_trace) = run_mutant("m_sa0", &mut_sa0);
    let (inv_killed, inv_trace) = run_mutant("m_inv", &mut_inv);
    let (surv_killed, _) = run_mutant("m_surv", &mut_surv);
    assert!(sa0_killed && sa0_trace, "stuck-at-0 mutant must be killed with VCD");
    assert!(inv_killed && inv_trace, "inverted-condition mutant must be killed with VCD");
    assert!(!surv_killed, "unobserved shadow mutant survives assertion suite (COI gap)");

    // 3. SEC mutant batch miter (`check_sec -mutants`): classifies equivalent vs killed mutants!
    let batch_json = dir.join("mut_batch.json");
    let batch_doc = serde_json::json!({
        "top_module": "fsm_cov",
        "spec_file": golden_sv.display().to_string(),
        "clock": "clk",
        "reset_expr": "!rst_n",
        "assumes": [],
        "lec_first": true,
        "trim_ratio": 0.5,
        "time_limit_secs": 30,
        "mutants": [
            { "id": 1, "imp_file": mut_sa0.display().to_string(), "operator": "stuck_at_0" },
            { "id": 2, "imp_file": mut_inv.display().to_string(), "operator": "invert_cond" },
            { "id": 3, "imp_file": mut_surv.display().to_string(), "operator": "shadow_equiv" }
        ]
    });
    std::fs::write(
        &batch_json,
        serde_json::to_string_pretty(&batch_doc).unwrap(),
    )
    .unwrap();
    let sh_batch = Shell::new(Session::new(eng, dir.join("work_batch")), Flavor::Jg);
    let json_out = sh_batch
        .eval(&format!("check_sec -mutants {{{}}}", batch_json.display()))
        .unwrap();
    let rep: MutantBatchReport = serde_json::from_str(&json_out).unwrap();
    assert_eq!(rep.non_equiv_cex, 2, "stuck-at-0 and inverted-cond must be non_equiv_cex: {rep:?}");
    assert_eq!(
        rep.eq_lec_strict + rep.eq_sec_strict,
        1,
        "shadow-only mutant must be proven output-equivalent: {rep:?}"
    );
}

#[test]
fn vacuity_and_automated_overconstraint_detection_conflict_deadend_and_fairness() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("vac_overconstr");

    // 1. Vacuity detection (non-vacuous vs dead antecedent vacuous + witness VCD + Certifaiger).
    let vac_sv = dir.join("vac_dut.sv");
    std::fs::write(
        &vac_sv,
        r#"
module vac_dut (
  input  logic       clk,
  input  logic       rst,
  input  logic       req,
  input  logic       en,
  output logic       ack_q,
  output logic [2:0] cnt_q
);
  always_ff @(posedge clk) begin
    if (rst) begin
      ack_q <= 1'b0;
      cnt_q <= 3'd0;
    end else begin
      ack_q <= req;
      if (en) cnt_q <= cnt_q + 3'd1;
    end
  end

  a_nonvac: assert property (@(posedge clk) disable iff (rst) req |=> ack_q);
  a_dead_ant: assert property (@(posedge clk) disable iff (rst) (req && !req) |=> ack_q);
  a_cnt_small: assert property (@(posedge clk) disable iff (rst) cnt_q <= 3'd2);
endmodule
"#,
    )
    .unwrap();

    let cdir_clean = dir.join("certs_clean");
    let mut s_clean = Session::new(eng.clone(), dir.join("work_clean"));
    s_clean.certificates = Some(cdir_clean.clone());
    let sh = Shell::new(s_clean, Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv12 {{{}}}\n\
         elaborate -top vac_dut -create_related_covers {{precondition witness}}\n\
         clock clk; reset -expression {{rst}}\n\
         set_engines informal-ic3; set_prove_time_limit 30s\n\
         prove -property vac_dut.a_nonvac\n\
         prove -property vac_dut.a_dead_ant",
        vac_sv.display()
    ))
    .unwrap();
    {
        let sess = sh.session.borrow();
        let p_ok = sess
            .props
            .iter()
            .find(|p| p.name == "vac_dut.a_nonvac")
            .unwrap();
        let p_vac = sess
            .props
            .iter()
            .find(|p| p.name == "vac_dut.a_dead_ant")
            .unwrap();
        assert_eq!(p_ok.status.word(), "proven");
        assert_eq!(p_ok.vacuity, Some(Vacuity::NonVacuous));
        assert!(p_ok.witness_trace.is_some(), "witness VCD must be emitted for non-vacuous proof");
        assert_eq!(p_vac.status.word(), "proven");
        assert_eq!(p_vac.vacuity, Some(Vacuity::Vacuous));
    }
    assert!(verify_certifaiger_dir(&cdir_clean) >= 1);

    // 2. Automated over-constraint detection A: contradictory assumptions conflict core +
    //    `Vacuity::VacuousEnvironment` flagging a bogus proof of `a_cnt_small`!
    let sh_conf = Shell::new(Session::new(eng.clone(), dir.join("work_conf")), Flavor::Jg);
    sh_conf
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top vac_dut\n\
             clock clk; reset -expression {{rst}}\n\
             assume -name m_bystander {{rst |-> en}}\n\
             assume -name m_always_en {{en}}\n\
             assume -name m_stop_at_2 {{(cnt_q == 3'd2) |-> !en}}\n\
             prove -property vac_dut.a_cnt_small",
            vac_sv.display()
        ))
        .unwrap();
    {
        let sess = sh_conf.session.borrow();
        let env = sess.environment.as_ref().expect("environment check ran");
        assert!(env.conflict(), "contradictory assumptions must flag conflict: {env:?}");
        assert_eq!(env.conflict_set, ["m_always_en", "m_stop_at_2"]);
        let p = sess
            .props
            .iter()
            .find(|p| p.name == "vac_dut.a_cnt_small")
            .unwrap();
        assert_eq!(p.status.word(), "proven");
        assert_eq!(
            p.vacuity,
            Some(Vacuity::VacuousEnvironment),
            "proof under conflicting assumptions must be flagged VacuousEnvironment"
        );
    }
    assert_eq!(
        sh_conf.eval("check_assumptions -depth 20 -conflict").unwrap(),
        "m_always_en m_stop_at_2"
    );

    // 3. Automated over-constraint detection B: reachable dead-state / trap-state detection
    //    via 2QBF (`dead_end_now` / `check_assumptions -dead_end`)!
    //    Here `m_no_exit` allows stepping from `cnt_q == 0` -> `1` -> `2` (so finite traces exist
    //    if `en == 0`), YET once `en` takes `cnt_q` to `2`, state `cnt_q == 2` traps ALL next inputs!
    let sh_dead = Shell::new(Session::new(eng.clone(), dir.join("work_dead")), Flavor::Jg);
    sh_dead
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top vac_dut\n\
             clock clk; reset -expression {{rst}}\n\
             assume -name m_trap_at_2 {{(cnt_q != 3'd2) || (en && !en)}}",
            vac_sv.display()
        ))
        .unwrap();
    let dead = sh_dead
        .session
        .borrow_mut()
        .dead_end_now(8)
        .expect("2QBF dead-end check must succeed");
    assert!(
        dead.is_some(),
        "2QBF dead-end detector must flag reachable trap state at cnt_q == 2"
    );
    // Clean environment with no trap state returns `None`:
    sh_dead.eval("assume -disable m_trap_at_2").unwrap();
    let clean_dead = sh_dead.session.borrow_mut().dead_end_now(6).unwrap();
    assert!(clean_dead.is_none(), "clean environment must have no dead-end trap state");

    // 4. Automated over-constraint detection C: unsatisfiable Buchi fairness via `l2s`
    //    (`check_assumptions -live -conflict` -> `Fairness::Vacuous`)!
    let sh_fair = Shell::new(Session::new(eng, dir.join("work_fair_vac")), Flavor::Jg);
    sh_fair
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top vac_dut\n\
             clock clk; reset -expression {{rst}}\n\
             assume -name m_fair_req {{s_eventually req}}\n\
             assume -name m_no_req {{!req}}\n\
             assume -name m_extra {{en || !en}}",
            vac_sv.display()
        ))
        .unwrap();
    assert_eq!(sh_fair.eval("check_assumptions -live").unwrap(), "vacuous");
    let fair_env = sh_fair.session.borrow_mut().fairness_now(true).unwrap();
    assert_eq!(fair_env.verdict, Fairness::Vacuous);
    assert!(
        fair_env.conflict_set.iter().any(|n| n == "m_fair_req")
            && fair_env.conflict_set.iter().any(|n| n == "m_no_req"),
        "fairness conflict core must isolate contradictory fairness & safety assumptions: {:?}",
        fair_env.conflict_set
    );
}
