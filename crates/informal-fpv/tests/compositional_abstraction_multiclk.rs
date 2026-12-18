//! Integration tests for compositional assume-guarantee verification, sound
//! over-approximation abstractions (blackbox, cutpoint, counter, and SRAM memory
//! abstractions with CEX concretization), and multi-clock / CDC / RDC formal
//! verification across bounded CEX replay, unbounded IC3/PDR, liveness-to-safety
//! or SEC miter, and Certifaiger / trace witness certification modes.

use informal_engine::{Certificate, CheckRequest, Engine, ModelFormat, RunContext, Verdict};
use informal_fpv::ag::{analyze_composition, AgBlock, AgBlockStatus, AgState, AgVerdict};
use informal_fpv::complexity::{concretize_cex_on_concrete_model, CexConcretization};
use informal_fpv::sec::SecStatus;
use informal_fpv::{Flavor, Session, Shell, Status};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "informal-comp-abs-mclk-{tag}-{}-{n}",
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

fn find_certifaiger() -> Option<PathBuf> {
    if let Ok(dir) = std::env::var("INFORMAL_TOOLS_DIR") {
        let p = PathBuf::from(dir).join("certifaiger/bin/certifaiger");
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

/// Verifies every emitted `certifaiger` witness circuit in `cert_dir`:
/// 1. Parses `<name>.cert.json` summary (`verdict == "safe"`, `checker == "certifaiger"`).
/// 2. Parses both `<model.aig>` and `<cert.aig>` as valid AIGER circuits.
/// 3. When `certifaiger` binary is installed under `INFORMAL_TOOLS_DIR`, runs
///    `certifaiger <model.aig> <cert.aig> <check.aig>` and verifies that the
///    generated combinational check circuit `<check.aig>` is UNSAT via CaDiCaL.
fn verify_certifaiger_dir(cert_dir: &Path) -> usize {
    let summaries = informal_bmc::certificate::summaries(cert_dir)
        .expect("certificate summaries must be readable");
    let mut verified_safe = 0usize;
    for (_, sum) in summaries {
        if sum.verdict != "safe" {
            continue;
        }
        if sum.checker.is_none() {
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
        let parsed_cert = informal_aig::load(&cert_file).expect("valid AIGER witness circuit");
        assert!(!parsed_cert.bads.is_empty());

        if let Some(cf) = find_certifaiger() {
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
            // Verify certifaiger's generated combinational obligation circuit is UNSAT.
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
// Domain 1: Compositional Assume-Guarantee Contracts
// ============================================================================

#[test]
fn ag_contract_rejects_cycles_and_proves_acyclic_and_stratified_unbounded() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("ag_cycles_ic3");

    // 1. Static circular-assumption rejection: self-loop, 2-block, and 3-block combinational cycles.
    let mk = |name: &str, assumes: &[&str], guarantees: &[&str], reg: bool| AgBlock {
        name: name.into(),
        files: vec![],
        top: name.into(),
        clock: "clk".into(),
        reset: "!rst_n".into(),
        assumes: assumes.iter().map(|s| (*s).into()).collect(),
        guarantees: guarantees.iter().map(|s| (*s).into()).collect(),
        registered_outputs: reg,
        status: AgBlockStatus::Unprocessed,
        certified_props: 0,
        traces: Vec::new(),
    };
    let mut self_cycle = AgState {
        blocks: vec![mk("ip_self", &["c_self"], &["c_self"], false)],
        ..Default::default()
    };
    assert!(matches!(
        analyze_composition(&mut self_cycle),
        Err(AgVerdict::CircularDependency { .. })
    ));

    let mut tri_cycle = AgState {
        blocks: vec![
            mk("ip_a", &["c_ca"], &["c_ab"], false),
            mk("ip_b", &["c_ab"], &["c_bc"], false),
            mk("ip_c", &["c_bc"], &["c_ca"], false),
        ],
        ..Default::default()
    };
    assert!(matches!(
        analyze_composition(&mut tri_cycle),
        Err(AgVerdict::CircularDependency { .. })
    ));

    // Undischarged assumption rejected.
    let mut missing_env = AgState {
        blocks: vec![mk("ip_cons", &["env_missing"], &["g_out"], true)],
        ..Default::default()
    };
    assert!(matches!(
        analyze_composition(&mut missing_env),
        Err(AgVerdict::UndischargedAssume { .. })
    ));

    // 2. Acyclic 3-IP pipeline (ip_prod -> ip_arb -> ip_cons) proved via unbounded IC3/PDR.
    let prod_sv = dir.join("ip_prod.sv");
    std::fs::write(
        &prod_sv,
        r#"
module ip_prod (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       req_in,
  output logic       valid_q,
  output logic [1:0] prio_q
);
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid_q <= 1'b0;
      prio_q  <= 2'd0;
    end else begin
      valid_q <= req_in;
      prio_q  <= req_in ? 2'd2 : 2'd0;
    end
  end
  a_prod_contract: assert property (@(posedge clk) disable iff (!rst_n)
    valid_q |-> (prio_q != 2'd3));
endmodule
"#,
    )
    .unwrap();

    let arb_sv = dir.join("ip_arb.sv");
    std::fs::write(
        &arb_sv,
        r#"
module ip_arb (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       valid_in,
  input  logic [1:0] prio_in,
  output logic       gnt_q,
  output logic [1:0] gnt_prio_q
);
  m_from_prod: assume property (@(posedge clk) disable iff (!rst_n)
    valid_in |-> (prio_in != 2'd3));

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      gnt_q      <= 1'b0;
      gnt_prio_q <= 2'd0;
    end else begin
      gnt_q      <= valid_in;
      gnt_prio_q <= valid_in ? prio_in : 2'd0;
    end
  end
  a_arb_contract: assert property (@(posedge clk) disable iff (!rst_n)
    gnt_q |-> (gnt_prio_q <= 2'd2));
endmodule
"#,
    )
    .unwrap();

    let cons_sv = dir.join("ip_cons.sv");
    std::fs::write(
        &cons_sv,
        r#"
module ip_cons (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       gnt_in,
  input  logic [1:0] gnt_prio_in,
  output logic       err_q
);
  m_from_arb: assume property (@(posedge clk) disable iff (!rst_n)
    gnt_in |-> (gnt_prio_in <= 2'd2));

  always_ff @(posedge clk) begin
    if (!rst_n)
      err_q <= 1'b0;
    else
      err_q <= gnt_in && (gnt_prio_in == 2'd3);
  end
  a_cons_no_err: assert property (@(posedge clk) disable iff (!rst_n) !err_q);
endmodule
"#,
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng.clone(), dir.join("work_ic3")), Flavor::Jg);
    sh.eval("set_engines informal-ic3; set_prove_time_limit 30s")
        .unwrap();
    sh.eval(&format!(
        "check_ag -env_assume ext_req\n\
         check_ag -add -block prod -files {{{}}} -top ip_prod -clock clk -reset {{!rst_n}} -assumes ext_req -guarantees prod_valid_prio -registered\n\
         check_ag -add -block arb  -files {{{}}} -top ip_arb  -clock clk -reset {{!rst_n}} -assumes prod_valid_prio -guarantees arb_gnt_prio -registered\n\
         check_ag -add -block cons -files {{{}}} -top ip_cons -clock clk -reset {{!rst_n}} -assumes arb_gnt_prio -guarantees cons_no_err -registered\n\
         check_ag -prove",
        prod_sv.display(),
        arb_sv.display(),
        cons_sv.display()
    ))
    .unwrap();
    {
        let s = sh.session.borrow();
        assert_eq!(s.ag.verdict, Some(AgVerdict::ComposedProven));
        assert_eq!(s.ag.edges.len(), 2);
        assert!(s.ag.stratified_cycles.is_empty());
        assert!(s
            .ag
            .blocks
            .iter()
            .all(|b| matches!(b.status, AgBlockStatus::Proven { props_proven: 1, .. })));
    }

    // Soundness check: BMC-only engine cannot certify unbounded `ComposedProven`.
    let sh_bmc = Shell::new(Session::new(eng.clone(), dir.join("work_bmc")), Flavor::Jg);
    sh_bmc
        .eval("set_engines informal-bmc; set_max_trace_length 4; set_prove_time_limit 15s")
        .unwrap();
    sh_bmc
        .eval(&format!(
            "check_ag -env_assume ext_req\n\
             check_ag -add -block prod -files {{{}}} -top ip_prod -clock clk -reset {{!rst_n}} -assumes ext_req -guarantees prod_valid_prio -registered\n\
             check_ag -prove",
            prod_sv.display()
        ))
        .unwrap();
    assert_eq!(
        sh_bmc.session.borrow().ag.verdict,
        Some(AgVerdict::Undetermined),
        "bounded BMC must never certify unbounded ComposedProven"
    );

    // 3. Induction-stratified cyclic contract (registered cut breaks combinational cycle).
    let mut sh_strat = Session::new(eng.clone(), dir.join("work_strat"));
    sh_strat.engine_filter = vec!["informal-ic3".into()];
    sh_strat.time_limit = Duration::from_secs(30);
    let tx_sv = dir.join("ip_tx.sv");
    std::fs::write(
        &tx_sv,
        r#"
module ip_tx (
  input  logic clk,
  input  logic rst_n,
  input  logic rx_ready,
  output logic tx_valid_q
);
  m_rx: assume property (@(posedge clk) disable iff (!rst_n) rx_ready || !rx_ready);
  always_ff @(posedge clk) begin
    if (!rst_n) tx_valid_q <= 1'b0;
    else        tx_valid_q <= rx_ready;
  end
  a_tx_safe: assert property (@(posedge clk) disable iff (!rst_n)
    !rx_ready |=> !tx_valid_q);
endmodule
"#,
    )
    .unwrap();
    let rx_sv = dir.join("ip_rx.sv");
    std::fs::write(
        &rx_sv,
        r#"
module ip_rx (
  input  logic clk,
  input  logic rst_n,
  input  logic tx_valid,
  output logic rx_ready
);
  m_tx: assume property (@(posedge clk) disable iff (!rst_n)
    !rx_ready |=> !tx_valid);
  assign rx_ready = !tx_valid;
  a_rx_safe: assert property (@(posedge clk) disable iff (!rst_n)
    !(tx_valid && rx_ready));
endmodule
"#,
    )
    .unwrap();
    sh_strat.ag.blocks.push(AgBlock {
        name: "tx".into(),
        files: vec![tx_sv],
        top: "ip_tx".into(),
        clock: "clk".into(),
        reset: "!rst_n".into(),
        assumes: vec!["rx_excl".into()],
        guarantees: vec!["tx_quiet_after_stall".into()],
        registered_outputs: true,
        status: AgBlockStatus::Unprocessed,
        certified_props: 0,
        traces: Vec::new(),
    });
    sh_strat.ag.blocks.push(AgBlock {
        name: "rx".into(),
        files: vec![rx_sv],
        top: "ip_rx".into(),
        clock: "clk".into(),
        reset: "!rst_n".into(),
        assumes: vec!["tx_quiet_after_stall".into()],
        guarantees: vec!["rx_excl".into()],
        registered_outputs: false,
        status: AgBlockStatus::Unprocessed,
        certified_props: 0,
        traces: Vec::new(),
    });
    let verdict = informal_fpv::ag::prove_all(&mut sh_strat, None).unwrap();
    assert_eq!(verdict, AgVerdict::ComposedProven);
    assert_eq!(sh_strat.ag.stratified_cycles.len(), 1);

    // 4. Vacuous block environment (contradictory local assumptions) must fail composition.
    let vac_sv = dir.join("ip_vac.sv");
    std::fs::write(
        &vac_sv,
        r#"
module ip_vac (
  input  logic clk,
  input  logic rst_n,
  input  logic sig,
  output logic out_q
);
  m_hi: assume property (@(posedge clk) disable iff (!rst_n) sig);
  m_lo: assume property (@(posedge clk) disable iff (!rst_n) !sig);
  always_ff @(posedge clk) out_q <= rst_n ? sig : 1'b0;
  a_vac: assert property (@(posedge clk) disable iff (!rst_n) out_q == 1'b0);
endmodule
"#,
    )
    .unwrap();
    let mut sh_vac = Session::new(eng, dir.join("work_vac"));
    sh_vac.time_limit = Duration::from_secs(20);
    sh_vac.ag.blocks.push(AgBlock {
        name: "vac".into(),
        files: vec![vac_sv],
        top: "ip_vac".into(),
        clock: "clk".into(),
        reset: "!rst_n".into(),
        assumes: vec![],
        guarantees: vec!["g_vac".into()],
        registered_outputs: true,
        status: AgBlockStatus::Unprocessed,
        certified_props: 0,
        traces: Vec::new(),
    });
    let vac_verdict = informal_fpv::ag::prove_all(&mut sh_vac, None).unwrap();
    assert!(
        matches!(vac_verdict, AgVerdict::BlockFailed { .. }),
        "vacuous contradictory block assumptions must fail composition, got {vac_verdict:?}"
    );
}

#[test]
fn ag_contract_bounded_cex_replay_l2s_and_certifaiger_witness() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("ag_cex_l2s_cert");

    let prod_sv = dir.join("prod.sv");
    std::fs::write(
        &prod_sv,
        r#"
module ag_prod (
  input  logic clk,
  input  logic rst_n,
  input  logic start,
  output logic busy_q
);
  always_ff @(posedge clk) begin
    if (!rst_n)      busy_q <= 1'b0;
    else if (busy_q) busy_q <= 1'b0;
    else if (start)  busy_q <= 1'b1;
  end
  a_pulse_bound: assert property (@(posedge clk) disable iff (!rst_n)
    busy_q |=> !busy_q);
  a_live_clear: assert property (@(posedge clk) disable iff (!rst_n)
    busy_q |-> s_eventually !busy_q);
endmodule
"#,
    )
    .unwrap();

    let cons_ok_sv = dir.join("cons_ok.sv");
    std::fs::write(
        &cons_ok_sv,
        r#"
module ag_cons (
  input  logic clk,
  input  logic rst_n,
  input  logic busy_in,
  output logic done_q
);
  m_prod_pulse: assume property (@(posedge clk) disable iff (!rst_n)
    busy_in |=> !busy_in);
  always_ff @(posedge clk) begin
    if (!rst_n) done_q <= 1'b0;
    else        done_q <= busy_in;
  end
  a_done_single: assert property (@(posedge clk) disable iff (!rst_n)
    done_q |=> !done_q);
endmodule
"#,
    )
    .unwrap();

    let cons_bug_sv = dir.join("cons_bug.sv");
    std::fs::write(
        &cons_bug_sv,
        r#"
module ag_cons (
  input  logic clk,
  input  logic rst_n,
  input  logic busy_in,
  output logic done_q
);
  m_prod_pulse: assume property (@(posedge clk) disable iff (!rst_n)
    busy_in |=> !busy_in);
  always_ff @(posedge clk) begin
    if (!rst_n)      done_q <= 1'b0;
    else if (busy_in) done_q <= 1'b1;
  end
  a_done_single: assert property (@(posedge clk) disable iff (!rst_n)
    done_q |=> !done_q);
endmodule
"#,
    )
    .unwrap();

    // 1. Bounded CEX replay mode: broken consumer fails with VCD trace recorded on AgBlock.
    let mut s_bug = Session::new(eng.clone(), dir.join("work_bug"));
    s_bug.time_limit = Duration::from_secs(20);
    s_bug.ag.blocks.push(AgBlock {
        name: "prod".into(),
        files: vec![prod_sv.clone()],
        top: "ag_prod".into(),
        clock: "clk".into(),
        reset: "!rst_n".into(),
        assumes: vec![],
        guarantees: vec!["pulse_single".into()],
        registered_outputs: true,
        status: AgBlockStatus::Unprocessed,
        certified_props: 0,
        traces: Vec::new(),
    });
    s_bug.ag.blocks.push(AgBlock {
        name: "cons".into(),
        files: vec![cons_bug_sv],
        top: "ag_cons".into(),
        clock: "clk".into(),
        reset: "!rst_n".into(),
        assumes: vec!["pulse_single".into()],
        guarantees: vec!["done_single".into()],
        registered_outputs: true,
        status: AgBlockStatus::Unprocessed,
        certified_props: 0,
        traces: Vec::new(),
    });
    let bug_verdict = informal_fpv::ag::prove_all(&mut s_bug, None).unwrap();
    assert_eq!(
        bug_verdict,
        AgVerdict::BlockFailed {
            blocks: vec!["cons".into()]
        }
    );
    assert!(
        !s_bug.ag.blocks[1].traces.is_empty(),
        "failed AG block must emit a replayed VCD trace"
    );
    let trace_rel = &s_bug.ag.blocks[1].traces[0];
    let trace_full = s_bug.workdir.join("check_ag/cons").join(trace_rel);
    assert!(
        trace_full.is_file() || Path::new(trace_rel).is_file(),
        "VCD counterexample trace must exist on disk: {trace_rel}"
    );

    // 2. Compositional liveness (l2s) + Certifaiger witness certification on healthy blocks.
    let cert_root = dir.join("certs");
    let mut s_ok = Session::new(eng.clone(), dir.join("work_ok"));
    s_ok.time_limit = Duration::from_secs(30);
    s_ok.certificates = Some(cert_root.clone());
    s_ok.ag.blocks.push(AgBlock {
        name: "prod".into(),
        files: vec![prod_sv.clone()],
        top: "ag_prod".into(),
        clock: "clk".into(),
        reset: "!rst_n".into(),
        assumes: vec![],
        guarantees: vec!["pulse_single".into()],
        registered_outputs: true,
        status: AgBlockStatus::Unprocessed,
        certified_props: 0,
        traces: Vec::new(),
    });
    s_ok.ag.blocks.push(AgBlock {
        name: "cons".into(),
        files: vec![cons_ok_sv.clone()],
        top: "ag_cons".into(),
        clock: "clk".into(),
        reset: "!rst_n".into(),
        assumes: vec!["pulse_single".into()],
        guarantees: vec!["done_single".into()],
        registered_outputs: true,
        status: AgBlockStatus::Unprocessed,
        certified_props: 0,
        traces: Vec::new(),
    });
    let ok_verdict = informal_fpv::ag::prove_all(&mut s_ok, None).unwrap();
    assert_eq!(ok_verdict, AgVerdict::ComposedProven);
    // Verify Certifaiger witness certificates for both blocks (including l2s liveness proof!).
    assert!(verify_certifaiger_dir(&cert_root.join("ag/prod")) >= 1);
    assert!(verify_certifaiger_dir(&cert_root.join("ag/cons")) >= 1);

    // 3. SEC miter comparing composed top-level module against monolithic reference.
    let composed_sv = dir.join("composed_top.sv");
    std::fs::write(
        &composed_sv,
        r#"
module ag_prod_m (
  input  logic clk, rst_n, start,
  output logic busy_q
);
  always_ff @(posedge clk) begin
    if (!rst_n)      busy_q <= 1'b0;
    else if (busy_q) busy_q <= 1'b0;
    else if (start)  busy_q <= 1'b1;
  end
endmodule
module ag_cons_m (
  input  logic clk, rst_n, busy_in,
  output logic done_q
);
  always_ff @(posedge clk) begin
    if (!rst_n) done_q <= 1'b0;
    else        done_q <= busy_in;
  end
endmodule
module top_sys (
  input  logic clk, rst_n, start,
  output logic done_q
);
  logic busy;
  ag_prod_m u_p (.clk(clk), .rst_n(rst_n), .start(start), .busy_q(busy));
  ag_cons_m u_c (.clk(clk), .rst_n(rst_n), .busy_in(busy), .done_q(done_q));
endmodule
"#,
    )
    .unwrap();
    let mono_sv = dir.join("mono_top.sv");
    std::fs::write(
        &mono_sv,
        r#"
module top_sys (
  input  logic clk, rst_n, start,
  output logic done_q
);
  logic busy_q;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      busy_q <= 1'b0;
      done_q <= 1'b0;
    end else begin
      busy_q <= busy_q ? 1'b0 : start;
      done_q <= busy_q;
    end
  end
endmodule
"#,
    )
    .unwrap();
    let sh_sec = Shell::new(Session::new(eng, dir.join("work_sec")), Flavor::Jg);
    sh_sec
        .eval(&format!(
            "check_sec -setup -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove",
            mono_sv.display(),
            composed_sv.display()
        ))
        .unwrap();
    assert_eq!(sh_sec.session.borrow().sec.checks[0].status, SecStatus::Proven);
}

// ============================================================================
// Domain 2: Blackbox Sub-Modules & Internal Signal Cutpoint Abstraction
// ============================================================================

#[test]
fn blackbox_cutpoint_soundness_ic3_and_certifaiger_witness() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("bbox_cut_ic3_cert");

    let sv = dir.join("bbox_design.sv");
    std::fs::write(
        &sv,
        r#"
module heavy_alu (
  input  logic [7:0] x,
  input  logic [7:0] y,
  output logic [7:0] z
);
  assign z = (x * y) & 8'hFE; // always even!
endmodule

module top_ctrl (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       en,
  input  logic [7:0] a,
  input  logic [7:0] b,
  output logic       valid_q,
  output logic [7:0] res_q
);
  logic [7:0] alu_out;
  logic [7:0] mid_bus;
  heavy_alu u_alu (.x(a), .y(b), .z(alu_out));
  assign mid_bus = alu_out | 8'h02;

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid_q <= 1'b0;
      res_q   <= 8'd0;
    end else if (en) begin
      valid_q <= 1'b1;
      res_q   <= mid_bus;
    end else begin
      valid_q <= 1'b0;
    end
  end

  // Control invariant independent of ALU internals: holds under -bbox_m and stopat mid_bus!
  a_ctrl_ok: assert property (@(posedge clk) disable iff (!rst_n)
    !en |=> !valid_q);
  // Datapath invariant relying on ALU always producing an even output (bit 0 == 0):
  a_alu_even: assert property (@(posedge clk) disable iff (!rst_n)
    valid_q |-> (res_q[0] == 1'b0));
endmodule
"#,
    )
    .unwrap();

    // 1. Abstract model with blackboxed `heavy_alu` + `stopat mid_bus`:
    //    `a_ctrl_ok` MUST prove unbounded via IC3/PDR and emit a valid Certifaiger witness.
    let abs_certs = dir.join("certs_abs");
    let mut s_abs = Session::new(eng.clone(), dir.join("work_abs"));
    s_abs.certificates = Some(abs_certs.clone());
    let sh_abs = Shell::new(s_abs, Flavor::Jg);
    sh_abs
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top top_ctrl -bbox_m heavy_alu\n\
             clock clk; reset {{!rst_n}}\n\
             stopat mid_bus\n\
             set_engines informal-ic3; set_prove_time_limit 30s\n\
             prove -property top_ctrl.a_ctrl_ok",
            sv.display()
        ))
        .unwrap();
    assert_eq!(prop_status(&sh_abs, "top_ctrl.a_ctrl_ok").word(), "proven");
    assert!(
        verify_certifaiger_dir(&abs_certs) >= 1,
        "blackbox + cutpoint proof must emit a Certifaiger-checked witness"
    );

    // 2. Soundness theorem check (`abstract PROOF => concrete PROOF`):
    //    Concrete model (no blackbox, no stopat) also proves BOTH `a_ctrl_ok` and `a_alu_even`!
    let conc_certs = dir.join("certs_conc");
    let mut s_conc = Session::new(eng, dir.join("work_conc"));
    s_conc.certificates = Some(conc_certs.clone());
    let sh_conc = Shell::new(s_conc, Flavor::Jg);
    sh_conc
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top top_ctrl\n\
             clock clk; reset {{!rst_n}}\n\
             set_engines informal-ic3; set_prove_time_limit 30s\n\
             prove -all",
            sv.display()
        ))
        .unwrap();
    assert_eq!(prop_status(&sh_conc, "top_ctrl.a_ctrl_ok").word(), "proven");
    assert_eq!(
        prop_status(&sh_conc, "top_ctrl.a_alu_even").word(),
        "proven"
    );
    assert!(verify_certifaiger_dir(&conc_certs) >= 2);
}

#[test]
fn blackbox_cutpoint_cex_concretization_spurious_vs_genuine_and_sec_miter() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("bbox_cut_concretize");

    let sv = dir.join("concretize_dut.sv");
    std::fs::write(
        &sv,
        r#"
module helper_even (
  input  logic [3:0] x,
  output logic [3:0] y
);
  assign y = {x[2:0], 1'b0}; // always even
endmodule

module concretize_dut (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       go,
  input  logic       inject_bug,
  input  logic [3:0] din,
  output logic       valid_q,
  output logic [3:0] dout_q
);
  logic [3:0] even_val;
  helper_even u_even (.x(din), .y(even_val));

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid_q <= 1'b0;
      dout_q  <= 4'd0;
    end else if (go) begin
      valid_q <= 1'b1;
      dout_q  <= inject_bug ? 4'hF : even_val;
    end else begin
      valid_q <= 1'b0;
    end
  end

  // Property 1: holds on concrete design when `!inject_bug`, fails spuriously under -bbox_m helper_even!
  a_even_when_clean: assert property (@(posedge clk) disable iff (!rst_n)
    (go && !inject_bug) |=> (dout_q[0] == 1'b0));
  // Property 2: genuinely buggy on BOTH abstract and concrete designs when `inject_bug` is asserted!
  a_always_even_buggy: assert property (@(posedge clk) disable iff (!rst_n)
    valid_q |-> (dout_q[0] == 1'b0));
  // Property 3: liveness property preserved under blackbox abstraction (l2s)!
  a_live_idle: assert property (@(posedge clk) disable iff (!rst_n)
    (!go) |-> s_eventually !valid_q);
endmodule
"#,
    )
    .unwrap();

    // Concrete session to obtain unmodified concrete single-target Btor2 models.
    let sh_conc = Shell::new(Session::new(eng.clone(), dir.join("work_conc")), Flavor::Jg);
    sh_conc
        .eval(&format!(
            "analyze -sv12 {{{}}}; elaborate -top concretize_dut; clock clk; reset {{!rst_n}}",
            sv.display()
        ))
        .unwrap();

    // Abstract session with `-bbox_m helper_even` (blackbox turns `even_val` into unconstrained input).
    let sh_abs = Shell::new(Session::new(eng.clone(), dir.join("work_abs")), Flavor::Jg);
    sh_abs
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top concretize_dut -bbox_m helper_even\n\
             clock clk; reset {{!rst_n}}; set_prove_time_limit 20s\n\
             prove -all",
            sv.display()
        ))
        .unwrap();

    // 1. Spurious abstract CEX on `a_even_when_clean`:
    //    Abstract model produces a CEX, which `concretize_cex_on_concrete_model` classifies as Spurious!
    assert_eq!(
        prop_status(&sh_abs, "concretize_dut.a_even_when_clean").word(),
        "cex"
    );
    let (abs_btor_spur, abs_cert_spur) = {
        let s = sh_abs.session.borrow();
        let idx = s
            .props
            .iter()
            .position(|p| p.name == "concretize_dut.a_even_when_clean")
            .unwrap();
        (
            s.model_for(idx).unwrap(),
            s.props[idx].certificate.clone().expect("abstract CEX trace"),
        )
    };
    let conc_btor_spur = {
        let s = sh_conc.session.borrow();
        let idx = s
            .props
            .iter()
            .position(|p| p.name == "concretize_dut.a_even_when_clean")
            .unwrap();
        s.model_for(idx).unwrap()
    };
    let res_spur = concretize_cex_on_concrete_model(
        &abs_btor_spur,
        &abs_cert_spur,
        &conc_btor_spur,
        &eng,
        &dir.join("conc_spur"),
        Duration::from_secs(15),
    )
    .unwrap();
    assert!(
        matches!(res_spur, CexConcretization::Spurious { .. }),
        "blackbox CEX on a_even_when_clean must be detected as Spurious, got {res_spur:?}"
    );

    // 2. Genuine abstract CEX on `a_always_even_buggy`:
    //    Run with `stopat even_val` and force `inject_bug` bug path; concretization verifies
    //    `CexConcretization::Genuine` via `certify::replay_unsafe` on the concrete AIG!
    let sv_genuine = dir.join("genuine_dut.sv");
    std::fs::write(
        &sv_genuine,
        r#"
module sub_const (input logic [3:0] x, output logic [3:0] y);
  assign y = x + 4'd1;
endmodule
module genuine_dut (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       trig,
  input  logic [3:0] din,
  output logic       bad_flag_q,
  output logic [3:0] sub_q
);
  logic [3:0] sub_out;
  sub_const u_sub (.x(din), .y(sub_out));
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      bad_flag_q <= 1'b0;
      sub_q      <= 4'd0;
    end else begin
      bad_flag_q <= trig;
      sub_q      <= sub_out;
    end
  end
  a_no_bad_flag: assert property (@(posedge clk) disable iff (!rst_n) !bad_flag_q);
endmodule
"#,
    )
    .unwrap();
    let sh_g_conc = Shell::new(Session::new(eng.clone(), dir.join("work_gc")), Flavor::Jg);
    sh_g_conc
        .eval(&format!(
            "analyze -sv12 {{{}}}; elaborate -top genuine_dut; clock clk; reset {{!rst_n}}",
            sv_genuine.display()
        ))
        .unwrap();
    let sh_g_abs = Shell::new(Session::new(eng.clone(), dir.join("work_ga")), Flavor::Jg);
    sh_g_abs
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top genuine_dut -bbox_i u_sub\n\
             clock clk; reset {{!rst_n}}; stopat sub_out\n\
             prove -all",
            sv_genuine.display()
        ))
        .unwrap();
    assert_eq!(
        prop_status(&sh_g_abs, "genuine_dut.a_no_bad_flag").word(),
        "cex"
    );
    let (g_abs_btor, g_abs_cert) = {
        let s = sh_g_abs.session.borrow();
        let idx = s
            .props
            .iter()
            .position(|p| p.name == "genuine_dut.a_no_bad_flag")
            .unwrap();
        assert!(s.props[idx].trace.is_some(), "VCD trace must be emitted");
        (
            s.model_for(idx).unwrap(),
            s.props[idx].certificate.clone().expect("CEX certificate"),
        )
    };
    let g_conc_btor = {
        let s = sh_g_conc.session.borrow();
        let idx = s
            .props
            .iter()
            .position(|p| p.name == "genuine_dut.a_no_bad_flag")
            .unwrap();
        s.model_for(idx).unwrap()
    };
    let res_gen = concretize_cex_on_concrete_model(
        &g_abs_btor,
        &g_abs_cert,
        &g_conc_btor,
        &eng,
        &dir.join("conc_gen"),
        Duration::from_secs(15),
    )
    .unwrap();
    assert!(
        matches!(
            res_gen,
            CexConcretization::Genuine {
                certificate: Certificate::Trace { .. },
                ..
            }
        ),
        "genuine abstract CEX must concretize cleanly on concrete model: {res_gen:?}"
    );

    // 3. Liveness (`l2s`) preserved under blackbox abstraction: `a_live_idle` proven!
    assert_eq!(
        prop_status(&sh_abs, "concretize_dut.a_live_idle").word(),
        "proven"
    );

    // 4. SEC miter verifying concrete design vs structurally refactored submodule.
    let sv_ref = dir.join("ref_dut.sv");
    std::fs::write(
        &sv_ref,
        r#"
module concretize_dut (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       go,
  input  logic       inject_bug,
  input  logic [3:0] din,
  output logic       valid_q,
  output logic [3:0] dout_q
);
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid_q <= 1'b0;
      dout_q  <= 4'd0;
    end else if (go) begin
      valid_q <= 1'b1;
      dout_q  <= inject_bug ? 4'hF : (din << 1);
    end else begin
      valid_q <= 1'b0;
    end
  end
endmodule
"#,
    )
    .unwrap();
    let sh_sec = Shell::new(Session::new(eng, dir.join("work_sec_bbox")), Flavor::Jg);
    sh_sec
        .eval(&format!(
            "check_sec -setup -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove",
            sv.display(),
            sv_ref.display()
        ))
        .unwrap();
    assert!(
        sh_sec
            .session
            .borrow()
            .sec
            .checks
            .iter()
            .all(|c| c.status == SecStatus::Proven)
    );
}

// ============================================================================
// Domain 3: Counter Abstraction & SRAM Memory Abstraction
// ============================================================================

#[test]
fn counter_abstraction_soundness_concretization_ic3_l2s_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("counter_abs");

    // 12-bit watchdog counter (4096-cycle concrete timeout) abstracted with `-threshold 8`.
    let sv = dir.join("wdog.sv");
    std::fs::write(
        &sv,
        r#"
module wdog (
  input  logic        clk,
  input  logic        rst_n,
  input  logic        kick,
  input  logic        force_err,
  output logic        timeout_q,
  output logic        err_q
);
  logic [11:0] cnt;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      cnt       <= 12'd0;
      timeout_q <= 1'b0;
      err_q     <= 1'b0;
    end else begin
      if (kick) begin
        cnt       <= 12'd0;
        timeout_q <= 1'b0;
      end else if (cnt == 12'd8) begin
        timeout_q <= 1'b1;
      end else begin
        cnt <= cnt + 12'd1;
      end
      err_q <= force_err;
    end
  end

  // Safety invariant independent of fast-forward jumps: proves under counter abstraction AND concrete!
  a_bound_safe: assert property (@(posedge clk) disable iff (!rst_n)
    cnt <= 12'd8);
  // Property that fails spuriously under counter jump (assumes cnt increments by at most 1):
  a_step_by_one: assert property (@(posedge clk) disable iff (!rst_n)
    (!kick && cnt < 12'd8) |=> (cnt == $past(cnt) + 12'd1));
  // Genuine bug independent of counter jump (`force_err`):
  a_no_err_bug: assert property (@(posedge clk) disable iff (!rst_n) !err_q);
  // Liveness: if kick is never asserted, watchdog eventually times out!
  a_live_timeout: assert property (@(posedge clk) disable iff (!rst_n)
    (!kick) |-> s_eventually (timeout_q || kick));
endmodule
"#,
    )
    .unwrap();

    // 1. Abstract model (`abstract -counter cnt -threshold 8`) with IC3/PDR + Certifaiger.
    let cert_dir = dir.join("certs_cnt");
    let mut s_abs = Session::new(eng.clone(), dir.join("work_abs"));
    s_abs.certificates = Some(cert_dir.clone());
    let sh_abs = Shell::new(s_abs, Flavor::Jg);
    sh_abs
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top wdog\n\
             clock clk; reset {{!rst_n}}\n\
             abstract -counter cnt -threshold 8\n\
             set_engines informal-ic3; set_prove_time_limit 30s\n\
             prove -property wdog.a_bound_safe",
            sv.display()
        ))
        .unwrap();
    assert_eq!(prop_status(&sh_abs, "wdog.a_bound_safe").word(), "proven");
    assert!(verify_certifaiger_dir(&cert_dir) >= 1);

    // Concrete model also proves `a_bound_safe` (`abstract PROOF => concrete PROOF`) AND `a_step_by_one`!
    let sh_conc = Shell::new(Session::new(eng.clone(), dir.join("work_conc")), Flavor::Jg);
    sh_conc
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top wdog\n\
             clock clk; reset {{!rst_n}}; set_prove_time_limit 30s\n\
             prove -property wdog.a_bound_safe\n\
             prove -property wdog.a_step_by_one",
            sv.display()
        ))
        .unwrap();
    assert_eq!(prop_status(&sh_conc, "wdog.a_bound_safe").word(), "proven");
    assert_eq!(prop_status(&sh_conc, "wdog.a_step_by_one").word(), "proven");

    // 2. Spurious abstract CEX on `a_step_by_one` (uses abstract counter jump) vs
    //    Genuine abstract CEX on `a_no_err_bug` (`force_err`)!
    sh_abs
        .eval("set_engines informal-bmc; prove -property wdog.a_step_by_one; prove -property wdog.a_no_err_bug")
        .unwrap();
    assert_eq!(prop_status(&sh_abs, "wdog.a_step_by_one").word(), "cex");
    assert_eq!(prop_status(&sh_abs, "wdog.a_no_err_bug").word(), "cex");

    let (abs_spur_btor, abs_spur_cert, abs_gen_btor, abs_gen_cert) = {
        let s = sh_abs.session.borrow();
        let i1 = s
            .props
            .iter()
            .position(|p| p.name == "wdog.a_step_by_one")
            .unwrap();
        let i2 = s
            .props
            .iter()
            .position(|p| p.name == "wdog.a_no_err_bug")
            .unwrap();
        (
            s.model_for(i1).unwrap(),
            s.props[i1].certificate.clone().unwrap(),
            s.model_for(i2).unwrap(),
            s.props[i2].certificate.clone().unwrap(),
        )
    };
    let (conc_spur_btor, conc_gen_btor) = {
        let s = sh_conc.session.borrow();
        let i1 = s
            .props
            .iter()
            .position(|p| p.name == "wdog.a_step_by_one")
            .unwrap();
        let i2 = s
            .props
            .iter()
            .position(|p| p.name == "wdog.a_no_err_bug")
            .unwrap();
        (s.model_for(i1).unwrap(), s.model_for(i2).unwrap())
    };
    let spur = concretize_cex_on_concrete_model(
        &abs_spur_btor,
        &abs_spur_cert,
        &conc_spur_btor,
        &eng,
        &dir.join("conc_spur"),
        Duration::from_secs(15),
    )
    .unwrap();
    assert!(matches!(spur, CexConcretization::Spurious { .. }), "{spur:?}");

    let gen = concretize_cex_on_concrete_model(
        &abs_gen_btor,
        &abs_gen_cert,
        &conc_gen_btor,
        &eng,
        &dir.join("conc_gen"),
        Duration::from_secs(15),
    )
    .unwrap();
    assert!(matches!(gen, CexConcretization::Genuine { .. }), "{gen:?}");

    // 3. Liveness (`l2s`) under counter abstraction (fast-forward preserves `s_eventually`).
    let sh_live = Shell::new(Session::new(eng, dir.join("work_live")), Flavor::Jg);
    sh_live
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top wdog\n\
             clock clk; reset {{!rst_n}}\n\
             abstract -counter cnt -threshold 8\n\
             set_prove_time_limit 30s\n\
             prove -property wdog.a_live_timeout",
            sv.display()
        ))
        .unwrap();
    assert_eq!(
        prop_status(&sh_live, "wdog.a_live_timeout").word(),
        "proven"
    );
}

#[test]
fn sram_memory_abstraction_soundness_concretization_ic3_sec_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("sram_mem_abs");

    // 8,192-word (65,536-bit) SRAM (> BLAST_WORDS = 4096, kept as unblasted Sort::Array!).
    let sv_ok = dir.join("sram_8k.sv");
    std::fs::write(
        &sv_ok,
        r#"
module sram_8k (
  input  logic        clk,
  input  logic        rst_n,
  input  logic        we,
  input  logic [12:0] waddr,
  input  logic [7:0]  wdata,
  input  logic [12:0] raddr,
  output logic        wr_seen_q,
  output logic [7:0]  rdata
);
  logic [7:0] mem [0:8191];
  logic [12:0] last_addr_q;
  logic [7:0]  last_data_q;

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      wr_seen_q   <= 1'b0;
      last_addr_q <= 13'd0;
      last_data_q <= 8'd0;
    end else if (we) begin
      mem[waddr]  <= wdata;
      wr_seen_q   <= 1'b1;
      last_addr_q <= waddr;
      last_data_q <= wdata;
    end
  end
  assign rdata = mem[raddr];

  // Control-plane invariant (holds even under free-read `-bbox_a 64`):
  a_ctrl_seen: assert property (@(posedge clk) disable iff (!rst_n)
    we |=> wr_seen_q);

  // Read-after-write coherence invariant over ALL 8,192 addresses:
  // Fails spuriously under `-bbox_a 64`, PROVES UNBOUNDED under `abstract -memory mem -slots 1`!
  a_raw_coherent: assert property (@(posedge clk) disable iff (!rst_n)
    (wr_seen_q && (raddr == last_addr_q)) |-> (rdata == last_data_q));
endmodule
"#,
    )
    .unwrap();

    // 1. Free-read SRAM abstraction (`elaborate -bbox_a 64`):
    //    `a_ctrl_seen` PROVES, while `a_raw_coherent` yields a SPURIOUS abstract CEX!
    let sh_bbox_a = Shell::new(Session::new(eng.clone(), dir.join("work_bbox_a")), Flavor::Jg);
    sh_bbox_a
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top sram_8k -bbox_a 64\n\
             clock clk; reset {{!rst_n}}; set_prove_time_limit 30s\n\
             prove -all",
            sv_ok.display()
        ))
        .unwrap();
    assert_eq!(prop_status(&sh_bbox_a, "sram_8k.a_ctrl_seen").word(), "proven");
    assert_eq!(
        prop_status(&sh_bbox_a, "sram_8k.a_raw_coherent").word(),
        "cex"
    );

    // Concretize `-bbox_a` CEX on concrete 8192-word Sort::Array model -> detected as Spurious!
    let sh_conc = Shell::new(Session::new(eng.clone(), dir.join("work_conc")), Flavor::Jg);
    sh_conc
        .eval(&format!(
            "analyze -sv12 {{{}}}; elaborate -top sram_8k; clock clk; reset {{!rst_n}}",
            sv_ok.display()
        ))
        .unwrap();
    let (bbox_btor, bbox_cert) = {
        let s = sh_bbox_a.session.borrow();
        let idx = s
            .props
            .iter()
            .position(|p| p.name == "sram_8k.a_raw_coherent")
            .unwrap();
        (s.model_for(idx).unwrap(), s.props[idx].certificate.clone().unwrap())
    };
    let conc_btor = {
        let s = sh_conc.session.borrow();
        let idx = s
            .props
            .iter()
            .position(|p| p.name == "sram_8k.a_raw_coherent")
            .unwrap();
        s.model_for(idx).unwrap()
    };
    let res_spur = concretize_cex_on_concrete_model(
        &bbox_btor,
        &bbox_cert,
        &conc_btor,
        &eng,
        &dir.join("conc_sram_spur"),
        Duration::from_secs(20),
    )
    .unwrap();
    assert!(
        matches!(res_spur, CexConcretization::Spurious { .. }),
        "free-read -bbox_a RAW CEX must be detected as Spurious on concrete 8K SRAM: {res_spur:?}"
    );

    // 2. Reduced-address / tracked-address sound SRAM abstraction (`abstract -memory mem -slots 1`):
    //    Turns the 65,536-bit `Sort::Array` into 21 state bits (pure BitVec!) so `informal-ic3`
    //    PROVES `a_raw_coherent` UNBOUNDED and emits a Certifaiger witness circuit!
    let cert_dir = dir.join("certs_sram");
    let mut s_mem = Session::new(eng.clone(), dir.join("work_mem_abs"));
    s_mem.certificates = Some(cert_dir.clone());
    let sh_mem = Shell::new(s_mem, Flavor::Jg);
    sh_mem
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top sram_8k\n\
             clock clk; reset {{!rst_n}}\n\
             abstract -memory mem -slots 1\n\
             set_engines informal-ic3; set_prove_time_limit 30s\n\
             prove -all",
            sv_ok.display()
        ))
        .unwrap();
    assert_eq!(prop_status(&sh_mem, "sram_8k.a_ctrl_seen").word(), "proven");
    assert_eq!(
        prop_status(&sh_mem, "sram_8k.a_raw_coherent").word(),
        "proven"
    );
    assert!(
        verify_certifaiger_dir(&cert_dir) >= 2,
        "tracked-address SRAM abstraction proofs must pass Certifaiger"
    );

    // 3. Genuine SRAM bug (corrupted write data `wdata ^ 8'h01`):
    //    Fails on tracked-address abstract model AND concretizes as Genuine on concrete 8K SRAM!
    let sv_bug = dir.join("sram_8k_bug.sv");
    std::fs::write(
        &sv_bug,
        r#"
module sram_8k_bug (
  input  logic        clk,
  input  logic        rst_n,
  input  logic        we,
  input  logic [12:0] waddr,
  input  logic [7:0]  wdata,
  input  logic [12:0] raddr,
  output logic        wr_seen_q,
  output logic [7:0]  rdata
);
  logic [7:0] mem [0:8191];
  logic [12:0] last_addr_q;
  logic [7:0]  last_data_q;

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      wr_seen_q   <= 1'b0;
      last_addr_q <= 13'd0;
      last_data_q <= 8'd0;
    end else if (we) begin
      mem[waddr]  <= wdata ^ 8'h01; // genuine write-corruption bug!
      wr_seen_q   <= 1'b1;
      last_addr_q <= waddr;
      last_data_q <= wdata;
    end
  end
  assign rdata = mem[raddr];

  a_raw_coherent: assert property (@(posedge clk) disable iff (!rst_n)
    (wr_seen_q && (raddr == last_addr_q)) |-> (rdata == last_data_q));
endmodule
"#,
    )
    .unwrap();
    let sh_bug_abs = Shell::new(Session::new(eng.clone(), dir.join("work_bug_abs")), Flavor::Jg);
    sh_bug_abs
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top sram_8k_bug\n\
             clock clk; reset {{!rst_n}}\n\
             abstract -memory mem -slots 1\n\
             prove -all",
            sv_bug.display()
        ))
        .unwrap();
    assert_eq!(
        prop_status(&sh_bug_abs, "sram_8k_bug.a_raw_coherent").word(),
        "cex"
    );
    let sh_bug_conc = Shell::new(Session::new(eng.clone(), dir.join("work_bug_conc")), Flavor::Jg);
    sh_bug_conc
        .eval(&format!(
            "analyze -sv12 {{{}}}; elaborate -top sram_8k_bug; clock clk; reset {{!rst_n}}",
            sv_bug.display()
        ))
        .unwrap();
    let (bug_abs_btor, bug_abs_cert) = {
        let s = sh_bug_abs.session.borrow();
        (s.model_for(0).unwrap(), s.props[0].certificate.clone().unwrap())
    };
    let bug_conc_btor = sh_bug_conc.session.borrow().model_for(0).unwrap();
    let res_gen = concretize_cex_on_concrete_model(
        &bug_abs_btor,
        &bug_abs_cert,
        &bug_conc_btor,
        &eng,
        &dir.join("conc_sram_gen"),
        Duration::from_secs(20),
    )
    .unwrap();
    assert!(
        matches!(res_gen, CexConcretization::Genuine { .. }),
        "genuine SRAM write-corruption CEX must concretize on concrete 8K SRAM: {res_gen:?}"
    );

    // 4. SEC miter on small SRAM wrapper verifying equivalent read-mux refactoring.
    let sram_s1 = dir.join("sram_s1.sv");
    std::fs::write(
        &sram_s1,
        r#"
module sram_small (
  input  logic       clk, rst_n, we,
  input  logic [1:0] wa, ra,
  input  logic [3:0] wd,
  output logic [3:0] rd
);
  logic [3:0] mem [0:3];
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      mem[0] <= 4'd0; mem[1] <= 4'd0; mem[2] <= 4'd0; mem[3] <= 4'd0;
    end else if (we) begin
      mem[wa] <= wd;
    end
  end
  assign rd = mem[ra];
endmodule
"#,
    )
    .unwrap();
    let sram_s2 = dir.join("sram_s2.sv");
    std::fs::write(
        &sram_s2,
        r#"
module sram_small (
  input  logic       clk, rst_n, we,
  input  logic [1:0] wa, ra,
  input  logic [3:0] wd,
  output logic [3:0] rd
);
  logic [3:0] r0, r1, r2, r3;
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      r0 <= 4'd0; r1 <= 4'd0; r2 <= 4'd0; r3 <= 4'd0;
    end else if (we) begin
      if (wa == 2'd0) r0 <= wd;
      if (wa == 2'd1) r1 <= wd;
      if (wa == 2'd2) r2 <= wd;
      if (wa == 2'd3) r3 <= wd;
    end
  end
  assign rd = (ra == 2'd0) ? r0 : (ra == 2'd1) ? r1 : (ra == 2'd2) ? r2 : r3;
endmodule
"#,
    )
    .unwrap();
    let sh_sec = Shell::new(Session::new(eng, dir.join("work_sram_sec")), Flavor::Jg);
    sh_sec
        .eval(&format!(
            "check_sec -setup -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove",
            sram_s1.display(),
            sram_s2.display()
        ))
        .unwrap();
    assert_eq!(sh_sec.session.borrow().sec.checks[0].status, SecStatus::Proven);
}

// ============================================================================
// Domain 4: Multi-Clock Ratio/Phase, Reset/$initstate Alignment, & CDC/RDC
// ============================================================================

#[test]
fn multiclock_ratio_phase_reset_initstate_ic3_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("multiclk_ratio_phase");

    let sv = dir.join("mclk_ratio.sv");
    std::fs::write(
        &sv,
        r#"
module mclk_ratio (
  input  logic clk_fast,
  input  logic clk_slow,
  input  logic rst,
  output logic [3:0] f_cnt,
  output logic [3:0] s_cnt
);
  always_ff @(posedge clk_fast) if (rst) f_cnt <= 4'd0; else f_cnt <= f_cnt + 4'd1;
  always_ff @(posedge clk_slow) if (rst) s_cnt <= 4'd0; else s_cnt <= s_cnt + 4'd1;

  a_slow_step: assert property (@(posedge clk_slow) disable iff (rst)
    1'b1 |=> s_cnt == ($past(s_cnt) + 4'd1));
  a_wrong_fast_on_slow: assert property (@(posedge clk_slow) disable iff (rst)
    1'b1 |=> f_cnt == ($past(f_cnt) + 4'd1));
endmodule
"#,
    )
    .unwrap();

    // 1. Rational 2:1 clock ratio with phase 0 vs phase 1, proved via IC3/PDR + Certifaiger.
    let cert_p0 = dir.join("certs_p0");
    let mut s_p0 = Session::new(eng.clone(), dir.join("work_p0"));
    s_p0.certificates = Some(cert_p0.clone());
    let sh_p0 = Shell::new(s_p0, Flavor::Jg);
    sh_p0
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top mclk_ratio\n\
             clock clk_fast\n\
             clock clk_slow -factor 2 -phase 0\n\
             reset -expression {{rst}}\n\
             assert -name a_phase0_rel {{((s_cnt - 4'd1) << 1) == (f_cnt & 4'hE)}}\n\
             assert -name a_phase1_rel {{(s_cnt << 1) == (f_cnt + {{3'b0, f_cnt[0]}})}}\n\
             set_engines informal-ic3; set_prove_time_limit 30s\n\
             prove -property a_phase0_rel\n\
             prove -property mclk_ratio.a_slow_step\n\
             set_engines informal-bmc\n\
             prove -property a_phase1_rel\n\
             prove -property mclk_ratio.a_wrong_fast_on_slow",
            sv.display()
        ))
        .unwrap();
    assert_eq!(prop_status(&sh_p0, "a_phase0_rel").word(), "proven");
    assert_eq!(prop_status(&sh_p0, "mclk_ratio.a_slow_step").word(), "proven");
    assert_eq!(prop_status(&sh_p0, "a_phase1_rel").word(), "cex");
    assert_eq!(
        prop_status(&sh_p0, "mclk_ratio.a_wrong_fast_on_slow").word(),
        "cex"
    );
    assert!(verify_certifaiger_dir(&cert_p0) >= 2);

    // Phase 1 flips which relation holds!
    let sh_p1 = Shell::new(Session::new(eng.clone(), dir.join("work_p1")), Flavor::Jg);
    sh_p1
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top mclk_ratio\n\
             clock clk_fast\n\
             clock clk_slow -factor 2 -phase 1\n\
             reset -expression {{rst}}\n\
             assert -name a_phase0_rel {{((s_cnt - 4'd1) << 1) == (f_cnt & 4'hE)}}\n\
             assert -name a_phase1_rel {{(s_cnt << 1) == (f_cnt + {{3'b0, f_cnt[0]}})}}\n\
             prove -all",
            sv.display()
        ))
        .unwrap();
    assert_eq!(prop_status(&sh_p1, "a_phase0_rel").word(), "cex");
    assert_eq!(prop_status(&sh_p1, "a_phase1_rel").word(), "proven");

    // 2. Explicit reset-sequence vs cycle-0 `$initstate`-aligned initial-state checks.
    let init_sv = dir.join("reset_init_align.sv");
    std::fs::write(
        &init_sv,
        r#"
module reset_init_align (
  input  logic clk,
  input  logic rst,
  input  logic en,
  output logic [3:0] cnt
);
  initial begin
    cnt = 4'd0;
    a_init_zero: assert (cnt == 4'd0);
  end
  always_ff @(posedge clk) begin
    if (rst) cnt <= 4'd0;
    else if (en && cnt < 4'd10) cnt <= cnt + 4'd1;
  end
  a_post_reset_bound: assert property (@(posedge clk) disable iff (rst) cnt <= 4'd10);
endmodule
"#,
    )
    .unwrap();
    let cert_init = dir.join("certs_init");
    let mut s_init = Session::new(eng, dir.join("work_init"));
    s_init.certificates = Some(cert_init.clone());
    let sh_init = Shell::new(s_init, Flavor::Jg);
    sh_init
        .eval(&format!(
            "set_lowering verify_initial_checks on\n\
             analyze -sv12 {{{}}}\n\
             elaborate -top reset_init_align\n\
             clock clk; reset -expression {{rst}}\n\
             set_engines informal-ic3; set_prove_time_limit 30s\n\
             prove -all",
            init_sv.display()
        ))
        .unwrap();
    assert_eq!(
        prop_status(&sh_init, "reset_init_align.a_init_zero").word(),
        "proven"
    );
    assert_eq!(
        prop_status(&sh_init, "reset_init_align.a_post_reset_bound").word(),
        "proven"
    );
    assert!(verify_certifaiger_dir(&cert_init) >= 2);
}

#[test]
fn cdc_rdc_metastability_injection_bounded_cex_ic3_l2s_and_certifaiger() {
    let Some(eng) = core_engines() else { return };
    let dir = temp_dir("cdc_rdc_meta");

    // Asynchronous multi-clock CDC + RDC formal model with arbitrary relative clock-tick
    // interleaving (`src_tick` and `dst_tick` free primary inputs -> every possible
    // irrational/asynchronous ratio and phase!) and explicit metastability injection:
    // - When `src_pulse` toggles on `src_tick` across the clock boundary, the first
    //   destination flop may sample a nondeterministic metastability value (`meta_val`)
    //   instead of the clean source value; the second FF (`sync2_q`) resolves metastability
    //   when the source holds its request stable until acknowledged (2-phase handshake).
    // - Unsynchronized direct crossing (`unsync_dst_q`) observes metastability directly -> CEX!
    // - Unsynchronized RDC (`rdc_unsync_q` fed by async-reset domain without reset sync) -> CEX!
    // - Synchronized 2-FF RDC (`rdc_sync2_q`) with destination reset release -> PROVEN!
    let sv = dir.join("async_cdc_rdc.sv");
    std::fs::write(
        &sv,
        r#"
module async_cdc_rdc (
  input  logic clk,
  input  logic rst_n,
  input  logic src_tick,
  input  logic dst_tick,
  input  logic meta_cdc,
  input  logic meta_rdc,
  input  logic send_req,
  input  logic src_local_rst,
  output logic hs_err_sync,
  output logic hs_err_unsync,
  output logic rdc_glitch_unsync,
  output logic rdc_glitch_sync
);
  // 2-phase (toggle) CDC handshake with 2-FF synchronizers in both directions.
  logic src_req_q, src_req_prev_q;
  logic dst_sync1_q, dst_sync2_q, dst_ack_q, dst_ack_prev_q;
  logic src_ack_s1_q, src_ack_s2_q;
  logic unsync_dst_q;

  wire src_req_changed = (src_req_q != src_req_prev_q);
  wire dst_ack_changed = (dst_ack_q != dst_ack_prev_q);

  // Source domain (advances on arbitrary `src_tick`):
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      src_req_q      <= 1'b0;
      src_req_prev_q <= 1'b0;
      src_ack_s1_q   <= 1'b0;
      src_ack_s2_q   <= 1'b0;
    end else begin
      // Track actual single-step edge transitions of `src_req_q` (metastability window).
      src_req_prev_q <= src_req_q;
      if (src_tick) begin
        // 2-FF sync of dst_ack back into src domain (metastable only while dst_ack changes).
        src_ack_s1_q <= dst_ack_changed ? meta_cdc : dst_ack_q;
        src_ack_s2_q <= src_ack_s1_q;
        // Only launch a new toggle when previous toggle was acknowledged!
        if (send_req && (src_req_q == src_ack_s2_q))
          src_req_q <= ~src_req_q;
      end
    end
  end

  // Destination domain (advances on arbitrary `dst_tick`):
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      dst_sync1_q    <= 1'b0;
      dst_sync2_q    <= 1'b0;
      dst_ack_q      <= 1'b0;
      dst_ack_prev_q <= 1'b0;
      unsync_dst_q   <= 1'b0;
    end else begin
      dst_ack_prev_q <= dst_ack_q;
      if (dst_tick) begin
        // Stage-1 FF may go metastable ONLY when src_req actually transitions!
        dst_sync1_q  <= src_req_changed ? meta_cdc : src_req_q;
        dst_sync2_q  <= dst_sync1_q;
        // Ack follows resolved 2-FF synchronizer output.
        dst_ack_q    <= dst_sync2_q;
        // Unsynchronized crossing: single-stage direct capture with metastability injection!
        unsync_dst_q <= src_req_changed ? meta_cdc : src_req_q;
      end
    end
  end

  // Safety of 2-FF handshake: when source and destination agree AND no transition is in flight
  // (`!src_req_changed`), once `dst_sync1_q == src_req_q`, the resolved stage-2 output
  // `dst_sync2_q` never disagrees with `dst_ack_q` on idle; equivalently, the synchronizer
  // never launches a new `src_req_q` toggle while a prior toggle is unacknowledged
  // (`src_req_q != dst_ack_q` -> `src_req_q` stays held stable!).
  logic src_launched_while_pending_q;
  always_ff @(posedge clk) begin
    if (!rst_n)
      src_launched_while_pending_q <= 1'b0;
    else if (src_tick && send_req && (src_req_q == src_ack_s2_q))
      src_launched_while_pending_q <= (src_req_q != dst_ack_q) && (src_req_q != dst_sync2_q);
    else
      src_launched_while_pending_q <= 1'b0;
  end
  assign hs_err_sync = src_launched_while_pending_q;

  // Unsynchronized single-stage capture can corrupt `unsync_dst_q` to disagree with `src_req_q`
  // on the very cycle after `dst_tick` sampled during the `src_req_changed` metastability window!
  logic unsync_meta_window_q;
  always_ff @(posedge clk) begin
    if (!rst_n)
      unsync_meta_window_q <= 1'b0;
    else
      unsync_meta_window_q <= dst_tick && src_req_changed;
  end
  assign hs_err_unsync = unsync_meta_window_q && (unsync_dst_q != src_req_q);

  // RDC (Reset Domain Crossing):
  // Source flop `rdc_src_q` is reset by `src_local_rst` while destination runs on `dst_tick`.
  logic rdc_src_q, rdc_src_prev_q;
  logic rdc_unsync_cap_q;
  logic rdc_rst_s1_q, rdc_rst_s2_q, rdc_sync_cap_q;
  wire  rdc_src_changed = (rdc_src_q != rdc_src_prev_q);

  always_ff @(posedge clk) begin
    if (!rst_n || src_local_rst) begin
      rdc_src_q      <= 1'b0;
      rdc_src_prev_q <= 1'b0;
    end else begin
      rdc_src_prev_q <= rdc_src_q;
      if (src_tick)
        rdc_src_q <= 1'b1;
    end
  end

  // Unsynchronized RDC destination flop (no reset synchronizer!):
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      rdc_unsync_cap_q <= 1'b0;
    end else if (dst_tick) begin
      // Captures metastable value when src_local_rst asserts asynchronously!
      rdc_unsync_cap_q <= (src_local_rst || rdc_src_changed) ? meta_rdc : rdc_src_q;
    end
  end

  // Synchronized RDC destination domain: async-assert, sync-deassert 2-FF reset synchronizer!
  always_ff @(posedge clk) begin
    if (!rst_n || src_local_rst) begin
      rdc_rst_s1_q   <= 1'b1;
      rdc_rst_s2_q   <= 1'b1;
      rdc_sync_cap_q <= 1'b0;
    end else if (dst_tick) begin
      rdc_rst_s1_q   <= 1'b0;
      rdc_rst_s2_q   <= rdc_rst_s1_q;
      rdc_sync_cap_q <= rdc_rst_s2_q ? 1'b0 : rdc_src_q;
    end
  end

  // While reset synchronizer is asserted (`rdc_rst_s2_q == 1`) after local reset asserts,
  // a synchronized RDC guarantees destination output is strictly 0 (zero glitch!), whereas
  // the unsynchronized RDC flop can still glitch high under `src_local_rst`!
  assign rdc_glitch_unsync = src_local_rst && rdc_unsync_cap_q;
  assign rdc_glitch_sync   = rdc_rst_s2_q && rdc_sync_cap_q;

  // Fairness constraints for asynchronous clocks (both clocks keep ticking infinitely often):
  m_fair_src: assume property (@(posedge clk) disable iff (!rst_n) s_eventually src_tick);
  m_fair_dst: assume property (@(posedge clk) disable iff (!rst_n) s_eventually dst_tick);

  // 1. 2-FF CDC synchronizer safety (PROVEN unbounded by IC3 + Certifaiger):
  a_cdc_2ff_safe: assert property (@(posedge clk) disable iff (!rst_n) !hs_err_sync);
  // 2. Unsynchronized CDC metastability bug (CAUGHT via bounded CEX + VCD):
  a_cdc_unsync_bug: assert property (@(posedge clk) disable iff (!rst_n) !hs_err_unsync);
  // 3. Synchronized RDC safety (PROVEN unbounded by IC3 + Certifaiger):
  a_rdc_sync_safe: assert property (@(posedge clk) disable iff (!rst_n) !rdc_glitch_sync);
  // 4. Unsynchronized RDC glitch bug (CAUGHT via bounded CEX + VCD):
  a_rdc_unsync_bug: assert property (@(posedge clk) disable iff (!rst_n) !rdc_glitch_unsync);
  // 5. Liveness (l2s) under fair asynchronous clock ticks: any pending CDC toggle is eventually acknowledged!
  a_cdc_live_ack: assert property (@(posedge clk) disable iff (!rst_n)
    (src_req_q != dst_ack_q) |-> s_eventually (src_req_q == dst_ack_q));
endmodule
"#,
    )
    .unwrap();

    // 1. Unbounded IC3/PDR + Certifaiger witnesses for 2-FF CDC & synchronized RDC safety.
    let cert_dir = dir.join("certs_cdc_rdc");
    let mut s = Session::new(eng.clone(), dir.join("work_cdc"));
    s.certificates = Some(cert_dir.clone());
    let sh = Shell::new(s, Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv12 {{{}}}\n\
         elaborate -top async_cdc_rdc\n\
         clock clk; reset {{!rst_n}}\n\
         set_engines informal-ic3; set_prove_time_limit 30s\n\
         prove -property async_cdc_rdc.a_cdc_2ff_safe\n\
         prove -property async_cdc_rdc.a_rdc_sync_safe",
        sv.display()
    ))
    .unwrap();
    assert_eq!(
        prop_status(&sh, "async_cdc_rdc.a_cdc_2ff_safe").word(),
        "proven"
    );
    assert_eq!(
        prop_status(&sh, "async_cdc_rdc.a_rdc_sync_safe").word(),
        "proven"
    );
    assert!(verify_certifaiger_dir(&cert_dir) >= 2);

    // 2. Bounded CEX + VCD replay catching unsynchronized CDC & RDC metastability bugs!
    sh.eval(
        "set_engines informal-bmc\n\
         prove -property async_cdc_rdc.a_cdc_unsync_bug\n\
         prove -property async_cdc_rdc.a_rdc_unsync_bug",
    )
    .unwrap();
    assert_eq!(
        prop_status(&sh, "async_cdc_rdc.a_cdc_unsync_bug").word(),
        "cex"
    );
    assert_eq!(
        prop_status(&sh, "async_cdc_rdc.a_rdc_unsync_bug").word(),
        "cex"
    );
    {
        let sess = sh.session.borrow();
        for pname in [
            "async_cdc_rdc.a_cdc_unsync_bug",
            "async_cdc_rdc.a_rdc_unsync_bug",
        ] {
            let p = sess.props.iter().find(|p| p.name == pname).unwrap();
            assert!(p.trace.is_some(), "{pname} must write a replayed VCD trace");
        }
    }

    // 3. Liveness-to-safety (`l2s`) proving async CDC handshake completion under fair async ticks!
    let sh_live = Shell::new(Session::new(eng, dir.join("work_cdc_live")), Flavor::Jg);
    sh_live
        .eval(&format!(
            "analyze -sv12 {{{}}}\n\
             elaborate -top async_cdc_rdc\n\
             clock clk; reset {{!rst_n}}\n\
             set_prove_time_limit 30s\n\
             prove -property async_cdc_rdc.a_cdc_live_ack",
            sv.display()
        ))
        .unwrap();
    assert_eq!(
        prop_status(&sh_live, "async_cdc_rdc.a_cdc_live_ack").word(),
        "proven"
    );
}
