//! End-to-end integration tests for transparent async reset, 2-state `casez` pruning,
//! untyped assignment patterns, and SVA local counters / multiclock liveness:
//! 1. Transparent async reset (default ON) on a 2-FF async reset synchronizer
//!    (`arst |-> !q_sync` proves with `transparent_async_reset on`, fails with `off`).
//! 2. Exhaustive 2-state `casez` with `default: gnt = {W{1'bx}};` prunes dead X
//!    default cleanly with zero spurious free X inputs.
//! 3. Untyped `'{...}` assignment patterns in chained ternaries, comparisons, and casts.
//! 4. 64-bit `longint` SVA local variable counter + multiclock `##[0:$]` / `s_eventually`.

mod common;

use common::core_engines;
use informal_fpv::cov::{CovModel, CovStatus};
use informal_fpv::sec::SecStatus;
use informal_fpv::xprop::XpropStatus;
use informal_fpv::{Flavor, Session, Shell};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "informal-arst-sva-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn transparent_async_reset_default_on_and_toggle_off() {
    let Some(engines) = core_engines() else {
        return;
    };
    let dir = temp_dir("arst_sync");
    let sv = dir.join("arst_sync2.sv");
    std::fs::write(
        &sv,
        "\
module arst_sync2(
    input  logic clk,
    input  logic arst,
    input  logic d,
    output logic q_sync
);
    logic s0, s1;
    always_ff @(posedge clk or posedge arst) begin
        if (arst) begin
            s0 <= 1'b0;
            s1 <= 1'b0;
        end else begin
            s0 <= d;
            s1 <= s0;
        end
    end
    assign q_sync = s1;
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(engines, dir.join("work")), Flavor::Jg);
    assert_eq!(
        sh.eval("set_lowering transparent_async_reset").unwrap(),
        "on"
    );
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top arst_sync2; clock clk; reset -none; \
         set_prove_time_limit 20s",
        sv.display()
    ))
    .unwrap();
    sh.eval("assert -name a_arst_immediate {@(posedge clk) arst |-> !q_sync}")
        .unwrap();

    // Default ON: transparent async reset immediately forces q_sync == 0 on the asserting cycle.
    sh.eval("prove -all").unwrap();
    assert_eq!(sh.eval("get_status a_arst_immediate").unwrap(), "proven");
    assert_eq!(
        sh.session.borrow().props[0].vacuity,
        Some(informal_fpv::Vacuity::NonVacuous),
        "a_arst_immediate must be non-vacuously proven"
    );

    // Toggle OFF: registered-only 1-cycle-delayed reset allows arst==1 with stale q_sync==1 -> CEX.
    sh.eval("set_lowering transparent_async_reset off").unwrap();
    assert_eq!(
        sh.eval("set_lowering transparent_async_reset").unwrap(),
        "off"
    );
    assert!(sh
        .eval("set_lowering")
        .unwrap()
        .contains("transparent_async_reset off"));
    sh.eval("prove -all").unwrap();
    assert_eq!(sh.eval("get_status a_arst_immediate").unwrap(), "cex");

    // Toggle back ON: proves cleanly again with Tier-1 compilation kept warm.
    sh.eval("set_lowering transparent_async_reset on").unwrap();
    sh.eval("prove -all").unwrap();
    assert_eq!(sh.eval("get_status a_arst_immediate").unwrap(), "proven");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn exhaustive_casez_dead_x_default_pruned_without_spurious_x_inputs() {
    let Some(engines) = core_engines() else {
        return;
    };
    let dir = temp_dir("casez_dead_x");
    let sv = dir.join("prio_arb.sv");
    std::fs::write(
        &sv,
        "\
module prio_arb #(
    parameter int W = 4
)(
    input  logic         clk,
    input  logic         rst_n,
    input  logic [W-1:0] req,
    output logic [W-1:0] gnt
);
    logic [W-1:0] gnt_d;
    always_comb begin
        casez (req)
            4'b???1: gnt_d = 4'b0001;
            4'b??10: gnt_d = 4'b0010;
            4'b?100: gnt_d = 4'b0100;
            4'b1000: gnt_d = 4'b1000;
            4'b0000: gnt_d = 4'b0000;
            default: gnt_d = {W{1'bx}};
        endcase
    end
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            gnt <= '0;
        else
            gnt <= gnt_d;
    end
endmodule
",
    )
    .unwrap();

    // Lowering produces zero free X-constant inputs because the casez default is dead in 2-state.
    let lowered = informal_svlang::lower(&informal_svlang::Request {
        files: vec![sv.clone()],
        top: Some("prio_arb".into()),
        reset: Some("!rst_n".into()),
        ..Default::default()
    });
    assert!(lowered.ok, "lower failed: {:?}", lowered.errors);
    assert!(
        lowered.x_sources.x_const_inputs.is_empty(),
        "dead casez default must not emit spurious X inputs: {:?}",
        lowered.x_sources.x_const_inputs
    );

    let sh = Shell::new(Session::new(engines, dir.join("work")), Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top prio_arb; clock clk; reset {{!rst_n}}; \
         set_prove_time_limit 20s",
        sv.display()
    ))
    .unwrap();
    sh.eval("assert -name a_onehot0 {$onehot0(gnt)}").unwrap();
    sh.eval("assert -name a_subset {(|req) |=> |(gnt & $past(req))}")
        .unwrap();
    sh.eval("prove -all").unwrap();
    assert_eq!(sh.eval("get_status a_onehot0").unwrap(), "proven");
    assert_eq!(sh.eval("get_status a_subset").unwrap(), "proven");

    // Exact 2-copy X-prop also proves `gnt` 100% X-clean.
    sh.eval("check_xprop -init -to gnt -prove").unwrap();
    let st = sh
        .session
        .borrow()
        .xprop
        .items
        .iter()
        .find(|i| i.name == "prio_arb.gnt")
        .unwrap()
        .status;
    assert_eq!(st, XpropStatus::Proven);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn untyped_assignment_patterns_in_ternary_comparison_and_cast_prove() {
    let Some(engines) = core_engines() else {
        return;
    };
    let dir = temp_dir("untyped_pat");
    let sv = dir.join("pat_ops.sv");
    std::fs::write(
        &sv,
        "\
module pat_ops(
    input  logic       clk,
    input  logic       rst_n,
    input  logic [1:0] sel,
    input  logic [7:0] a,
    input  logic [7:0] b,
    output logic       is_zero_pair,
    output logic [7:0] hi_out,
    output logic [7:0] lo_out
);
    typedef struct packed {
        logic [7:0] hi;
        logic [7:0] lo;
    } pair_t;

    pair_t p;
    always_comb begin
        // Chained ternary with untyped `'{...}` assignment patterns.
        p = (sel == 2'd0) ? '{8'h00, 8'h00} :
            (sel == 2'd1) ? '{a, b} :
                            pair_t'('{8'hAA, 8'h55});
    end

    // Untyped `'{...}` directly in comparison with typed struct.
    assign is_zero_pair = (p == '{8'h00, 8'h00});
    assign hi_out = p.hi;
    assign lo_out = p.lo;
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(engines, dir.join("work")), Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top pat_ops; clock clk; reset {{!rst_n}}; \
         set_prove_time_limit 20s",
        sv.display()
    ))
    .unwrap();
    sh.eval("assert -name a_sel0 {(sel == 2'd0) |-> (is_zero_pair && hi_out == 8'h00 && lo_out == 8'h00)}")
        .unwrap();
    sh.eval("assert -name a_sel1 {(sel == 2'd1) |-> (hi_out == a && lo_out == b)}")
        .unwrap();
    sh.eval("assert -name a_sel2 {(sel >= 2'd2) |-> (!is_zero_pair && hi_out == 8'hAA && lo_out == 8'h55)}")
        .unwrap();
    sh.eval("prove -all").unwrap();
    assert_eq!(sh.eval("get_status a_sel0").unwrap(), "proven");
    assert_eq!(sh.eval("get_status a_sel1").unwrap(), "proven");
    assert_eq!(sh.eval("get_status a_sel2").unwrap(), "proven");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn longint_sva_local_counter_and_multiclock_unbounded_liveness_prove() {
    let Some(engines) = core_engines() else {
        return;
    };
    let dir = temp_dir("longint_mc");
    let sv = dir.join("mc_pulse.sv");
    std::fs::write(
        &sv,
        "\
module mc_pulse(
    input  logic clk_fast,
    input  logic clk_slow,
    input  logic rst_n,
    input  logic req,
    output logic done_fast,
    output logic done_slow
);
    logic [1:0] cnt_f;
    always_ff @(posedge clk_fast or negedge rst_n) begin
        if (!rst_n) begin
            cnt_f     <= 2'd0;
            done_fast <= 1'b0;
        end else begin
            done_fast <= 1'b0;
            if (cnt_f == 2'd0) begin
                if (req) cnt_f <= 2'd1;
            end else if (cnt_f == 2'd2) begin
                cnt_f     <= 2'd0;
                done_fast <= 1'b1;
            end else begin
                cnt_f <= cnt_f + 2'd1;
            end
        end
    end

    logic toggle_s;
    always_ff @(posedge clk_slow or negedge rst_n) begin
        if (!rst_n) begin
            toggle_s  <= 1'b0;
            done_slow <= 1'b0;
        end else begin
            toggle_s  <= ~toggle_s;
            done_slow <= toggle_s;
        end
    end

    // 64-bit `longint` SVA local counter tracking cycles to `done_fast`.
    property p_longint_local_cnt;
        longint cyc;
        @(posedge clk_fast) disable iff (!rst_n)
            (req && cnt_f == 2'd0, cyc = 64'd0)
            |=> ((1'b1, cyc = cyc + 64'd1) [*3] ##0 (done_fast && cyc == 64'd3));
    endproperty
    a_longint_local: assert property (p_longint_local_cnt);

    // Multiclock `##1` clock crossing + `##[0:$]` unbounded delay in `clk_slow` (IEEE 1800-2023 §16.13.1).
    a_mc_range: assert property (
        @(posedge clk_fast) disable iff (!rst_n)
            ((req && cnt_f == 2'd0) ##1 @(posedge clk_slow) (1'b1 ##[0:$] done_slow)) |-> done_slow
    );

    // Multiclock `s_eventually` liveness across `clk_fast` and `clk_slow`.
    a_mc_live: assert property (
        @(posedge clk_fast) disable iff (!rst_n)
            (req && cnt_f == 2'd0) |-> @(posedge clk_slow) s_eventually done_slow
    );
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(engines, dir.join("work")), Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top mc_pulse; \
         clock clk_fast -factor 1; clock clk_slow -factor 2; reset {{!rst_n}}; \
         set_prove_time_limit 20s",
        sv.display()
    ))
    .unwrap();
    sh.eval("prove -all").unwrap();
    assert_eq!(
        sh.eval("get_status mc_pulse.a_longint_local").unwrap(),
        "proven"
    );
    assert_eq!(sh.eval("get_status mc_pulse.a_mc_range").unwrap(), "proven");
    assert_eq!(sh.eval("get_status mc_pulse.a_mc_live").unwrap(), "proven");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sec_lec_maps_and_pairs_transparent_async_reset_registers_cleanly() {
    let Some(engines) = core_engines() else {
        return;
    };
    let dir = temp_dir("sec_lec_arst");
    let spec_sv = dir.join("spec.sv");
    let imp_sv = dir.join("imp.sv");
    std::fs::write(
        &spec_sv,
        "\
module acc(
    input  logic       clk,
    input  logic       rst_n,
    input  logic       en,
    input  logic [3:0] d,
    output logic [3:0] y
);
    logic [3:0] q;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            q <= 4'd0;
        else if (en)
            q <= d ^ 4'h5;
    end
    assign y = q;
endmodule
",
    )
    .unwrap();
    std::fs::write(
        &imp_sv,
        "\
module acc(
    input  logic       clk,
    input  logic       rst_n,
    input  logic       en,
    input  logic [3:0] d,
    output logic [3:0] y
);
    logic [3:0] q_imp;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            q_imp <= 4'd0;
        else if (en)
            q_imp <= (d & ~4'h5) | (~d & 4'h5);
    end
    assign y = q_imp;
endmodule
",
    )
    .unwrap();

    // 1. Explicit `check_sec -map -state {q q_imp}` in LEC mode on transparent async-reset flops.
    let sh = Shell::new(
        Session::new(engines.clone(), dir.join("work_map")),
        Flavor::Jg,
    );
    sh.eval(&format!(
        "check_sec -setup -lec -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}}",
        spec_sv.display(),
        imp_sv.display()
    ))
    .unwrap();
    sh.eval("check_sec -map -state q q_imp").unwrap();
    sh.eval("check_sec -prove -time_limit 20s").unwrap();
    {
        let s = sh.session.borrow();
        let reg_chk = s
            .sec
            .checks
            .iter()
            .find(|c| c.kind == "lec_state")
            .expect("expected lec_state check for mapped async-reset flop");
        assert_eq!(reg_chk.name, "lec_reg_q");
        assert_eq!(reg_chk.spec_sig, "q");
        assert_eq!(reg_chk.imp_sig, "q_imp");
        assert_eq!(reg_chk.status, SecStatus::Proven);
        assert!(s.sec.checks.iter().all(|c| c.status == SecStatus::Proven));
    }

    // 2. Auto-pairing in LEC mode between an async-reset register and a same-named register.
    let imp_same = dir.join("imp_same.sv");
    std::fs::write(
        &imp_same,
        "\
module acc(
    input  logic       clk,
    input  logic       rst_n,
    input  logic       en,
    input  logic [3:0] d,
    output logic [3:0] y
);
    logic [3:0] q;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            q <= 4'd0;
        else if (en)
            q <= (d & ~4'h5) | (~d & 4'h5);
    end
    assign y = q;
endmodule
",
    )
    .unwrap();
    let sh_auto = Shell::new(Session::new(engines, dir.join("work_auto")), Flavor::Jg);
    sh_auto
        .eval(&format!(
            "check_sec -setup -lec -spec {{{}}} -imp {{{}}} -clock clk -reset {{!rst_n}} -prove -time_limit 20s",
            spec_sv.display(),
            imp_same.display()
        ))
        .unwrap();
    {
        let s = sh_auto.session.borrow();
        let reg_chk = s
            .sec
            .checks
            .iter()
            .find(|c| c.kind == "lec_state")
            .expect("expected auto-paired lec_state check");
        assert_eq!(reg_chk.name, "lec_reg_q");
        assert_eq!(reg_chk.spec_sig, "q");
        assert_eq!(reg_chk.imp_sig, "q");
        assert_eq!(reg_chk.status, SecStatus::Proven);
        assert!(s.sec.checks.iter().all(|c| c.status == SecStatus::Proven));
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn fsm_unr_detects_transparent_async_reset_fsm_not_named_state_or_fsm() {
    let Some(engines) = core_engines() else {
        return;
    };
    let dir = temp_dir("fsm_unr_arst");
    let sv = dir.join("mode_ctrl.sv");
    std::fs::write(
        &sv,
        "\
module mode_ctrl(
    input  logic       clk,
    input  logic       rst_n,
    input  logic       go,
    input  logic       done,
    output logic [1:0] mode_o
);
    // Deliberately named `mode` (not `*state*` or `*fsm*`) with async reset.
    // States 0, 1, 2 are reachable; state 3 is unreachable (UNR).
    logic [1:0] mode;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            mode <= 2'd0;
        end else begin
            case (mode)
                2'd0: if (go)   mode <= 2'd1;
                2'd1: if (done) mode <= 2'd2;
                2'd2:           mode <= 2'd0;
                default:        mode <= 2'd0;
            endcase
        end
    end
    assign mode_o = mode;
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(engines, dir.join("work")), Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top mode_ctrl; clock clk; reset {{!rst_n}}; \
         set_prove_time_limit 20s; check_cov -init -model {{fsm}}; check_cov -measure",
        sv.display()
    ))
    .unwrap();
    {
        let s = sh.session.borrow();
        let fsm_state = |val: u64| {
            s.cov
                .items
                .iter()
                .find(|i| {
                    i.model == CovModel::Fsm
                        && i.name == format!("mode_ctrl.mode._cov_fsm_state_{val}")
                })
                .unwrap_or_else(|| {
                    panic!(
                        "missing FSM UNR item for `mode == {val}`; items: {:?}",
                        s.cov.items
                    )
                })
        };
        assert_eq!(fsm_state(0).status, CovStatus::Covered);
        assert_eq!(fsm_state(1).status, CovStatus::Covered);
        assert_eq!(fsm_state(2).status, CovStatus::Covered);
        assert_eq!(fsm_state(3).status, CovStatus::Unreachable);
    }

    let _ = std::fs::remove_dir_all(&dir);
}
