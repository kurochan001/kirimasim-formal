//! IEEE 1801-2018 (UPF 3.1) Power-Aware Formal Protocol Proofs:
//! - Isolation clamping (`0`, `1`, `latch`, `Z`), `isolation_sense` polarity (`high`/`low`),
//!   and engagement/release sequencing proofs.
//! - Retention balloon-latch save/restore protocol ordering, backup supply continuity,
//!   and clock/reset quiescence checks.
//! - Level-shifter voltage-crossing direction (`high_to_low`, `low_to_high`, `both`)
//!   and shifter-supply continuity proofs.

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use informal_fpv::lp::{check_lp, load_upf, CheckLpOpts, LpStage};
use informal_fpv::sec::{setup_sec, SecSetup, SecStatus};
use informal_fpv::session::{Clock, Kind, Session, Status};

static SEQ: AtomicUsize = AtomicUsize::new(0);

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn new_temp(tag: &str) -> TempDir {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!(
        "informal_upf_pasim_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    TempDir(p)
}

fn make_session(dir: &TempDir, sv_name: &str, sv: &str, top: &str) -> Option<Session> {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return None;
    }
    let sv_path = dir.0.join(sv_name);
    std::fs::write(&sv_path, sv).unwrap();
    let mut s = Session::new(eng, dir.0.join("work"));
    s.design.files.push(sv_path);
    s.elaborate(Some(top.to_string())).expect("elaborate");
    s.clocks.push(Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    s.reset = Some("!rst_n".into());
    Some(s)
}

fn load_upf_str(dir: &TempDir, s: &mut Session, name: &str, upf: &str) {
    let upf_path = dir.0.join(name);
    std::fs::write(&upf_path, upf).unwrap();
    load_upf(s, &upf_path, None, None, false).expect("load_upf");
}

fn find_assert<'a>(s: &'a Session, needle: &str) -> &'a informal_fpv::session::Property {
    s.props
        .iter()
        .find(|p| p.kind == Kind::Assert && p.name.contains(needle))
        .unwrap_or_else(|| {
            panic!(
                "missing assert matching `{needle}`; available: {:#?}",
                s.props
                    .iter()
                    .map(|p| (&p.name, &p.status))
                    .collect::<Vec<_>>()
            )
        })
}

/// Isolation clamping (`0`, `1`, `latch`, `Z`), active-high and active-low `isolation_sense`,
/// exact clamp value equivalence via LP-SEC, and isolation-before-shutoff / release-after-powerup
/// sequencing proofs (both PROVEN and CEX).
#[test]
fn isolation_clamp_modes_sense_and_sequencing() {
    let clean_sv = |active_low: bool, mask_z: bool| -> String {
        let iso_rst = if active_low { "1'b1" } else { "1'b0" };
        let iso_on = if active_low { "1'b0" } else { "1'b1" };
        let iso_off = if active_low { "1'b1" } else { "1'b0" };
        let iso_sig = if active_low { "iso_n" } else { "iso_en" };
        let out_assign = if mask_z {
            if active_low {
                "assign dout = (!iso_n) ? 8'hA5 : sw_out;"
            } else {
                "assign dout = iso_en ? 8'hA5 : sw_out;"
            }
        } else {
            "assign dout = sw_out;"
        };
        format!(
            r#"
module sw_unit (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  assign dout = din ^ 8'h5A;
endmodule

module iso_top (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       sleep_req,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  localparam logic [2:0] S_RUN     = 3'd0;
  localparam logic [2:0] S_ISO_ON  = 3'd1;
  localparam logic [2:0] S_OFF     = 3'd2;
  localparam logic [2:0] S_PWR_ON  = 3'd3;
  localparam logic [2:0] S_ISO_OFF = 3'd4;

  logic [2:0] st;
  logic       pwr_en;
  logic       pwr_ack;
  logic       {iso_sig};
  logic [7:0] sw_out;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) pwr_ack <= 1'b1;
    else        pwr_ack <= pwr_en;
  end

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      st        <= S_RUN;
      pwr_en    <= 1'b1;
      {iso_sig} <= {iso_rst};
    end else begin
      case (st)
        S_RUN: begin
          pwr_en    <= 1'b1;
          {iso_sig} <= {iso_off};
          if (sleep_req) begin
            {iso_sig} <= {iso_on};
            st        <= S_ISO_ON;
          end
        end
        S_ISO_ON: begin
          pwr_en <= 1'b0;
          st     <= S_OFF;
        end
        S_OFF: begin
          if (!sleep_req) begin
            pwr_en <= 1'b1;
            st     <= S_PWR_ON;
          end
        end
        S_PWR_ON: begin
          if (pwr_ack) begin
            {iso_sig} <= {iso_off};
            st        <= S_ISO_OFF;
          end
        end
        S_ISO_OFF: begin
          st <= S_RUN;
        end
        default: begin
          st        <= S_RUN;
          pwr_en    <= 1'b1;
          {iso_sig} <= {iso_off};
        end
      endcase
    end
  end

  sw_unit u_sw (.clk(clk), .rst_n(rst_n), .din(din), .dout(sw_out));
  {out_assign}
endmodule
"#
        )
    };

    let make_upf = |clamp: &str, sense: &str, iso_sig: &str| -> String {
        format!(
            r#"
upf_version 3.1
set_design_top iso_top

create_supply_net VDD_AON
create_supply_net VDD_SW
create_supply_net VSS

create_supply_set SS_AON -function {{power VDD_AON}} -function {{ground VSS}}
create_supply_set SS_SW  -function {{power VDD_SW}}  -function {{ground VSS}}

create_power_domain PD_TOP -include_scope -supply {{primary SS_AON}}
create_power_domain PD_SW  -elements {{u_sw}} -supply {{primary SS_SW}}

create_power_switch SW_CORE -domain PD_SW \
  -input_supply_port  {{in VDD_AON}} \
  -output_supply_port {{out VDD_SW}} \
  -control_port       {{ctrl pwr_en}} \
  -ack_port           {{ack pwr_ack}} \
  -on_state           {{ON  in {{ctrl}}}} \
  -off_state          {{OFF {{!ctrl}}}}

add_power_state SS_AON \
  -state {{ON  -supply_expr {{power == {{FULL_ON 0.90}} && ground == {{FULL_ON 0.0}}}} -simstate NORMAL}}
add_power_state SS_SW \
  -state {{ON  -supply_expr {{power == {{FULL_ON 0.90}} && ground == {{FULL_ON 0.0}}}} -logic_expr {{pwr_en}}  -simstate NORMAL}} \
  -state {{OFF -supply_expr {{power == {{OFF}}          && ground == {{FULL_ON 0.0}}}} -logic_expr {{!pwr_en}} -simstate CORRUPT}}

set_isolation ISO_SW -domain PD_SW -applies_to outputs \
  -clamp_value {clamp} \
  -isolation_supply_set SS_AON \
  -isolation_signal {iso_sig} \
  -isolation_sense {sense} \
  -location parent
"#
        )
    };

    // 1. Deterministic clamp modes: 0, 1, latch with active-high isolation_sense -> PROVEN.
    for (tag, clamp) in [("c0", "0"), ("c1", "1"), ("clatch", "latch")] {
        let dir = new_temp(tag);
        let sv = clean_sv(false, false);
        let Some(mut s) = make_session(&dir, "iso_top.sv", &sv, "iso_top") else {
            return;
        };
        load_upf_str(&dir, &mut s, "iso.upf", &make_upf(clamp, "high", "iso_en"));
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();

        assert!(
            matches!(
                find_assert(&s, "lp_iso_before_pwroff_PD_SW").status,
                Status::Proven { .. }
            ),
            "clamp={clamp}: expected lp_iso_before_pwroff_PD_SW Proven"
        );
        assert!(
            matches!(
                find_assert(&s, "lp_iso_hold_after_pwron_PD_SW").status,
                Status::Proven { .. }
            ),
            "clamp={clamp}: expected lp_iso_hold_after_pwron_PD_SW Proven"
        );
        assert!(
            matches!(
                find_assert(&s, "lp_corrupt_dout").status,
                Status::Proven { .. }
            ),
            "clamp={clamp}: expected lp_corrupt_dout Proven"
        );
    }

    // 2. LP-SEC equivalence against golden clamp-0, clamp-1, and clamp-latch behavioral specs.
    for (tag, clamp, golden_expr) in [
        ("sec_c0", "0", "assign dout = iso_en ? 8'h00 : (din ^ 8'h5A);"),
        ("sec_c1", "1", "assign dout = iso_en ? 8'hFF : (din ^ 8'h5A);"),
        (
            "sec_clatch",
            "latch",
            "logic [7:0] lat_q;\n  always_ff @(posedge clk or negedge rst_n) if (!rst_n) lat_q <= 8'h00; else if (!iso_en) lat_q <= (din ^ 8'h5A);\n  assign dout = iso_en ? lat_q : (din ^ 8'h5A);",
        ),
    ] {
        let dir = new_temp(tag);
        let imp_sv = clean_sv(false, false);
        let spec_sv = format!(
            r#"
module golden_iso_top (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       sleep_req,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  localparam logic [2:0] S_RUN     = 3'd0;
  localparam logic [2:0] S_ISO_ON  = 3'd1;
  localparam logic [2:0] S_OFF     = 3'd2;
  localparam logic [2:0] S_PWR_ON  = 3'd3;
  localparam logic [2:0] S_ISO_OFF = 3'd4;
  logic [2:0] st;
  logic       pwr_en, pwr_ack, iso_en;
  always_ff @(posedge clk or negedge rst_n) if (!rst_n) pwr_ack <= 1'b1; else pwr_ack <= pwr_en;
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin st <= S_RUN; pwr_en <= 1'b1; iso_en <= 1'b0; end
    else case (st)
      S_RUN:     begin pwr_en <= 1'b1; iso_en <= 1'b0; if (sleep_req) begin iso_en <= 1'b1; st <= S_ISO_ON; end end
      S_ISO_ON:  begin pwr_en <= 1'b0; st <= S_OFF; end
      S_OFF:     if (!sleep_req) begin pwr_en <= 1'b1; st <= S_PWR_ON; end
      S_PWR_ON:  if (pwr_ack) begin iso_en <= 1'b0; st <= S_ISO_OFF; end
      S_ISO_OFF: st <= S_RUN;
      default:   begin st <= S_RUN; pwr_en <= 1'b1; iso_en <= 1'b0; end
    endcase
  end
  {golden_expr}
endmodule
"#
        );
        let spec_path = dir.0.join("golden_iso_top.sv");
        std::fs::write(&spec_path, spec_sv).unwrap();
        let Some(mut s) = make_session(&dir, "iso_top.sv", &imp_sv, "iso_top") else {
            return;
        };
        load_upf_str(&dir, &mut s, "iso.upf", &make_upf(clamp, "high", "iso_en"));
        setup_sec(
            &mut s,
            SecSetup {
                spec_files: vec![spec_path],
                spec_top: Some("golden_iso_top".into()),
                imp_files: vec![dir.0.join("iso_top.sv")],
                imp_top: Some("iso_top".into()),
                clock: Some("clk".into()),
                reset: Some("!rst_n".into()),
                ..Default::default()
            },
        )
        .unwrap();
        check_lp(
            &mut s,
            &CheckLpOpts {
                sec: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(!s.sec.checks.is_empty());
        assert!(
            s.sec.checks.iter().all(|c| c.status == SecStatus::Proven),
            "clamp={clamp} SEC mismatch: {:#?}",
            s.sec.checks
        );
    }

    // 3. ClampValue::Z: unmasked consumer sees floating Z corruption (CEX), masked consumer Proves.
    {
        let dir_z_bad = new_temp("cz_unmasked");
        let Some(mut s_bad) =
            make_session(&dir_z_bad, "iso_top.sv", &clean_sv(false, false), "iso_top")
        else {
            return;
        };
        load_upf_str(
            &dir_z_bad,
            &mut s_bad,
            "iso_z.upf",
            &make_upf("Z", "high", "iso_en"),
        );
        check_lp(
            &mut s_bad,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(
            matches!(
                find_assert(&s_bad, "lp_corrupt_dout").status,
                Status::Cex { .. }
            ),
            "unmasked Z-clamp must produce CEX"
        );

        let dir_z_ok = new_temp("cz_masked");
        let Some(mut s_ok) =
            make_session(&dir_z_ok, "iso_top.sv", &clean_sv(false, true), "iso_top")
        else {
            return;
        };
        load_upf_str(
            &dir_z_ok,
            &mut s_ok,
            "iso_z.upf",
            &make_upf("Z", "high", "iso_en"),
        );
        check_lp(
            &mut s_ok,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(
            matches!(
                find_assert(&s_ok, "lp_corrupt_dout").status,
                Status::Proven { .. }
            ),
            "masked Z-clamp consumer must Prove"
        );
    }

    // 4. Active-low isolation_sense (`low`): properly polarized PMU -> PROVEN; inverted polarity -> CEX.
    {
        let dir_low_ok = new_temp("sense_low_ok");
        let Some(mut s_ok) =
            make_session(&dir_low_ok, "iso_top.sv", &clean_sv(true, false), "iso_top")
        else {
            return;
        };
        load_upf_str(
            &dir_low_ok,
            &mut s_ok,
            "iso_low.upf",
            &make_upf("0", "low", "iso_n"),
        );
        check_lp(
            &mut s_ok,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(matches!(
            find_assert(&s_ok, "lp_iso_before_pwroff_PD_SW").status,
            Status::Proven { .. }
        ));
        assert!(matches!(
            find_assert(&s_ok, "lp_iso_hold_after_pwron_PD_SW").status,
            Status::Proven { .. }
        ));
        assert!(matches!(
            find_assert(&s_ok, "lp_corrupt_dout").status,
            Status::Proven { .. }
        ));

        // Polarity mismatch: UPF declares `isolation_sense low` on active-high `iso_en`!
        let dir_low_bad = new_temp("sense_low_bad");
        let Some(mut s_bad) = make_session(
            &dir_low_bad,
            "iso_top.sv",
            &clean_sv(false, false),
            "iso_top",
        ) else {
            return;
        };
        load_upf_str(
            &dir_low_bad,
            &mut s_bad,
            "iso_low_bad.upf",
            &make_upf("0", "low", "iso_en"),
        );
        check_lp(
            &mut s_bad,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(matches!(
            find_assert(&s_bad, "lp_iso_before_pwroff_PD_SW").status,
            Status::Cex { .. }
        ));
        assert!(matches!(
            find_assert(&s_bad, "lp_corrupt_dout").status,
            Status::Cex { .. }
        ));
    }

    // 5. Mis-sequenced PMU: isolation released BEFORE power-up ack settles -> CEX!
    {
        let sv_early_release = r#"
module sw_unit (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  assign dout = din ^ 8'h5A;
endmodule

module iso_top (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       sleep_req,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  localparam logic [1:0] S_RUN    = 2'd0;
  localparam logic [1:0] S_ISO_ON = 2'd1;
  localparam logic [1:0] S_OFF    = 2'd2;
  logic [1:0] st;
  logic       pwr_en, pwr_ack, iso_en;
  logic [7:0] sw_out;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) pwr_ack <= 1'b1;
    else        pwr_ack <= pwr_en;
  end

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      st     <= S_RUN;
      pwr_en <= 1'b1;
      iso_en <= 1'b0;
    end else case (st)
      S_RUN: if (sleep_req) begin iso_en <= 1'b1; st <= S_ISO_ON; end
      S_ISO_ON: begin pwr_en <= 1'b0; st <= S_OFF; end
      S_OFF: if (!sleep_req) begin
        // BUG: deasserts iso_en on the same cycle pwr_en rises, before pwr_ack settles!
        pwr_en <= 1'b1;
        iso_en <= 1'b0;
        st     <= S_RUN;
      end
      default: st <= S_RUN;
    endcase
  end

  sw_unit u_sw (.clk(clk), .rst_n(rst_n), .din(din), .dout(sw_out));
  assign dout = sw_out;
endmodule
"#;
        let dir = new_temp("early_release");
        let Some(mut s) = make_session(&dir, "iso_top.sv", sv_early_release, "iso_top") else {
            return;
        };
        load_upf_str(&dir, &mut s, "iso.upf", &make_upf("0", "high", "iso_en"));
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(matches!(
            find_assert(&s, "lp_iso_before_pwroff_PD_SW").status,
            Status::Proven { .. }
        ));
        assert!(
            matches!(
                find_assert(&s, "lp_iso_hold_after_pwron_PD_SW").status,
                Status::Cex { .. }
            ),
            "early isolation release before pwr_ack must produce CEX"
        );
        assert!(s
            .lp
            .violations
            .iter()
            .any(|v| v.rule_id == "LP_PMU_SEQ_FAIL"));
    }
}

/// Retention balloon-latch save/restore protocol proof alignment:
/// PROVEN when save/restore is ordered with retention supply alive and clock/reset quiescent;
/// CEX on save during shutoff, restore during shutoff, backup supply droop/off, or clock/reset conflict.
#[test]
fn retention_balloon_latch_save_restore_protocol() {
    let make_ret_sv = |bug_mode: u32| -> String {
        format!(
            r#"
module ret_core (
  input  logic       clk,
  input  logic       core_rst_n,
  input  logic       core_clk_en,
  input  logic       we,
  input  logic [7:0] din,
  output logic [7:0] core_out
);
  logic [7:0] cfg_q;
  always_ff @(posedge clk or negedge core_rst_n) begin
    if (!core_rst_n)          cfg_q <= 8'h00;
    else if (core_clk_en && we) cfg_q <= din;
  end
  assign core_out = cfg_q;
endmodule

module ret_soc (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       sleep_req,
  input  logic       we,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  localparam int BUG_MODE = {bug_mode};

  localparam logic [2:0] ST_RUN      = 3'd0;
  localparam logic [2:0] ST_CLK_GATE = 3'd1;
  localparam logic [2:0] ST_ISO_ON   = 3'd2;
  localparam logic [2:0] ST_SAVE     = 3'd3;
  localparam logic [2:0] ST_PWR_OFF  = 3'd4;
  localparam logic [2:0] ST_PWR_ON   = 3'd5;
  localparam logic [2:0] ST_RESTORE  = 3'd6;
  localparam logic [2:0] ST_ISO_OFF  = 3'd7;

  logic [2:0] st;
  logic       pwr_ctrl;
  logic       pwr_ack;
  logic       ret_bk_en;
  logic       iso_en;
  logic       ret_save;
  logic       ret_restore;
  logic       core_clk_en;
  logic       core_rst_n;
  logic [7:0] core_out;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) pwr_ack <= 1'b1;
    else        pwr_ack <= pwr_ctrl;
  end

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      st          <= ST_RUN;
      pwr_ctrl    <= 1'b1;
      ret_bk_en   <= 1'b1;
      iso_en      <= 1'b0;
      ret_save    <= 1'b0;
      ret_restore <= 1'b0;
      core_clk_en <= 1'b1;
      core_rst_n  <= 1'b0;
    end else begin
      core_rst_n <= 1'b1;
      case (st)
        ST_RUN: begin
          pwr_ctrl    <= 1'b1;
          ret_bk_en   <= 1'b1;
          iso_en      <= 1'b0;
          ret_save    <= 1'b0;
          ret_restore <= 1'b0;
          if (sleep_req) begin
            // BUG_MODE 3: leaves core_clk_en HIGH during save (clock-quiescence violation).
            core_clk_en <= (BUG_MODE == 3) ? 1'b1 : 1'b0;
            st          <= ST_CLK_GATE;
          end else begin
            core_clk_en <= 1'b1;
          end
        end
        ST_CLK_GATE: begin
          iso_en <= 1'b1;
          st     <= ST_ISO_ON;
        end
        ST_ISO_ON: begin
          if (BUG_MODE == 1) begin
            // BUG_MODE 1: powers off BEFORE asserting ret_save!
            pwr_ctrl <= 1'b0;
            st       <= ST_SAVE;
          end else begin
            ret_save <= 1'b1;
            st       <= ST_SAVE;
          end
        end
        ST_SAVE: begin
          if (BUG_MODE == 1) begin
            ret_save <= 1'b1;
            st       <= ST_PWR_OFF;
          end else begin
            ret_save <= 1'b0;
            pwr_ctrl <= 1'b0;
            st       <= ST_PWR_OFF;
          end
        end
        ST_PWR_OFF: begin
          ret_save <= 1'b0;
          // BUG_MODE 2: drops retention backup supply while domain is powered off!
          if (BUG_MODE == 2) begin
            ret_bk_en <= 1'b0;
          end
          if (!sleep_req) begin
            ret_bk_en <= 1'b1;
            pwr_ctrl  <= 1'b1;
            st        <= ST_PWR_ON;
          end
        end
        ST_PWR_ON: begin
          if (pwr_ack) begin
            ret_restore <= 1'b1;
            // BUG_MODE 4: asserts domain async reset during retention restore!
            if (BUG_MODE == 4) begin
              core_rst_n <= 1'b0;
            end
            st <= ST_RESTORE;
          end
        end
        ST_RESTORE: begin
          ret_restore <= 1'b0;
          iso_en      <= 1'b0;
          st          <= ST_ISO_OFF;
        end
        ST_ISO_OFF: begin
          core_clk_en <= 1'b1;
          st          <= ST_RUN;
        end
        default: st <= ST_RUN;
      endcase
    end
  end

  ret_core u_core (
    .clk        (clk),
    .core_rst_n (core_rst_n),
    .core_clk_en(core_clk_en),
    .we         (we),
    .din        (din),
    .core_out   (core_out)
  );

  assign dout = core_out;
endmodule
"#
        )
    };

    let ret_upf = r#"
upf_version 3.1
set_design_top ret_soc

create_supply_net VDD_AON
create_supply_net VDD_CORE
create_supply_net VDD_RET
create_supply_net VSS

create_supply_set SS_AON  -function {power VDD_AON}  -function {ground VSS}
create_supply_set SS_CORE -function {power VDD_CORE} -function {ground VSS}
create_supply_set SS_RET  -function {power VDD_RET}  -function {ground VSS}

create_power_domain PD_TOP  -include_scope    -supply {primary SS_AON}
create_power_domain PD_CORE -elements {u_core} -supply {primary SS_CORE}

create_power_switch PSW_CORE -domain PD_CORE \
  -input_supply_port  {in VDD_AON} \
  -output_supply_port {out VDD_CORE} \
  -control_port       {ctrl pwr_ctrl} \
  -ack_port           {ack pwr_ack} \
  -on_state           {ON  in {ctrl}} \
  -off_state          {OFF {!ctrl}}

create_power_switch PSW_RET -domain PD_TOP \
  -input_supply_port  {in VDD_AON} \
  -output_supply_port {out VDD_RET} \
  -control_port       {ctrl ret_bk_en} \
  -on_state           {ON  in {ctrl}} \
  -off_state          {OFF {!ctrl}}

add_power_state SS_AON \
  -state {ON  -supply_expr {power == {FULL_ON 0.90} && ground == {FULL_ON 0.0}} -simstate NORMAL}
add_power_state SS_CORE \
  -state {ON  -supply_expr {power == {FULL_ON 0.90} && ground == {FULL_ON 0.0}} -logic_expr {pwr_ctrl}  -simstate NORMAL} \
  -state {OFF -supply_expr {power == {OFF}          && ground == {FULL_ON 0.0}} -logic_expr {!pwr_ctrl} -simstate CORRUPT}
add_power_state SS_RET \
  -state {ON  -supply_expr {power == {FULL_ON 0.90} && ground == {FULL_ON 0.0}} -logic_expr {ret_bk_en}  -simstate NORMAL} \
  -state {OFF -supply_expr {power == {OFF}          && ground == {FULL_ON 0.0}} -logic_expr {!ret_bk_en} -simstate CORRUPT}

set_isolation iso_core -domain PD_CORE -applies_to outputs -clamp_value 0 \
  -isolation_supply_set SS_AON -isolation_signal iso_en -isolation_sense high -location parent

set_retention ret_core -domain PD_CORE -retention_supply_set SS_RET \
  -save_signal {ret_save high} \
  -save_condition {!core_clk_en && core_rst_n} \
  -restore_signal {ret_restore high} \
  -restore_condition {!core_clk_en && core_rst_n} \
  -retention_condition {!core_clk_en && core_rst_n}

set_retention_elements ret_elems -domain PD_CORE -elements {u_core/cfg_q}
"#;

    // 1. Clean retention sequence (BUG_MODE = 0) -> ALL LowPower assertions PROVEN!
    {
        let dir = new_temp("ret_clean");
        let Some(mut s) = make_session(&dir, "ret_soc.sv", &make_ret_sv(0), "ret_soc") else {
            return;
        };
        load_upf_str(&dir, &mut s, "ret.upf", ret_upf);
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                ..Default::default()
            },
        )
        .unwrap();

        for expected in [
            "lp_ret_save_order_PD_CORE",
            "lp_ret_restore_order_PD_CORE",
            "lp_ret_save_restore_mutex_PD_CORE",
            "lp_ret_save_cond_PD_CORE",
            "lp_ret_restore_cond_PD_CORE",
            "lp_ret_hold_cond_PD_CORE",
            "lp_ret_async_rst_clean_PD_CORE",
            "lp_ret_value_preserved_",
        ] {
            let p = find_assert(&s, expected);
            assert!(
                matches!(p.status, Status::Proven { .. }),
                "clean retention must prove `{expected}`, got {p:#?}"
            );
        }
    }

    // 2. Save during shutoff (BUG_MODE = 1) -> lp_ret_save_order CEX + lp_ret_value_preserved CEX!
    {
        let dir = new_temp("ret_save_off");
        let Some(mut s) = make_session(&dir, "ret_soc.sv", &make_ret_sv(1), "ret_soc") else {
            return;
        };
        load_upf_str(&dir, &mut s, "ret.upf", ret_upf);
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(matches!(
            find_assert(&s, "lp_ret_save_order_PD_CORE").status,
            Status::Cex { .. }
        ));
        assert!(matches!(
            find_assert(&s, "lp_ret_value_preserved_").status,
            Status::Cex { .. }
        ));
    }

    // 3. Retention backup supply turns OFF during sleep (BUG_MODE = 2) -> lp_ret_value_preserved CEX!
    {
        let dir = new_temp("ret_bk_off");
        let Some(mut s) = make_session(&dir, "ret_soc.sv", &make_ret_sv(2), "ret_soc") else {
            return;
        };
        load_upf_str(&dir, &mut s, "ret.upf", ret_upf);
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(
            matches!(
                find_assert(&s, "lp_ret_value_preserved_").status,
                Status::Cex { .. }
            ),
            "retention backup collapse must corrupt retained flop"
        );
        assert!(s
            .lp
            .violations
            .iter()
            .any(|v| v.rule_id == "LP_RET_VALUE_CORRUPTED"));
    }

    // 4. Clock active during save (BUG_MODE = 3) -> lp_ret_save_cond CEX + lp_ret_value_preserved CEX!
    {
        let dir = new_temp("ret_clk_conflict");
        let Some(mut s) = make_session(&dir, "ret_soc.sv", &make_ret_sv(3), "ret_soc") else {
            return;
        };
        load_upf_str(&dir, &mut s, "ret.upf", ret_upf);
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(matches!(
            find_assert(&s, "lp_ret_save_cond_PD_CORE").status,
            Status::Cex { .. }
        ));
        assert!(matches!(
            find_assert(&s, "lp_ret_value_preserved_").status,
            Status::Cex { .. }
        ));
    }

    // 5. Async reset conflict during restore (BUG_MODE = 4) -> lp_ret_async_rst_clean & lp_ret_restore_cond CEX!
    {
        let dir = new_temp("ret_rst_conflict");
        let Some(mut s) = make_session(&dir, "ret_soc.sv", &make_ret_sv(4), "ret_soc") else {
            return;
        };
        load_upf_str(&dir, &mut s, "ret.upf", ret_upf);
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(matches!(
            find_assert(&s, "lp_ret_async_rst_clean_PD_CORE").status,
            Status::Cex { .. }
        ));
        assert!(matches!(
            find_assert(&s, "lp_ret_restore_cond_PD_CORE").status,
            Status::Cex { .. }
        ));
    }
}

/// Level-shifter formal crossing proofs (`high_to_low`, `low_to_high`, `both`,
/// missing shifter, wrong direction, and shifter supply OFF -> CEX; valid powered shifter -> PROVEN).
#[test]
fn level_shifter_voltage_crossing_and_supply_proofs() {
    let sv_static = r#"
module src_blk (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] din,
  output logic [7:0] src_out
);
  logic [7:0] q;
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) q <= 8'h00;
    else        q <= din;
  end
  assign src_out = q;
endmodule

module ls_top (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       dvfs_hi,
  input  logic       ls_pwr_en,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  logic [7:0] bus_x;
  src_blk u_src (.clk(clk), .rst_n(rst_n), .din(din), .src_out(bus_x));
  assign dout = bus_x;
endmodule
"#;

    // Helper for static two-voltage domains (`v_src` -> `v_dst`).
    // Explicit `-no_shift` on `PD_SRC` inputs isolates verification to the `u_src/src_out` output crossing.
    let make_static_upf = |v_src: &str, v_dst: &str, ls_stmt: &str| -> String {
        format!(
            r#"
upf_version 3.1
set_design_top ls_top

create_supply_net VDD_SRC
create_supply_net VDD_DST
create_supply_net VSS

create_supply_set SS_SRC -function {{power VDD_SRC}} -function {{ground VSS}}
create_supply_set SS_DST -function {{power VDD_DST}} -function {{ground VSS}}

create_power_domain PD_DST -include_scope    -supply {{primary SS_DST}}
create_power_domain PD_SRC -elements {{u_src}} -supply {{primary SS_SRC}}

add_power_state SS_SRC \
  -state {{ON -supply_expr {{power == {{FULL_ON {v_src}}} && ground == {{FULL_ON 0.0}}}} -simstate NORMAL}}
add_power_state SS_DST \
  -state {{ON -supply_expr {{power == {{FULL_ON {v_dst}}} && ground == {{FULL_ON 0.0}}}} -simstate NORMAL}}

set_level_shifter LS_IN_WAIVE -domain PD_SRC -applies_to inputs -no_shift
{ls_stmt}
"#
        )
    };

    // 1. High-to-Low (1.10V -> 0.75V): missing -> CEX, wrong dir -> CEX, valid high_to_low -> PROVEN.
    for (tag, ls_stmt, expect_proven) in [
        ("hl_missing", "", false),
        (
            "hl_wrong_dir",
            "set_level_shifter LS_BAD -domain PD_SRC -applies_to outputs -rule low_to_high -location parent",
            false,
        ),
        (
            "hl_valid",
            "set_level_shifter LS_OK -domain PD_SRC -applies_to outputs -rule high_to_low -location parent",
            true,
        ),
    ] {
        let dir = new_temp(tag);
        let Some(mut s) = make_session(&dir, "ls_top.sv", sv_static, "ls_top") else {
            return;
        };
        load_upf_str(&dir, &mut s, "ls.upf", &make_static_upf("1.10", "0.75", ls_stmt));
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();
        let p_ls = find_assert(&s, "lp_ls_crossing_");
        let p_cor = find_assert(&s, "lp_corrupt_dout");
        if expect_proven {
            assert!(matches!(p_ls.status, Status::Proven { .. }), "{tag}: {p_ls:#?}");
            assert!(matches!(p_cor.status, Status::Proven { .. }), "{tag}: {p_cor:#?}");
            assert!(!s.lp.violations.iter().any(|v| v.rule_id == "LP_LS_CORRUPTION"));
        } else {
            assert!(matches!(p_ls.status, Status::Cex { .. }), "{tag}: {p_ls:#?}");
            assert!(matches!(p_cor.status, Status::Cex { .. }), "{tag}: {p_cor:#?}");
            assert!(s.lp.violations.iter().any(|v| v.rule_id == "LP_LS_CORRUPTION"));
        }
    }

    // 2. Low-to-High (0.75V -> 1.10V): missing -> CEX, wrong dir -> CEX, valid low_to_high -> PROVEN.
    for (tag, ls_stmt, expect_proven) in [
        ("lh_missing", "", false),
        (
            "lh_wrong_dir",
            "set_level_shifter LS_BAD -domain PD_SRC -applies_to outputs -rule high_to_low -location parent",
            false,
        ),
        (
            "lh_valid",
            "set_level_shifter LS_OK -domain PD_SRC -applies_to outputs -rule low_to_high -location parent",
            true,
        ),
    ] {
        let dir = new_temp(tag);
        let Some(mut s) = make_session(&dir, "ls_top.sv", sv_static, "ls_top") else {
            return;
        };
        load_upf_str(&dir, &mut s, "ls.upf", &make_static_upf("0.75", "1.10", ls_stmt));
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();
        let p_ls = find_assert(&s, "lp_ls_crossing_");
        let p_cor = find_assert(&s, "lp_corrupt_dout");
        if expect_proven {
            assert!(matches!(p_ls.status, Status::Proven { .. }), "{tag}: {p_ls:#?}");
            assert!(matches!(p_cor.status, Status::Proven { .. }), "{tag}: {p_cor:#?}");
        } else {
            assert!(matches!(p_ls.status, Status::Cex { .. }), "{tag}: {p_ls:#?}");
            assert!(matches!(p_cor.status, Status::Cex { .. }), "{tag}: {p_cor:#?}");
            assert!(s.lp.violations.iter().any(|v| v.rule_id == "LP_LS_CORRUPTION"));
        }
    }

    // 3. Bidirectional DVFS (`both`): PD_SRC operates at 0.75V (!dvfs_hi) and 1.10V (dvfs_hi),
    //    crossing into PD_DST at 0.90V -> unidirectional rule CEX, `-rule both` PROVEN!
    let make_dvfs_upf = |rule: &str| -> String {
        format!(
            r#"
upf_version 3.1
set_design_top ls_top

create_supply_net VDD_DVFS
create_supply_net VDD_DST
create_supply_net VSS

create_supply_set SS_DVFS -function {{power VDD_DVFS}} -function {{ground VSS}}
create_supply_set SS_DST  -function {{power VDD_DST}}  -function {{ground VSS}}

create_power_domain PD_DST -include_scope    -supply {{primary SS_DST}}
create_power_domain PD_SRC -elements {{u_src}} -supply {{primary SS_DVFS}}

add_power_state SS_DVFS \
  -state {{LO -supply_expr {{power == {{FULL_ON 0.75}} && ground == {{FULL_ON 0.0}}}} -logic_expr {{!dvfs_hi}} -simstate NORMAL}} \
  -state {{HI -supply_expr {{power == {{FULL_ON 1.10}} && ground == {{FULL_ON 0.0}}}} -logic_expr {{dvfs_hi}}  -simstate NORMAL}}
add_power_state SS_DST \
  -state {{NOM -supply_expr {{power == {{FULL_ON 0.90}} && ground == {{FULL_ON 0.0}}}} -simstate NORMAL}}

set_level_shifter LS_IN_WAIVE -domain PD_SRC -applies_to inputs -no_shift
set_level_shifter LS_DVFS -domain PD_SRC -applies_to outputs -rule {rule} -location parent
"#
        )
    };
    for (tag, rule, expect_proven) in [
        ("dvfs_hl_only", "high_to_low", false),
        ("dvfs_lh_only", "low_to_high", false),
        ("dvfs_both", "both", true),
    ] {
        let dir = new_temp(tag);
        let Some(mut s) = make_session(&dir, "ls_top.sv", sv_static, "ls_top") else {
            return;
        };
        load_upf_str(&dir, &mut s, "dvfs.upf", &make_dvfs_upf(rule));
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();
        let p_ls = find_assert(&s, "lp_ls_crossing_");
        let p_cor = find_assert(&s, "lp_corrupt_dout");
        if expect_proven {
            assert!(
                matches!(p_ls.status, Status::Proven { .. }),
                "{tag}: {p_ls:#?}"
            );
            assert!(
                matches!(p_cor.status, Status::Proven { .. }),
                "{tag}: {p_cor:#?}"
            );
        } else {
            assert!(
                matches!(p_ls.status, Status::Cex { .. }),
                "{tag}: {p_ls:#?}"
            );
            assert!(
                matches!(p_cor.status, Status::Cex { .. }),
                "{tag}: {p_cor:#?}"
            );
        }
    }

    // 4. Switchable level-shifter supply: OFF during active crossing -> CEX; kept ON -> PROVEN!
    let make_ls_sup_sv = |keep_ls_on: bool| -> String {
        let ls_en_expr = if keep_ls_on { "1'b1" } else { "ls_drop_req" };
        format!(
            r#"
module src_blk (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [7:0] din,
  output logic [7:0] src_out
);
  logic [7:0] q;
  always_ff @(posedge clk or negedge rst_n) if (!rst_n) q <= 8'h00; else q <= din;
  assign src_out = q;
endmodule

module ls_sup_top (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       ls_drop_req,
  input  logic [7:0] din,
  output logic [7:0] dout
);
  logic       ls_pwr_en;
  logic [7:0] bus_x;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) ls_pwr_en <= 1'b1;
    else        ls_pwr_en <= {ls_en_expr};
  end

  src_blk u_src (.clk(clk), .rst_n(rst_n), .din(din), .src_out(bus_x));
  assign dout = bus_x;
endmodule
"#
        )
    };
    let ls_sup_upf = r#"
upf_version 3.1
set_design_top ls_sup_top

create_supply_net VDD_LO
create_supply_net VDD_HI
create_supply_net VDD_LS_SW
create_supply_net VSS

create_supply_set SS_LO    -function {power VDD_LO}    -function {ground VSS}
create_supply_set SS_HI    -function {power VDD_HI}    -function {ground VSS}
create_supply_set SS_LS_SW -function {power VDD_LS_SW} -function {ground VSS}

create_power_domain PD_HI -include_scope    -supply {primary SS_HI}
create_power_domain PD_LO -elements {u_src} -supply {primary SS_LO}

create_power_switch PSW_LS -domain PD_HI \
  -input_supply_port  {in VDD_HI} \
  -output_supply_port {out VDD_LS_SW} \
  -control_port       {ctrl ls_pwr_en} \
  -on_state           {ON  in {ctrl}} \
  -off_state          {OFF {!ctrl}}

add_power_state SS_LO \
  -state {ON  -supply_expr {power == {FULL_ON 0.75} && ground == {FULL_ON 0.0}} -simstate NORMAL}
add_power_state SS_HI \
  -state {ON  -supply_expr {power == {FULL_ON 1.10} && ground == {FULL_ON 0.0}} -simstate NORMAL}
add_power_state SS_LS_SW \
  -state {ON  -supply_expr {power == {FULL_ON 1.10} && ground == {FULL_ON 0.0}} -logic_expr {ls_pwr_en}  -simstate NORMAL} \
  -state {OFF -supply_expr {power == {OFF}          && ground == {FULL_ON 0.0}} -logic_expr {!ls_pwr_en} -simstate CORRUPT}

set_level_shifter LS_IN_WAIVE -domain PD_LO -applies_to inputs -no_shift
set_level_shifter LS_SW -domain PD_LO -applies_to outputs \
  -rule low_to_high \
  -input_supply_set SS_LO \
  -output_supply_set SS_HI \
  -internal_supply_set SS_LS_SW \
  -location parent
"#;
    for (tag, keep_on) in [("ls_sup_off_cex", false), ("ls_sup_on_proven", true)] {
        let dir = new_temp(tag);
        let Some(mut s) = make_session(
            &dir,
            "ls_sup_top.sv",
            &make_ls_sup_sv(keep_on),
            "ls_sup_top",
        ) else {
            return;
        };
        load_upf_str(&dir, &mut s, "ls_sup.upf", ls_sup_upf);
        check_lp(
            &mut s,
            &CheckLpOpts {
                stage: LpStage::Formal,
                prove_corruption: true,
                ..Default::default()
            },
        )
        .unwrap();
        let p_ls = find_assert(&s, "lp_ls_crossing_");
        let p_cor = find_assert(&s, "lp_corrupt_dout");
        if keep_on {
            assert!(
                matches!(p_ls.status, Status::Proven { .. }),
                "{tag}: {p_ls:#?}"
            );
            assert!(
                matches!(p_cor.status, Status::Proven { .. }),
                "{tag}: {p_cor:#?}"
            );
        } else {
            assert!(
                matches!(p_ls.status, Status::Cex { .. }),
                "{tag}: {p_ls:#?}"
            );
            assert!(
                matches!(p_cor.status, Status::Cex { .. }),
                "{tag}: {p_cor:#?}"
            );
            assert!(s
                .lp
                .violations
                .iter()
                .any(|v| v.rule_id == "LP_LS_CORRUPTION"));
        }
    }
}
