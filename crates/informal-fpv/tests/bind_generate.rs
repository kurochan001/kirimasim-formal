//! IEEE 1800-2023 §23.11 / §27 (`SV-23.11-BIND-GENERATE`):
//! Parameterized SVA checker/module `bind` directives inside and targeting
//! nested `if`/`case`/`for` generate scopes and unnamed `genblkN[i]` paths.

use informal_fpv::{Flavor, Session, Shell, Status};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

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
        "informal_bind_gen_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    TempDir(p)
}

fn make_shell(dir: &TempDir, sub: &str) -> Option<Shell> {
    let mut eng = informal_bmc::engines();
    eng.extend(informal_liveness::engines());
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return None;
    }
    Some(Shell::new(Session::new(eng, dir.0.join(sub)), Flavor::Jg))
}

fn status_of(sh: &Shell, name: &str) -> Status {
    sh.session
        .borrow()
        .props
        .iter()
        .find(|p| p.name == name)
        .unwrap_or_else(|| {
            let names: Vec<_> = sh
                .session
                .borrow()
                .props
                .iter()
                .map(|p| format!("{}={:?}", p.name, p.status))
                .collect();
            panic!("property `{name}` not found; available: {names:?}")
        })
        .status
        .clone()
}

/// Top-level parameterized `bind` targeting instances inside nested named
/// `if` / `case` / `for` generate scopes, verifying both PROVEN and CEX.
#[test]
fn bind_targeting_nested_named_generate() {
    let dir = new_temp("named_gen");
    let Some(sh) = make_shell(&dir, "work") else {
        return;
    };
    let sv = dir.0.join("bind_named_gen.sv");
    std::fs::write(
        &sv,
        r#"
module lane_mod #(parameter int MAX_V = 5) (
  input  logic       clk,
  input  logic       rst,
  output logic [3:0] q
);
  always_ff @(posedge clk) begin
    if (rst) q <= 4'd0;
    else     q <= (q == MAX_V[3:0]) ? 4'd0 : q + 4'd1;
  end
endmodule

module lane_sva #(parameter int LIM = 5, parameter int BAD_LIM = 3) (
  input logic       clk,
  input logic       rst,
  input logic [3:0] q
);
  a_ok:  assert property (@(posedge clk) disable iff (rst) q <= LIM[3:0]);
  a_cex: assert property (@(posedge clk) disable iff (rst) q < BAD_LIM[3:0]);
endmodule

module top_named_gen #(parameter bit EN = 1'b1, parameter int MODE = 1) (
  input  logic       clk,
  input  logic       rst,
  output logic [3:0] q0,
  output logic [3:0] q1
);
  logic [3:0] q_lane [2];
  assign q0 = q_lane[0];
  assign q1 = q_lane[1];
  if (EN) begin : g_en
    case (MODE)
      1: begin : g_m1
        for (genvar i = 0; i < 2; i++) begin : g_lane
          lane_mod #(.MAX_V(4 + i * 2)) u_lane (
            .clk(clk),
            .rst(rst),
            .q(q_lane[i])
          );
        end
      end
      default: begin : g_def
      end
    endcase
  end
endmodule

bind top_named_gen.g_en.g_m1.g_lane[0].u_lane
  lane_sva #(.LIM(4), .BAD_LIM(3)) u_chk0 (.clk(clk), .rst(rst), .q(q));

bind lane_mod : top_named_gen.g_en.g_m1.g_lane[1].u_lane
  lane_sva #(.LIM(6), .BAD_LIM(5)) u_chk1 (.clk(clk), .rst(rst), .q(q));
"#,
    )
    .unwrap();

    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top top_named_gen; clock clk; reset -expression {{rst}}; set_prove_time_limit 20s; prove -all",
        sv.display()
    ))
    .unwrap();

    assert!(matches!(
        status_of(&sh, "top_named_gen.g_en.g_m1.g_lane[0].u_lane.u_chk0.a_ok"),
        Status::Proven { .. }
    ));
    assert!(matches!(
        status_of(&sh, "top_named_gen.g_en.g_m1.g_lane[0].u_lane.u_chk0.a_cex"),
        Status::Cex { .. }
    ));
    assert!(matches!(
        status_of(&sh, "top_named_gen.g_en.g_m1.g_lane[1].u_lane.u_chk1.a_ok"),
        Status::Proven { .. }
    ));
    assert!(matches!(
        status_of(&sh, "top_named_gen.g_en.g_m1.g_lane[1].u_lane.u_chk1.a_cex"),
        Status::Cex { .. }
    ));
}

/// Top-level parameterized `bind` targeting unnamed `genblkN[i]` generate paths.
#[test]
fn bind_targeting_unnamed_genblk_paths() {
    let dir = new_temp("unnamed_gen");
    let Some(sh) = make_shell(&dir, "work") else {
        return;
    };
    let sv = dir.0.join("bind_unnamed_gen.sv");
    std::fs::write(
        &sv,
        r#"
module lane_u #(parameter int MAX_V = 4) (
  input  logic       clk,
  input  logic       rst,
  output logic [3:0] q
);
  always_ff @(posedge clk) begin
    if (rst) q <= 4'd0;
    else     q <= (q == MAX_V[3:0]) ? 4'd0 : q + 4'd1;
  end
endmodule

checker lane_chk_u (input logic clk, input logic rst, input logic [3:0] q, input logic [3:0] lim, input logic [3:0] bad);
  a_ok:  assert property (@(posedge clk) disable iff (rst) q <= lim);
  a_cex: assert property (@(posedge clk) disable iff (rst) q < bad);
endchecker

module top_unnamed_gen #(parameter bit EN = 1'b1) (
  input  logic       clk,
  input  logic       rst,
  output logic [3:0] q0,
  output logic [3:0] q1
);
  logic [3:0] q_lane [2];
  assign q0 = q_lane[0];
  assign q1 = q_lane[1];
  if (EN) begin
    for (genvar i = 0; i < 2; i++) begin
      lane_u #(.MAX_V(3 + i * 2)) u_lane (
        .clk(clk),
        .rst(rst),
        .q(q_lane[i])
      );
    end
  end
endmodule

bind top_unnamed_gen.genblk1.genblk1[0].u_lane
  lane_chk_u u_chk_u0 (.clk(clk), .rst(rst), .q(q), .lim(4'd3), .bad(4'd2));

bind top_unnamed_gen.genblk1.genblk1[1].u_lane
  lane_chk_u u_chk_u1 (.clk(clk), .rst(rst), .q(q), .lim(4'd5), .bad(4'd4));
"#,
    )
    .unwrap();

    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top top_unnamed_gen; clock clk; reset -expression {{rst}}; set_prove_time_limit 20s; prove -all",
        sv.display()
    ))
    .unwrap();

    assert!(matches!(
        status_of(
            &sh,
            "top_unnamed_gen.genblk1.genblk1[0].u_lane.u_chk_u0.a_ok"
        ),
        Status::Proven { .. }
    ));
    assert!(matches!(
        status_of(
            &sh,
            "top_unnamed_gen.genblk1.genblk1[0].u_lane.u_chk_u0.a_cex"
        ),
        Status::Cex { .. }
    ));
    assert!(matches!(
        status_of(
            &sh,
            "top_unnamed_gen.genblk1.genblk1[1].u_lane.u_chk_u1.a_ok"
        ),
        Status::Proven { .. }
    ));
    assert!(matches!(
        status_of(
            &sh,
            "top_unnamed_gen.genblk1.genblk1[1].u_lane.u_chk_u1.a_cex"
        ),
        Status::Cex { .. }
    ));

    // Single-property targeted prove and CEX diagnosis on bracketed `genblkN[i]` paths.
    sh.eval("prove -property {top_unnamed_gen.genblk1.genblk1[0].u_lane.u_chk_u0.a_ok}")
        .unwrap();
    let why_json = sh
        .eval("why_cex -property {top_unnamed_gen.genblk1.genblk1[0].u_lane.u_chk_u0.a_cex} -json")
        .unwrap();
    assert!(
        why_json.contains("genblk1[0].u_lane.u_chk_u0.a_cex"),
        "expected CEX diagnosis for unnamed genblk path: {why_json}"
    );
}

/// Parameterized `bind` written INSIDE a `for`/`if`/`case` generate block:
/// - `for` generate with `bind g_lane[i].u_lane` + `#(.ID(i))`
/// - `if`/`case` generate with `bind lane_in` / `bind lane_in : ...`
#[test]
fn bind_inside_for_if_case_generate() {
    let dir = new_temp("inside_gen");
    let Some(sh) = make_shell(&dir, "work") else {
        return;
    };
    let sv = dir.0.join("bind_inside_gen.sv");
    std::fs::write(
        &sv,
        r#"
module lane_in #(parameter int ID = 0) (
  input  logic       clk,
  input  logic       rst,
  output logic [3:0] q
);
  localparam logic [3:0] MAX_V = 4'd3 + 4'(ID);
  always_ff @(posedge clk) begin
    if (rst) q <= 4'd0;
    else     q <= (q == MAX_V) ? 4'd0 : q + 4'd1;
  end
endmodule

module lane_in_chk #(parameter int ID = 0) (
  input logic       clk,
  input logic       rst,
  input logic [3:0] q
);
  a_ok:  assert property (@(posedge clk) disable iff (rst) q <= (4'd3 + 4'(ID)));
  a_cex: assert property (@(posedge clk) disable iff (rst) q < (4'd2 + 4'(ID)));
endmodule

module lane_mode_chk #(parameter int LIM = 7) (
  input logic       clk,
  input logic       rst,
  input logic [3:0] q
);
  a_mode_ok:  assert property (@(posedge clk) disable iff (rst) q <= LIM[3:0]);
  a_mode_cex: assert property (@(posedge clk) disable iff (rst) q < 4'd2);
endmodule

module top_inside_gen #(parameter int MODE = 1) (
  input  logic       clk,
  input  logic       rst,
  output logic [3:0] q0,
  output logic [3:0] q1
);
  logic [3:0] q_lane [2];
  assign q0 = q_lane[0];
  assign q1 = q_lane[1];
  for (genvar i = 0; i < 2; i++) begin : g_lane
    lane_in #(.ID(i)) u_lane (
      .clk(clk),
      .rst(rst),
      .q(q_lane[i])
    );
    if (MODE == 1) begin : g_en
      bind g_lane[i].u_lane lane_in_chk #(.ID(i)) u_chk (.clk(clk), .rst(rst), .q(q));
    end
  end
  case (MODE)
    1: begin : g_c1
      bind lane_in lane_mode_chk #(.LIM(5)) u_mchk (.clk(clk), .rst(rst), .q(q));
    end
    default: begin : g_cdef
      bind lane_in lane_mode_chk #(.LIM(1)) u_mchk (.clk(clk), .rst(rst), .q(q));
    end
  endcase
endmodule
"#,
    )
    .unwrap();

    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top top_inside_gen; clock clk; reset -expression {{rst}}; set_prove_time_limit 20s; prove -all",
        sv.display()
    ))
    .unwrap();

    for p in [
        "top_inside_gen.g_lane[0].u_lane.u_chk.a_ok",
        "top_inside_gen.g_lane[1].u_lane.u_chk.a_ok",
        "top_inside_gen.g_lane[0].u_lane.u_mchk.a_mode_ok",
        "top_inside_gen.g_lane[1].u_lane.u_mchk.a_mode_ok",
    ] {
        assert!(matches!(status_of(&sh, p), Status::Proven { .. }), "{p}");
    }
    for p in [
        "top_inside_gen.g_lane[0].u_lane.u_chk.a_cex",
        "top_inside_gen.g_lane[1].u_lane.u_chk.a_cex",
        "top_inside_gen.g_lane[0].u_lane.u_mchk.a_mode_cex",
        "top_inside_gen.g_lane[1].u_lane.u_mchk.a_mode_cex",
    ] {
        assert!(matches!(status_of(&sh, p), Status::Cex { .. }), "{p}");
    }
}

/// Advanced IEEE 1800-2023 §23.11 / §27 corner cases:
/// - Comma-separated hierarchical target instance list across generate iterations
/// - Bound checker referencing the TARGET instance's own parameter (`#(.LIM(MAX_V))`)
/// - Implicit `.*` port connections inside `bind`
/// - SVA `checker` with `rand` free variable + `assume` + `assert` + `cover` bound
///   inside a `for`/`case` generate block
/// - Untaken `if`/`case` generate branch `bind` must NOT elaborate or add properties
/// - Design hierarchy / `struct_graph` / CEX trace integrity on `genblkN[i]` bound paths
#[test]
fn bind_generate_target_params_wildcard_checker_and_untaken_branch() {
    let dir = new_temp("adv_gen");
    let Some(sh) = make_shell(&dir, "work") else {
        return;
    };
    let sv = dir.0.join("bind_adv_gen.sv");
    std::fs::write(
        &sv,
        r#"
module lane_p #(parameter int MAX_V = 4) (
  input  logic       clk,
  input  logic       rst,
  output logic [3:0] q
);
  always_ff @(posedge clk) begin
    if (rst) q <= 4'd0;
    else     q <= (q == MAX_V[3:0]) ? 4'd0 : q + 4'd1;
  end
endmodule

module target_param_chk #(parameter int LIM = 0) (
  input logic       clk,
  input logic       rst,
  input logic [3:0] q
);
  a_tp_ok:  assert property (@(posedge clk) disable iff (rst) q <= LIM[3:0]);
  a_tp_cex: assert property (@(posedge clk) disable iff (rst) q < LIM[3:0]);
endmodule

checker rand_gen_chk (
  input logic       clk,
  input logic       rst,
  input logic [3:0] q,
  input logic [3:0] bound_v
);
  rand const logic [3:0] watch_v;
  m_watch_range: assume property (@(posedge clk) watch_v <= bound_v);
  a_le_bound:    assert property (@(posedge clk) disable iff (rst) q <= bound_v);
  a_never_watch: assert property (@(posedge clk) disable iff (rst) q != watch_v);
  c_hit_bound:   cover  property (@(posedge clk) disable iff (rst) q == bound_v);
endchecker

module untaken_chk (
  input logic       clk,
  input logic       rst,
  input logic [3:0] q
);
  a_should_not_exist: assert property (@(posedge clk) disable iff (rst) 1'b0);
endmodule

module top_adv_gen #(parameter bit ENABLE_EXTRA = 1'b0) (
  input  logic       clk,
  input  logic       rst,
  output logic [3:0] q0,
  output logic [3:0] q1
);
  logic [3:0] q_lane [2];
  assign q0 = q_lane[0];
  assign q1 = q_lane[1];

  for (genvar i = 0; i < 2; i++) begin : g_lane
    lane_p #(.MAX_V(3 + i * 2)) u_lane (
      .clk(clk),
      .rst(rst),
      .q(q_lane[i])
    );
    // SVA checker bound inside for-generate targeting g_lane[i].u_lane
    bind g_lane[i].u_lane rand_gen_chk u_rchk (
      .clk(clk),
      .rst(rst),
      .q(q),
      .bound_v(4'd3 + 4'(i * 2))
    );
  end

  // Untaken generate branch: bind must NOT elaborate!
  if (ENABLE_EXTRA) begin : g_dead
    bind lane_p untaken_chk u_dead_chk (.*);
  end
endmodule

// Comma-separated target instance list using target instance's MAX_V parameter and `.*`
bind lane_p : top_adv_gen.g_lane[0].u_lane, top_adv_gen.g_lane[1].u_lane
  target_param_chk #(.LIM(MAX_V)) u_tp_chk (.*);
"#,
    )
    .unwrap();

    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top top_adv_gen; clock clk; reset -expression {{rst}}; set_prove_time_limit 20s; prove -all",
        sv.display()
    ))
    .unwrap();

    // Untaken branch bind must not produce any properties.
    let prop_names: Vec<String> = sh
        .session
        .borrow()
        .props
        .iter()
        .map(|p| p.name.clone())
        .collect();
    assert!(
        !prop_names.iter().any(|n| n.contains("u_dead_chk")),
        "untaken generate bind must not elaborate; props={prop_names:?}"
    );

    // Target-parameter + `.*` bind across comma-separated generate instance list:
    for p in [
        "top_adv_gen.g_lane[0].u_lane.u_tp_chk.a_tp_ok",
        "top_adv_gen.g_lane[1].u_lane.u_tp_chk.a_tp_ok",
        "top_adv_gen.g_lane[0].u_lane.u_rchk.a_le_bound",
        "top_adv_gen.g_lane[1].u_lane.u_rchk.a_le_bound",
    ] {
        assert!(matches!(status_of(&sh, p), Status::Proven { .. }), "{p}");
    }
    for p in [
        "top_adv_gen.g_lane[0].u_lane.u_tp_chk.a_tp_cex",
        "top_adv_gen.g_lane[1].u_lane.u_tp_chk.a_tp_cex",
        "top_adv_gen.g_lane[0].u_lane.u_rchk.a_never_watch",
        "top_adv_gen.g_lane[1].u_lane.u_rchk.a_never_watch",
    ] {
        assert!(matches!(status_of(&sh, p), Status::Cex { .. }), "{p}");
    }
    for p in [
        "top_adv_gen.g_lane[0].u_lane.u_rchk.c_hit_bound",
        "top_adv_gen.g_lane[1].u_lane.u_rchk.c_hit_bound",
    ] {
        assert!(matches!(status_of(&sh, p), Status::Covered { .. }), "{p}");
    }

    // Verify `informal_svlang::compile` hierarchy & `struct_graph` expose bound generate children cleanly.
    let req = informal_svlang::Request {
        files: vec![sv],
        top: Some("top_adv_gen".into()),
        ..Default::default()
    };
    let compiled = informal_svlang::compile_cached(None, &req).expect("compile_cached");
    assert!(compiled.check_ok, "{:?}", compiled.diagnostics);
    let sg = compiled.struct_graph();
    for expected in [
        "top_adv_gen.g_lane[0].u_lane.u_tp_chk",
        "top_adv_gen.g_lane[1].u_lane.u_tp_chk",
        "top_adv_gen.g_lane[0].u_lane.u_rchk",
        "top_adv_gen.g_lane[1].u_lane.u_rchk",
    ] {
        let cid = sg
            .cell_by_path
            .get(expected)
            .unwrap_or_else(|| panic!("missing bound cell `{expected}` in structural graph"));
        assert!(
            sg.cells[cid.0 as usize].is_bound,
            "cell `{expected}` should be marked is_bound"
        );
    }
}

/// Parameterized `bind` inside an unnamed `for` generate block (`genblk1[i]`)
/// with both concurrent implication assertions (including vacuity/precondition)
/// and immediate assertions in the bound module, plus `compile` hierarchy check.
#[test]
fn bind_inside_unnamed_for_generate_with_implication_and_immediate() {
    let dir = new_temp("inside_unnamed_gen");
    let Some(sh) = make_shell(&dir, "work") else {
        return;
    };
    let sv = dir.0.join("bind_inside_unnamed_gen.sv");
    std::fs::write(
        &sv,
        r#"
module pipe_lane #(parameter int MAX_V = 3) (
  input  logic       clk,
  input  logic       rst,
  input  logic       en,
  output logic [3:0] q,
  output logic       valid
);
  always_ff @(posedge clk) begin
    if (rst) begin
      q     <= 4'd0;
      valid <= 1'b0;
    end else begin
      valid <= en;
      if (en) q <= (q == MAX_V[3:0]) ? 4'd0 : q + 4'd1;
    end
  end
endmodule

module pipe_lane_chk #(parameter int LIM = 3) (
  input logic       clk,
  input logic       rst,
  input logic       en,
  input logic [3:0] q,
  input logic       valid
);
  a_en_valid: assert property (@(posedge clk) disable iff (rst) en |=> valid);
  a_lim_ok:   assert property (@(posedge clk) disable iff (rst) q <= LIM[3:0]);
  a_lim_cex:  assert property (@(posedge clk) disable iff (rst) q < LIM[3:0]);
  always @(posedge clk) if (!rst) a_imm_ok: assert (q <= LIM[3:0]);
endmodule

module top_unnamed_inside (
  input  logic       clk,
  input  logic       rst,
  input  logic       en,
  output logic [3:0] q0,
  output logic [3:0] q1,
  output logic       v0,
  output logic       v1
);
  logic [3:0] q_arr [2];
  logic       v_arr [2];
  assign q0 = q_arr[0];
  assign q1 = q_arr[1];
  assign v0 = v_arr[0];
  assign v1 = v_arr[1];

  for (genvar i = 0; i < 2; i++) begin
    pipe_lane #(.MAX_V(2 + i * 2)) u_pipe (
      .clk(clk),
      .rst(rst),
      .en(en),
      .q(q_arr[i]),
      .valid(v_arr[i])
    );
    bind genblk1[i].u_pipe pipe_lane_chk #(.LIM(2 + i * 2)) u_pchk (
      .clk(clk),
      .rst(rst),
      .en(en),
      .q(q),
      .valid(valid)
    );
  end
endmodule
"#,
    )
    .unwrap();

    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top top_unnamed_inside; clock clk; reset -expression {{rst}}; set_prove_time_limit 20s; prove -all",
        sv.display()
    ))
    .unwrap();

    for p in [
        "top_unnamed_inside.genblk1[0].u_pipe.u_pchk.a_en_valid",
        "top_unnamed_inside.genblk1[0].u_pipe.u_pchk.a_lim_ok",
        "top_unnamed_inside.genblk1[0].u_pipe.u_pchk.a_imm_ok",
        "top_unnamed_inside.genblk1[1].u_pipe.u_pchk.a_en_valid",
        "top_unnamed_inside.genblk1[1].u_pipe.u_pchk.a_lim_ok",
        "top_unnamed_inside.genblk1[1].u_pipe.u_pchk.a_imm_ok",
    ] {
        assert!(matches!(status_of(&sh, p), Status::Proven { .. }), "{p}");
    }
    for p in [
        "top_unnamed_inside.genblk1[0].u_pipe.u_pchk.a_lim_cex",
        "top_unnamed_inside.genblk1[1].u_pipe.u_pchk.a_lim_cex",
    ] {
        assert!(matches!(status_of(&sh, p), Status::Cex { .. }), "{p}");
    }

    // Verify Design browser (`informal_svlang::compile`) exposes instances and property text/lines.
    let design = informal_svlang::compile(&informal_svlang::Request {
        files: vec![sv],
        top: Some("top_unnamed_inside".into()),
        ..Default::default()
    });
    assert!(design.ok, "{:?}", design.diagnostics);
    for expected_inst in [
        "top_unnamed_inside.genblk1[0].u_pipe.u_pchk",
        "top_unnamed_inside.genblk1[1].u_pipe.u_pchk",
    ] {
        assert!(
            design.instances.iter().any(|i| i.path == expected_inst),
            "missing instance `{expected_inst}` in design.instances: {:?}",
            design.instances
        );
    }
    let p_en = design
        .properties
        .iter()
        .find(|p| p.name == "top_unnamed_inside.genblk1[0].u_pipe.u_pchk.a_en_valid")
        .expect("a_en_valid property metadata");
    assert!(
        p_en.text
            .as_deref()
            .is_some_and(|t| t.contains("en |=> valid")),
        "unexpected property text: {:?}",
        p_en.text
    );
    assert!(p_en.line.is_some());
}
