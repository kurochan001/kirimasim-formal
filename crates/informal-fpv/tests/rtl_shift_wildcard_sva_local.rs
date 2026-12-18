//! IEEE 1800-2023 formal conformance suite covering:
//! 1. Shift operator width, signedness, self-determined RHS, and overshift semantics (§11.4.10).
//! 2. Wildcard equality (`==?`, `!=?`) asymmetry/complement and set membership (`inside`)
//!    with ranges, wildcard literals, and dynamic element lists (§11.4.6, §11.4.13).
//! 3. SVA sequence/property local variables, multiple & chained match items, and multi-clock
//!    sequences & implications (`|->`, `|=>`, `##1`, both-edges, and CDC local-variable flow)
//!    (§16.10–§16.13).

use informal_engine::{CheckRequest, Engine, ModelFormat, RunContext, Verdict};
use informal_fpv::{Flavor, Session, Shell, Status};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

static SEQ: AtomicUsize = AtomicUsize::new(0);

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn new_temp(tag: &str) -> TempDir {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!("informal_rtl_sva_{tag}_{}_{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    TempDir(p)
}

fn core_engines() -> Option<Vec<Arc<dyn Engine>>> {
    let mut eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return None;
    }
    eng.extend(informal_liveness::engines());
    Some(eng)
}

fn make_shell(dir: &TempDir, sub: &str, certs: Option<PathBuf>) -> Option<Shell> {
    let eng = core_engines()?;
    let mut sess = Session::new(eng, dir.0.join(sub));
    sess.certificates = certs;
    Some(Shell::new(sess, Flavor::Jg))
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

fn find_certifaiger() -> Option<PathBuf> {
    let dir = std::env::var("INFORMAL_TOOLS_DIR").ok()?;
    let p = PathBuf::from(dir).join("certifaiger/bin/certifaiger");
    p.is_file().then_some(p)
}

fn verify_certifaiger_dir(cert_dir: &Path) -> usize {
    let summaries = informal_bmc::certificate::summaries(cert_dir)
        .expect("certificate summaries must be readable");
    let mut verified_safe = 0usize;
    for (_, sum) in summaries {
        if sum.verdict != "safe" || sum.checker.is_none() {
            continue;
        }
        assert_eq!(sum.checker.as_deref(), Some("certifaiger"));
        let cert_file = cert_dir.join(sum.file.as_deref().expect("cert file"));
        let model_file = cert_dir.join(sum.bit_level_model.as_deref().expect("model aig"));
        assert!(cert_file.is_file(), "missing {}", cert_file.display());
        assert!(model_file.is_file(), "missing {}", model_file.display());
        let parsed = informal_aig::load(&cert_file).expect("valid AIGER witness");
        assert!(!parsed.bads.is_empty());

        if let Some(cf) = find_certifaiger() {
            let check_aig = cert_dir.join(format!(
                "cf_chk_{}_{}.aig",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
            let out = Command::new(&cf)
                .arg(&model_file)
                .arg(&cert_file)
                .arg(&check_aig)
                .output()
                .expect("run certifaiger");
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
            let req = CheckRequest::new(
                check_aig.clone(),
                ModelFormat::Aiger,
                Duration::from_secs(15),
            );
            let res = bmc0
                .check(&req, &RunContext::new(Duration::from_secs(15)))
                .expect("check certifaiger obligation");
            let _ = std::fs::remove_file(&check_aig);
            assert!(
                matches!(res.verdict, Verdict::Safe)
                    || matches!(&res.verdict, Verdict::Unknown { reason } if reason.starts_with("bound")),
                "certifaiger obligation must be UNSAT, got {:?}",
                res.verdict
            );
        }
        verified_safe += 1;
    }
    verified_safe
}

// ============================================================================
// 1. IEEE 1800-2023 §11.4.10 — Shift width, signedness, and overshift
// ============================================================================

/// Proves shift width/signedness/overshift semantics via IC3/PDR + Certifaiger
/// and detects shift-sign/width bugs with BMC CEX:
/// - RHS shift amount is strictly self-determined unsigned (does not widen LHS
///   or make LHS signed, and a signed negative RHS is interpreted as a large unsigned shift).
/// - Logical shifts (`<<`, `>>`) zero-fill regardless of LHS signedness.
/// - Arithmetic right shift (`>>>`) sign-extends iff LHS is signed in context,
///   and zero-fills when LHS is unsigned OR placed in an unsigned context.
/// - Context-determined width expansion widens LHS before shifting, whereas
///   self-determined shifts inside concatenations keep their operand width.
/// - Overshift (`shift >= width`, including non-power-of-2 width 5) produces 0
///   for logical / unsigned `>>>` and `{W{lhs[W-1]}}` for signed `>>>`.
#[test]
fn shift_width_signedness_and_overshift_semantics() {
    let dir = new_temp("shift_sem");
    let cert_dir = dir.0.join("certs");
    let Some(sh) = make_shell(&dir, "work", Some(cert_dir.clone())) else {
        return;
    };
    let sv_path = dir.0.join("shift_unit.sv");
    std::fs::write(
        &sv_path,
        r#"
module shift_unit (
  input  logic               clk,
  input  logic               rst,
  input  logic        [7:0]  u8,
  input  logic signed [7:0]  s8,
  input  logic signed [4:0]  s5,
  input  logic        [4:0]  u5,
  input  logic        [3:0]  sh4,
  input  logic        [15:0] wide_sh,
  input  logic signed [3:0]  neg_sh
);
  // 1. Self-determined RHS: 16-bit `wide_sh` does NOT widen 8-bit `u8` in `u8 << wide_sh`
  //    when assigned to an 8-bit result or inside concatenation.
  logic [15:0] cat_self_shl;
  logic [15:0] ctx_wide_shl;
  assign cat_self_shl = {8'd0, (u8 << 16'd4)};
  assign ctx_wide_shl = u8 << 16'd4;

  // 2. Logical right shift `>>` zero-fills even on signed operands.
  logic signed [7:0] lshr_on_signed;
  assign lshr_on_signed = s8 >> 2;

  // 3. Arithmetic right shift `>>>`:
  //    - signed LHS in signed context sign-extends
  //    - unsigned LHS zero-fills
  //    - signed LHS in unsigned context (`+ 8'd0`) zero-fills!
  logic signed [7:0] ashr_signed_ctx;
  logic        [7:0] ashr_unsigned_lhs;
  logic        [7:0] ashr_signed_in_unsigned_ctx;
  assign ashr_signed_ctx             = s8 >>> 2;
  assign ashr_unsigned_lhs           = u8 >>> 2;
  assign ashr_signed_in_unsigned_ctx = (s8 >>> 2) + 8'd0;

  // 4. Signed LHS `>>>` assigned directly to wider unsigned LHS:
  //    IEEE 1800-2023 §11.8.1: assignment LHS widens RHS to 12 bits, preserving
  //    RHS signedness (so `s8` sign-extends to 12 bits and `>>>` sign-fills!).
  logic [11:0] ashr_to_wide_u;
  assign ashr_to_wide_u = s8 >>> 2;

  // 5. Variable-amount overshift (`sh4 >= 5` on 5-bit non-power-of-two width,
  //    and `sh4 >= 8` on 8-bit width, plus negative signed shift amount treated
  //    as unsigned `>= 8`).
  logic signed [4:0] s5_ashr;
  logic        [4:0] u5_ashr;
  logic        [4:0] u5_shl;
  logic        [7:0] u8_lshr_var;
  logic signed [7:0] s8_ashr_neg_sh;
  logic        [7:0] u8_lshr_neg_sh;
  assign s5_ashr        = s5 >>> sh4;
  assign u5_ashr        = u5 >>> sh4;
  assign u5_shl         = u5 << sh4;
  assign u8_lshr_var    = u8 >> sh4;
  assign s8_ashr_neg_sh = s8 >>> neg_sh;
  assign u8_lshr_neg_sh = u8 >> neg_sh;

  // Register a shadow copy to keep a clean clocked state for IC3/PDR + Certifaiger.
  logic [7:0] q_ashr_s;
  logic [7:0] q_ashr_u_ctx;
  always_ff @(posedge clk) begin
    if (rst) begin
      q_ashr_s     <= 8'd0;
      q_ashr_u_ctx <= 8'd0;
    end else begin
      q_ashr_s     <= ashr_signed_ctx;
      q_ashr_u_ctx <= ashr_signed_in_unsigned_ctx;
    end
  end

  // --- Positive IEEE 1800-2023 §11.4.10 assertions (must be Proven) ---

  // Self-determined shift inside concat truncates to 8 bits; context-determined widens to 16 bits.
  a_self_vs_ctx_width: assert property (@(posedge clk) disable iff (rst)
    cat_self_shl == {8'd0, u8[3:0], 4'b0000} &&
    ctx_wide_shl == {4'b0000, u8, 4'b0000});

  // `>>` on signed ALWAYS zero-fills.
  a_lshr_signed_zero_fill: assert property (@(posedge clk) disable iff (rst)
    lshr_on_signed == {2'b00, s8[7:2]});

  // `>>>` sign-extends on signed context, zero-fills on unsigned LHS and unsigned context.
  a_ashr_signed_extends: assert property (@(posedge clk) disable iff (rst)
    ashr_signed_ctx == {{2{s8[7]}}, s8[7:2]});

  a_ashr_unsigned_zero_fills: assert property (@(posedge clk) disable iff (rst)
    ashr_unsigned_lhs == {2'b00, u8[7:2]});

  a_ashr_unsigned_ctx_zero_fills: assert property (@(posedge clk) disable iff (rst)
    ashr_signed_in_unsigned_ctx == {2'b00, s8[7:2]});

  a_ashr_wide_assign_sign_ext: assert property (@(posedge clk) disable iff (rst)
    ashr_to_wide_u == {{6{s8[7]}}, s8[7:2]});

  // Registered pipeline consistency (exercises sequential IC3/PDR + Certifaiger).
  a_reg_shift_sign_split: assert property (@(posedge clk) disable iff (rst)
    1'b1 |=> (q_ashr_s[7:6] == {2{$past(s8[7])}} && q_ashr_u_ctx[7:6] == 2'b00));

  // Overshift on non-power-of-2 width (5-bit) and 8-bit width.
  a_overshift_5b: assert property (@(posedge clk) disable iff (rst)
    (sh4 >= 4'd5) |-> (s5_ashr == {5{s5[4]}} && u5_ashr == 5'd0 && u5_shl == 5'd0));

  a_overshift_8b: assert property (@(posedge clk) disable iff (rst)
    (sh4 >= 4'd8) |-> (u8_lshr_var == 8'd0));

  // Negative signed shift amount (`neg_sh < 0`, i.e. `neg_sh[3] == 1`) is treated as
  // self-determined unsigned (`8..15`), causing overshift on 8-bit LHS!
  a_neg_rhs_is_unsigned_overshift: assert property (@(posedge clk) disable iff (rst)
    (neg_sh < 0) |-> (s8_ashr_neg_sh == {8{s8[7]}} && u8_lshr_neg_sh == 8'd0));

  // --- Negative mutant assertions (must be caught with BMC CEX) ---

  // Mutant 1: wrongly assumes `>>` on signed sign-extends.
  a_bug_lshr_sign_ext: assert property (@(posedge clk) disable iff (rst)
    lshr_on_signed == {{2{s8[7]}}, s8[7:2]});

  // Mutant 2: wrongly assumes `>>>` in unsigned context still sign-extends.
  a_bug_ashr_unctx_sign_ext: assert property (@(posedge clk) disable iff (rst)
    ashr_signed_in_unsigned_ctx == {{2{s8[7]}}, s8[7:2]});

  // Mutant 3: wrongly assumes wide RHS `16'd4` widens self-determined LHS inside concat.
  a_bug_rhs_widens_lhs: assert property (@(posedge clk) disable iff (rst)
    cat_self_shl == ctx_wide_shl);

  // Mutant 4: wrongly assumes signed `>>>` overshift yields zero instead of all-sign-bit.
  a_bug_signed_overshift_zero: assert property (@(posedge clk) disable iff (rst)
    (sh4 >= 4'd5) |-> (s5_ashr == 5'd0));
endmodule
"#,
    )
    .unwrap();

    sh.eval(&format!(
        "analyze -sv {{{}}}\n\
         elaborate -top shift_unit\n\
         clock clk\n\
         reset -expression {{rst}}\n\
         set_prove_time_limit 20s\n\
         set_engines informal-ic3\n\
         prove -property shift_unit.a_self_vs_ctx_width\n\
         prove -property shift_unit.a_lshr_signed_zero_fill\n\
         prove -property shift_unit.a_ashr_signed_extends\n\
         prove -property shift_unit.a_ashr_unsigned_zero_fills\n\
         prove -property shift_unit.a_ashr_unsigned_ctx_zero_fills\n\
         prove -property shift_unit.a_ashr_wide_assign_sign_ext\n\
         prove -property shift_unit.a_reg_shift_sign_split\n\
         prove -property shift_unit.a_overshift_5b\n\
         prove -property shift_unit.a_overshift_8b\n\
         prove -property shift_unit.a_neg_rhs_is_unsigned_overshift\n\
         set_engines informal-bmc\n\
         prove -property shift_unit.a_bug_lshr_sign_ext\n\
         prove -property shift_unit.a_bug_ashr_unctx_sign_ext\n\
         prove -property shift_unit.a_bug_rhs_widens_lhs\n\
         prove -property shift_unit.a_bug_signed_overshift_zero",
        sv_path.display()
    ))
    .unwrap();

    for p in [
        "shift_unit.a_self_vs_ctx_width",
        "shift_unit.a_lshr_signed_zero_fill",
        "shift_unit.a_ashr_signed_extends",
        "shift_unit.a_ashr_unsigned_zero_fills",
        "shift_unit.a_ashr_unsigned_ctx_zero_fills",
        "shift_unit.a_ashr_wide_assign_sign_ext",
        "shift_unit.a_reg_shift_sign_split",
        "shift_unit.a_overshift_5b",
        "shift_unit.a_overshift_8b",
        "shift_unit.a_neg_rhs_is_unsigned_overshift",
    ] {
        let st = status_of(&sh, p);
        assert!(matches!(st, Status::Proven { .. }), "{p}: {st:?}");
    }

    for p in [
        "shift_unit.a_bug_lshr_sign_ext",
        "shift_unit.a_bug_ashr_unctx_sign_ext",
        "shift_unit.a_bug_rhs_widens_lhs",
        "shift_unit.a_bug_signed_overshift_zero",
    ] {
        let st = status_of(&sh, p);
        assert!(matches!(st, Status::Cex { .. }), "{p}: {st:?}");
    }

    assert!(
        verify_certifaiger_dir(&cert_dir) >= 1,
        "expected Certifaiger witness for proved shift properties"
    );
}

// ============================================================================
// 2. IEEE 1800-2023 §11.4.6 / §11.4.13 — Wildcard equality (`==?`, `!=?`) & `inside`
// ============================================================================

/// Proves wildcard equality (`==?`, `!=?`) masking, complement, width extension,
/// and asymmetry, plus `inside` with constant & dynamic ranges `[lo:hi]`,
/// wildcard literals, and unpacked-array element lists via IC3/PDR + Certifaiger,
/// and catches mask/range mutants with BMC CEX (plus fail-closed rejection of
/// non-constant RHS on `==?`).
#[test]
fn wildcard_equality_and_inside_set_membership() {
    let dir = new_temp("wild_inside");
    let cert_dir = dir.0.join("certs");
    let Some(sh) = make_shell(&dir, "work", Some(cert_dir.clone())) else {
        return;
    };
    let sv_path = dir.0.join("wild_inside.sv");
    std::fs::write(
        &sv_path,
        r#"
module wild_inside (
  input  logic              clk,
  input  logic              rst,
  input  logic       [3:0]  nib,
  input  logic       [7:0]  byte_in,
  input  logic signed [7:0] sbyte,
  input  logic       [3:0]  dyn_lo,
  input  logic       [3:0]  dyn_hi,
  input  logic       [3:0]  elem0,
  input  logic       [3:0]  elem1
);
  logic [3:0] arr [0:1];
  assign arr[0] = elem0;
  assign arr[1] = elem1;

  // Wildcard equality with `?`, `z`, and `x` don't-care bits on RHS.
  logic weq_q, wneq_q, weq_zx, weq_wide;
  assign weq_q    = (nib ==? 4'b1?0?);
  assign wneq_q   = (nib !=? 4'b1?0?);
  assign weq_zx   = (byte_in ==? 8'b10??_0z1x);
  // Width-extended wildcard comparison: 4'b1?0? zero-extends to 8'b0000_1?0?.
  assign weq_wide = (byte_in ==? 4'b1?0?);

  // Set membership (`inside`) with:
  // (a) constant range + wildcard literal + scalar
  logic in_const_mix;
  assign in_const_mix = nib inside { [4'd2:4'd5], 4'b1?0?, 4'd15 };

  // (b) dynamic range [dyn_lo:dyn_hi] + unpacked array elements
  logic in_dyn_arr;
  assign in_dyn_arr = nib inside { [dyn_lo:dyn_hi], arr[0], arr[1] };

  // (c) signed range membership
  logic in_signed_rng;
  assign in_signed_rng = sbyte inside { [-8'sd4 : 8'sd3] };

  // Registered hit flags to exercise IC3/PDR + Certifaiger.
  logic q_weq_q, q_in_mix;
  always_ff @(posedge clk) begin
    if (rst) begin
      q_weq_q  <= 1'b0;
      q_in_mix <= 1'b0;
    end else begin
      q_weq_q  <= weq_q;
      q_in_mix <= in_const_mix;
    end
  end

  // --- Positive IEEE 1800-2023 §11.4.6 / §11.4.13 assertions (must be Proven) ---

  a_weq_mask_equiv: assert property (@(posedge clk) disable iff (rst)
    weq_q == ((nib & 4'b1010) == 4'b1000));

  a_weq_wneq_complement: assert property (@(posedge clk) disable iff (rst)
    wneq_q == !weq_q);

  a_weq_zx_mask_equiv: assert property (@(posedge clk) disable iff (rst)
    weq_zx == ((byte_in & 8'b1100_1010) == 8'b1000_0010));

  a_weq_width_zero_ext: assert property (@(posedge clk) disable iff (rst)
    weq_wide == ((byte_in[7:4] == 4'b0000) && ((byte_in[3:0] & 4'b1010) == 4'b1000)));

  a_inside_const_mix_equiv: assert property (@(posedge clk) disable iff (rst)
    in_const_mix == ((nib >= 4'd2 && nib <= 4'd5) || ((nib & 4'b1010) == 4'b1000) || (nib == 4'd15)));

  a_inside_dyn_arr_equiv: assert property (@(posedge clk) disable iff (rst)
    in_dyn_arr == ((nib >= dyn_lo && nib <= dyn_hi) || (nib == elem0) || (nib == elem1)));

  a_inside_signed_rng_equiv: assert property (@(posedge clk) disable iff (rst)
    in_signed_rng == ((sbyte >= -8'sd4) && (sbyte <= 8'sd3)));

  a_reg_wild_inside_implies: assert property (@(posedge clk) disable iff (rst)
    1'b1 |=> (!q_weq_q || q_in_mix));

  // --- Negative mutant assertions (must be caught with BMC CEX) ---

  // Mutant 1: forgets that upper bits of width-extended `byte_in ==? 4'b1?0?` must be 0.
  a_bug_weq_ignores_upper: assert property (@(posedge clk) disable iff (rst)
    weq_wide == ((byte_in[3:0] & 4'b1010) == 4'b1000));

  // Mutant 2: off-by-one exclusive range check on `inside { [4'd2:4'd5], ... }`.
  a_bug_inside_exclusive_hi: assert property (@(posedge clk) disable iff (rst)
    in_const_mix == ((nib >= 4'd2 && nib < 4'd5) || ((nib & 4'b1010) == 4'b1000) || (nib == 4'd15)));

  // Mutant 3: treats signed `inside { [-4:3] }` as unsigned comparison.
  a_bug_inside_unsigned_cmp: assert property (@(posedge clk) disable iff (rst)
    (sbyte == -8'sd1) |-> !in_signed_rng);
endmodule
"#,
    )
    .unwrap();

    sh.eval(&format!(
        "analyze -sv {{{}}}\n\
         elaborate -top wild_inside\n\
         clock clk\n\
         reset -expression {{rst}}\n\
         set_prove_time_limit 20s\n\
         set_engines informal-ic3\n\
         prove -property wild_inside.a_weq_mask_equiv\n\
         prove -property wild_inside.a_weq_wneq_complement\n\
         prove -property wild_inside.a_weq_zx_mask_equiv\n\
         prove -property wild_inside.a_weq_width_zero_ext\n\
         prove -property wild_inside.a_inside_const_mix_equiv\n\
         prove -property wild_inside.a_inside_dyn_arr_equiv\n\
         prove -property wild_inside.a_inside_signed_rng_equiv\n\
         prove -property wild_inside.a_reg_wild_inside_implies\n\
         set_engines informal-bmc\n\
         prove -property wild_inside.a_bug_weq_ignores_upper\n\
         prove -property wild_inside.a_bug_inside_exclusive_hi\n\
         prove -property wild_inside.a_bug_inside_unsigned_cmp",
        sv_path.display()
    ))
    .unwrap();

    for p in [
        "wild_inside.a_weq_mask_equiv",
        "wild_inside.a_weq_wneq_complement",
        "wild_inside.a_weq_zx_mask_equiv",
        "wild_inside.a_weq_width_zero_ext",
        "wild_inside.a_inside_const_mix_equiv",
        "wild_inside.a_inside_dyn_arr_equiv",
        "wild_inside.a_inside_signed_rng_equiv",
        "wild_inside.a_reg_wild_inside_implies",
    ] {
        let st = status_of(&sh, p);
        assert!(matches!(st, Status::Proven { .. }), "{p}: {st:?}");
    }

    for p in [
        "wild_inside.a_bug_weq_ignores_upper",
        "wild_inside.a_bug_inside_exclusive_hi",
        "wild_inside.a_bug_inside_unsigned_cmp",
    ] {
        let st = status_of(&sh, p);
        assert!(matches!(st, Status::Cex { .. }), "{p}: {st:?}");
    }

    assert!(
        verify_certifaiger_dir(&cert_dir) >= 1,
        "expected Certifaiger witness for proved wildcard/inside properties"
    );

    // Fail-closed asymmetry check: non-constant RHS on `==?` (`4'b1?0? ==? nib`) must be
    // rejected at lowering/prove time (LHS `?` is NOT treated as a symmetric wildcard).
    let neg_sv = dir.0.join("wild_asym_neg.sv");
    std::fs::write(
        &neg_sv,
        r#"
module wild_asym_neg (
  input  logic       clk,
  input  logic [3:0] nib,
  output logic       y
);
  assign y = (4'b1?0? ==? nib);
endmodule
"#,
    )
    .unwrap();
    let Some(sh_neg) = make_shell(&dir, "neg_work", None) else {
        return;
    };
    sh_neg
        .eval(&format!(
            "analyze -sv {{{}}}; elaborate -top wild_asym_neg; clock clk; assert -name a_chk {{y == 1'b1}}",
            neg_sv.display()
        ))
        .unwrap();
    let prove_out = sh_neg.eval("prove -all");
    let failed_msg = match prove_out {
        Err(e) => e.to_string(),
        Ok(_) => match status_of(&sh_neg, "a_chk") {
            Status::Error { message } => message,
            other => {
                panic!("expected fail-closed rejection for non-constant RHS ==?, got {other:?}")
            }
        },
    };
    assert!(
        failed_msg.to_lowercase().contains("wildcard")
            || failed_msg.to_lowercase().contains("constant"),
        "unexpected error for non-constant RHS ==?: {failed_msg}"
    );
}

// ============================================================================
// 3A. IEEE 1800-2023 §16.10–§16.11 — SVA local variables & match items
// ============================================================================

/// Proves SVA sequence/property local variables and sequence match items via
/// IC3/PDR + Certifaiger and detects data-corruption bugs with BMC CEX:
/// - Named `sequence` declaring a local variable (`sequence s; logic [7:0] v; (req, v = din) ##2 (ack && dout == v); endsequence`).
/// - Property local variables with overlapping back-to-back pipeline transactions.
/// - Multiple match items in one cycle (`(req, v = din, w = din ^ 8'h5A)`).
/// - Chained match-item updates (`(a, v = x) ##1 (b, v = v + 8'd1) |=> (dout == v)` and `v++`).
/// - Unbounded prophecy local variables (`##[1:$]`).
#[test]
fn sva_local_variables_and_match_items() {
    let dir = new_temp("sva_local");
    let cert_dir = dir.0.join("certs");
    let Some(sh) = make_shell(&dir, "work", Some(cert_dir.clone())) else {
        return;
    };
    let sv_path = dir.0.join("sva_local_pipe.sv");
    std::fs::write(
        &sv_path,
        r#"
module sva_local_pipe (
  input  logic       clk,
  input  logic       rst,
  input  logic       req,
  input  logic       step_b,
  input  logic [7:0] din,
  output logic       ack,
  output logic [7:0] dout,
  output logic [7:0] dout_xor,
  output logic [7:0] dout_inc,
  output logic [7:0] dout_bug
);
  logic       v1;
  logic [7:0] d1;
  logic [7:0] x1;
  logic [7:0] inc1;

  always_ff @(posedge clk) begin
    if (rst) begin
      v1       <= 1'b0;
      ack      <= 1'b0;
      d1       <= 8'd0;
      dout     <= 8'd0;
      x1       <= 8'd0;
      dout_xor <= 8'd0;
      inc1     <= 8'd0;
      dout_inc <= 8'd0;
      dout_bug <= 8'd0;
    end else begin
      v1       <= req;
      ack      <= v1;
      d1       <= din;
      dout     <= d1;
      x1       <= din ^ 8'h5A;
      dout_xor <= x1;
      // Stage 1 captures `din`; stage 2 increments by 1 when `step_b` holds.
      inc1     <= din;
      dout_inc <= step_b ? (inc1 + 8'd1) : inc1;
      // Buggy datapath flips bit 0 when din == 8'hA5.
      dout_bug <= (d1 == 8'hA5) ? (d1 ^ 8'h01) : d1;
    end
  end

  // 1. Named sequence with local variable used in cover property.
  sequence s_capture_match;
    logic [7:0] v;
    (req, v = din) ##2 (ack && dout == v);
  endsequence
  c_seq_local_hit: cover property (@(posedge clk) disable iff (rst) s_capture_match);

  // 2. Property with single local variable across 2-cycle overlapping pipeline.
  property p_pipe_data;
    logic [7:0] v;
    @(posedge clk) disable iff (rst)
      (req, v = din) |-> ##2 (ack && dout == v);
  endproperty
  a_pipe_local_ok: assert property (p_pipe_data);

  // 3. Multiple match items in a single cycle `(req, v = din, w = din ^ 8'h5A)`.
  property p_multi_match_items;
    logic [7:0] v, w;
    @(posedge clk) disable iff (rst)
      (req, v = din, w = din ^ 8'h5A) |-> ##2 (ack && dout == v && dout_xor == w);
  endproperty
  a_multi_match_ok: assert property (p_multi_match_items);

  // 4. Chained local-variable update across cycles `(req, v = din) ##1 (step_b, v = v + 8'd1)`.
  property p_chained_update;
    logic [7:0] v;
    @(posedge clk) disable iff (rst)
      (req, v = din) ##1 (step_b, v = v + 8'd1) |=> (dout_inc == v);
  endproperty
  a_chained_update_ok: assert property (p_chained_update);

  // 5. Postfix increment match item `(step_b, v++)`.
  property p_chained_inc_op;
    logic [7:0] v;
    @(posedge clk) disable iff (rst)
      (req, v = din) ##1 (step_b, v++) |=> (dout_inc == v);
  endproperty
  a_chained_inc_op_ok: assert property (p_chained_inc_op);

  // 6. Named sequence with chained updates in cover property.
  sequence s_chained_cover;
    logic [7:0] v;
    (req, v = din) ##1 (step_b, v = v + 8'd1) ##1 (dout_inc == v);
  endsequence
  c_chained_seq_hit: cover property (@(posedge clk) disable iff (rst) s_chained_cover);

  // 7. Unbounded prophecy local variable (`##[1:$]`).
  property p_unbounded_prophecy;
    logic [7:0] v;
    @(posedge clk) disable iff (rst)
      (req, v = din) |-> ##[1:$] (ack && dout == v);
  endproperty
  a_unbounded_local_ok: assert property (p_unbounded_prophecy);

  // --- Negative assertions (must be caught with BMC CEX) ---

  // Catches bit-0 corruption in `dout_bug` when `din == 8'hA5`.
  property p_pipe_bug;
    logic [7:0] v;
    @(posedge clk) disable iff (rst)
      (req, v = din) |-> ##2 (ack && dout_bug == v);
  endproperty
  a_pipe_local_bug: assert property (p_pipe_bug);

  // Catches wrong chained arithmetic (`v + 8'd2` vs DUT's `+ 8'd1`).
  property p_chained_bug;
    logic [7:0] v;
    @(posedge clk) disable iff (rst)
      (req, v = din) ##1 (step_b, v = v + 8'd2) |=> (dout_inc == v);
  endproperty
  a_chained_update_bug: assert property (p_chained_bug);
endmodule
"#,
    )
    .unwrap();

    sh.eval(&format!(
        "analyze -sv {{{}}}\n\
         elaborate -top sva_local_pipe\n\
         clock clk\n\
         reset -expression {{rst}}\n\
         set_prove_time_limit 20s\n\
         set_engines informal-ic3\n\
         prove -property sva_local_pipe.a_pipe_local_ok\n\
         prove -property sva_local_pipe.a_multi_match_ok\n\
         prove -property sva_local_pipe.a_chained_update_ok\n\
         prove -property sva_local_pipe.a_chained_inc_op_ok\n\
         prove -property sva_local_pipe.a_unbounded_local_ok\n\
         set_engines informal-bmc\n\
         prove -property sva_local_pipe.c_seq_local_hit\n\
         prove -property sva_local_pipe.c_chained_seq_hit\n\
         prove -property sva_local_pipe.a_pipe_local_bug\n\
         prove -property sva_local_pipe.a_chained_update_bug",
        sv_path.display()
    ))
    .unwrap();

    for p in [
        "sva_local_pipe.a_pipe_local_ok",
        "sva_local_pipe.a_multi_match_ok",
        "sva_local_pipe.a_chained_update_ok",
        "sva_local_pipe.a_chained_inc_op_ok",
        "sva_local_pipe.a_unbounded_local_ok",
    ] {
        let st = status_of(&sh, p);
        assert!(matches!(st, Status::Proven { .. }), "{p}: {st:?}");
    }

    for c in [
        "sva_local_pipe.c_seq_local_hit",
        "sva_local_pipe.c_chained_seq_hit",
    ] {
        let st = status_of(&sh, c);
        assert!(matches!(st, Status::Covered { .. }), "{c}: {st:?}");
    }

    for p in [
        "sva_local_pipe.a_pipe_local_bug",
        "sva_local_pipe.a_chained_update_bug",
    ] {
        let st = status_of(&sh, p);
        assert!(matches!(st, Status::Cex { .. }), "{p}: {st:?}");
    }

    assert!(
        verify_certifaiger_dir(&cert_dir) >= 1,
        "expected Certifaiger witness for proved SVA local-variable properties"
    );
}

// ============================================================================
// 3B. IEEE 1800-2023 §16.13 — Multi-clock sequences & properties
// ============================================================================

/// Proves multi-clock SVA sequences and implications across distinct clock domains
/// via IC3/PDR + Certifaiger and catches timing/phase/data bugs with BMC CEX:
/// - `@(posedge clk_a) req |-> @(posedge clk_b) ack` under BOTH non-coinciding edges
///   (`phase 0`) and coinciding edges (`phase 1`), verifying exact IEEE 1800-2023 §16.13.3
///   overlapped vs non-overlapped (`|=>`) semantics.
/// - `@(posedge clk_a) req |=> @(posedge clk_b) ack` across 2:1 and 1:2 clock ratios,
///   including simultaneous-edge back-to-back requests.
/// - Multi-clock sequence concatenation `@(posedge clk_a) a ##1 @(posedge clk_b) b`
///   as bare assertion, cover property, and implication antecedent.
/// - Local variable captured on `clk_a` checked on `clk_b` across clock domains.
/// - Both-edges (`@(posedge clk) ... |=> @(negedge clk) ...`) multi-clock implication.
#[test]
fn sva_multiclock_sequences_and_implications() {
    let dir = new_temp("sva_multiclk");
    let cert_dir = dir.0.join("certs");

    // --- Part 1: Coinciding edges (clk_a factor 1 phase 0, clk_b factor 2 phase 1) ---
    // clk_a rises at steps 0, 2, 4, 6, ...
    // clk_b rises at steps 2, 6, 10, ... (coincides with every odd clk_a tick!).
    let sv_coincide = dir.0.join("mc_coincide.sv");
    std::fs::write(
        &sv_coincide,
        r#"
module mc_coincide (
  input  logic       clk_a,
  input  logic       clk_b,
  input  logic       rst,
  input  logic       req,
  input  logic [7:0] din,
  output logic       ack_aligned,
  output logic       ack_strict,
  output logic [7:0] dout_b,
  output logic       always_a,
  output logic       always_b,
  output logic       bad_b
);
  // Hold a pending flag from clk_a to clk_b:
  // When `req` fires on clk_a, `hold_a` latches for non-coinciding ticks and
  // `ack_aligned = req || hold_a` is 1 at the nearest clk_b tick (t2 >= t1).
  logic [1:0] src_s;
  logic [1:0] dst_s;
  logic       pend_strict;
  assign pend_strict = (src_s != dst_s);

  always_ff @(posedge clk_a or posedge rst) begin
    if (rst) begin
      src_s <= 2'd0;
    end else if (req) begin
      if (src_s == dst_s)
        src_s <= (dst_s == 2'd0) ? 2'd1 : (dst_s == 2'd1) ? 2'd2 : 2'd0;
      else
        src_s <= 2'd3 - src_s - dst_s;
    end
  end

  always_ff @(posedge clk_b or posedge rst) begin
    if (rst) begin
      dst_s      <= 2'd0;
      ack_strict <= 1'b0;
      bad_b      <= 1'b0;
    end else begin
      dst_s      <= src_s;
      ack_strict <= pend_strict;
      // Drops ack when req happens to be 1 at the same time as pend_strict.
      bad_b      <= pend_strict && !req;
    end
  end

  // Combinational aligned ack: high whenever a request arrived strictly earlier
  // OR is arriving right now on a coinciding edge.
  assign ack_aligned = pend_strict || req;

  // Steady data transfer across clock domains: hold `din` stable while `req` is set
  // until clk_b captures it.
  logic [7:0] latch_data;
  always_ff @(posedge clk_a or posedge rst) begin
    if (rst) latch_data <= 8'd0;
    else if (req) latch_data <= din;
  end
  // For CDC local-variable check, assume `req` is separated so `latch_data` is not
  // overwritten before `clk_b` samples `dout_b <= latch_data`.
  m_single_inflight: assume property (@(posedge clk_a) disable iff (rst)
    req |=> !req);
  always_ff @(posedge clk_b or posedge rst) begin
    if (rst) dout_b <= 8'd0;
    else dout_b <= latch_data;
  end

  assign always_a = !rst;
  assign always_b = !rst;

  // 1. Overlapped `|->` across coinciding edges: must see `ack_aligned` at t2 >= t1.
  a_mc_overlap_ok: assert property (@(posedge clk_a) disable iff (rst)
    req |-> @(posedge clk_b) ack_aligned);

  // 2. Non-overlapped `|=>` across coinciding edges: must see `pend_strict` at strictly
  //    next clk_b tick (t2 > t1), and `ack_strict` one clk_b cycle after that (`##1`).
  a_mc_nonoverlap_ok: assert property (@(posedge clk_a) disable iff (rst)
    req |=> @(posedge clk_b) pend_strict);

  a_mc_nonoverlap_d1_ok: assert property (@(posedge clk_a) disable iff (rst)
    req |=> @(posedge clk_b) ##1 ack_strict);

  // 3. Distinguishes `|->` from `|=>` on coinciding edges:
  //    When `req` arrives ON a coinciding edge (with no prior pending request),
  //    `pend_strict` is STILL 0 at that coinciding tick — so `|-> pend_strict` MUST FAIL
  //    while `|=> pend_strict` PROVES!
  a_mc_overlap_strict_cex: assert property (@(posedge clk_a) disable iff (rst)
    req |-> @(posedge clk_b) pend_strict);

  // 4. Multi-clock sequence concatenation `@(posedge clk_a) a ##1 @(posedge clk_b) b`.
  a_mc_concat_ok: assert property (@(posedge clk_a) disable iff (rst)
    always_a ##1 @(posedge clk_b) always_b);

  c_mc_concat_hit: cover property (@(posedge clk_a) disable iff (rst)
    req ##1 @(posedge clk_b) pend_strict);

  // 5. Multi-clock sequence as implication antecedent.
  a_mc_seq_ant_ok: assert property (@(posedge clk_a) disable iff (rst)
    (req ##1 @(posedge clk_b) pend_strict) |=> @(posedge clk_b) ack_strict);

  // 6. Local variable captured on `clk_a` verified across `clk_b`!
  property p_mc_local_data;
    logic [7:0] v;
    @(posedge clk_a) disable iff (rst)
      (req, v = din) |=> @(posedge clk_b) ##1 (dout_b == v);
  endproperty
  a_mc_local_ok: assert property (p_mc_local_data);

  // 7. Buggy multi-clock response (`bad_b` drops when `req` coincides with `pend_strict`).
  a_mc_bad_cex: assert property (@(posedge clk_a) disable iff (rst)
    req |=> @(posedge clk_b) ##1 bad_b);

  // 8. Buggy bare multi-clock sequence assertion (`req` is not always high on `clk_a`).
  a_mc_concat_cex: assert property (@(posedge clk_a) disable iff (rst)
    req ##1 @(posedge clk_b) always_b);
endmodule
"#,
    )
    .unwrap();

    let Some(sh) = make_shell(&dir, "work_coincide", Some(cert_dir.clone())) else {
        return;
    };
    sh.eval(&format!(
        "analyze -sv {{{}}}\n\
         elaborate -top mc_coincide\n\
         clock clk_a\n\
         clock clk_b -factor 2 -phase 1\n\
         reset -expression {{rst}}\n\
         set_prove_time_limit 20s\n\
         assert -name a_cmd_mc_strict {{@(posedge clk_a) disable iff (rst) req |=> @(posedge clk_b) pend_strict}}\n\
         set_engines informal-ic3\n\
         prove -property mc_coincide.a_mc_overlap_ok\n\
         prove -property mc_coincide.a_mc_nonoverlap_ok\n\
         prove -property mc_coincide.a_mc_nonoverlap_d1_ok\n\
         prove -property mc_coincide.a_mc_concat_ok\n\
         prove -property mc_coincide.a_mc_seq_ant_ok\n\
         prove -property mc_coincide.a_mc_local_ok\n\
         prove -property a_cmd_mc_strict\n\
         set_engines informal-bmc\n\
         prove -property mc_coincide.c_mc_concat_hit\n\
         prove -property mc_coincide.a_mc_overlap_strict_cex\n\
         prove -property mc_coincide.a_mc_bad_cex\n\
         prove -property mc_coincide.a_mc_concat_cex",
        sv_coincide.display()
    ))
    .unwrap();

    for p in [
        "mc_coincide.a_mc_overlap_ok",
        "mc_coincide.a_mc_nonoverlap_ok",
        "mc_coincide.a_mc_nonoverlap_d1_ok",
        "mc_coincide.a_mc_concat_ok",
        "mc_coincide.a_mc_seq_ant_ok",
        "mc_coincide.a_mc_local_ok",
        "a_cmd_mc_strict",
    ] {
        let st = status_of(&sh, p);
        assert!(matches!(st, Status::Proven { .. }), "{p}: {st:?}");
    }

    assert!(matches!(
        status_of(&sh, "mc_coincide.c_mc_concat_hit"),
        Status::Covered { .. }
    ));

    for p in [
        "mc_coincide.a_mc_overlap_strict_cex",
        "mc_coincide.a_mc_bad_cex",
        "mc_coincide.a_mc_concat_cex",
    ] {
        let st = status_of(&sh, p);
        assert!(matches!(st, Status::Cex { .. }), "{p}: {st:?}");
    }

    assert!(
        verify_certifaiger_dir(&cert_dir) >= 2,
        "expected Certifaiger witnesses for proved multi-clock SVA properties"
    );

    // --- Part 1b: Non-coinciding edges (clk_a factor 1 phase 0, clk_b factor 2 phase 0) ---
    // Edges NEVER coincide (clk_a at 0,2,4...; clk_b at 1,5,9...), so `|-> pend_strict`
    // now PROVES (identical to `|=> pend_strict`) while `a_mc_bad_cex` still fails!
    let Some(sh_nc) = make_shell(&dir, "work_noncoincide", None) else {
        return;
    };
    sh_nc
        .eval(&format!(
            "analyze -sv {{{}}}\n\
             elaborate -top mc_coincide\n\
             clock clk_a\n\
             clock clk_b -factor 2 -phase 0\n\
             reset -expression {{rst}}\n\
             set_prove_time_limit 20s\n\
             set_engines informal-ic3\n\
             prove -property mc_coincide.a_mc_overlap_strict_cex\n\
             prove -property mc_coincide.a_mc_nonoverlap_ok\n\
             set_engines informal-bmc\n\
             prove -property mc_coincide.a_mc_bad_cex",
            sv_coincide.display()
        ))
        .unwrap();
    assert!(matches!(
        status_of(&sh_nc, "mc_coincide.a_mc_overlap_strict_cex"),
        Status::Proven { .. }
    ));
    assert!(matches!(
        status_of(&sh_nc, "mc_coincide.a_mc_nonoverlap_ok"),
        Status::Proven { .. }
    ));
    assert!(matches!(
        status_of(&sh_nc, "mc_coincide.a_mc_bad_cex"),
        Status::Cex { .. }
    ));

    // --- Part 2: Non-coinciding edges (clk_a phase 0, clk_b factor 2 phase 0) + posedge->negedge ---
    let sv_noncoincide = dir.0.join("mc_edges.sv");
    std::fs::write(
        &sv_noncoincide,
        r#"
module mc_edges (
  input  logic clk,
  input  logic rst,
  input  logic req,
  output logic pos_q,
  output logic neg_q
);
  always_ff @(posedge clk) begin
    if (rst) pos_q <= 1'b0;
    else     pos_q <= req;
  end

  always_ff @(negedge clk) begin
    if (rst) neg_q <= 1'b0;
    else     neg_q <= pos_q;
  end

  // On posedge `req`, `pos_q` becomes 1 at the very next negedge (`|->` and `|=>`
  // agree on non-coinciding edges, both targeting the strictly next negedge!).
  a_pos_to_neg_overlap: assert property (@(posedge clk) disable iff (rst)
    req |-> @(negedge clk) pos_q);

  a_pos_to_neg_strict: assert property (@(posedge clk) disable iff (rst)
    req |=> @(negedge clk) pos_q);

  // `neg_q` only sees `pos_q` one negedge later (`##1`).
  a_pos_to_neg_d1: assert property (@(posedge clk) disable iff (rst)
    req |=> @(negedge clk) ##1 neg_q);

  // Bug: expecting `neg_q` already high on the first negedge after `req`.
  a_pos_to_neg_early_cex: assert property (@(posedge clk) disable iff (rst)
    req |=> @(negedge clk) neg_q);
endmodule
"#,
    )
    .unwrap();

    let Some(sh_edges) = make_shell(&dir, "work_edges", None) else {
        return;
    };
    sh_edges
        .eval(&format!(
            "analyze -sv {{{}}}\n\
             elaborate -top mc_edges\n\
             clock clk\n\
             reset -expression {{rst}}\n\
             set_prove_time_limit 20s\n\
             prove -all",
            sv_noncoincide.display()
        ))
        .unwrap();

    for p in [
        "mc_edges.a_pos_to_neg_overlap",
        "mc_edges.a_pos_to_neg_strict",
        "mc_edges.a_pos_to_neg_d1",
    ] {
        let st = status_of(&sh_edges, p);
        assert!(matches!(st, Status::Proven { .. }), "{p}: {st:?}");
    }
    assert!(matches!(
        status_of(&sh_edges, "mc_edges.a_pos_to_neg_early_cex"),
        Status::Cex { .. }
    ));
}
