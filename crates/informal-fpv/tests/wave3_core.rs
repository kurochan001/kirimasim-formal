//! Integration tests for Wave 3 Core:
//! - Item 3.1: budget-aware 3-pass staged orchestration (`sweep -> medium -> converge`)
//!   and bounded vacuity/environment check caps under tight `total_time_limit`.
//! - Item 3.2 Stage A: COI-clustered in-memory multi-bad BMC pre-sweep and lazy
//!   per-property `.btor2` emission.
//! - Item 3.5: multi-clock liveness (`phase_zero` L2S + `klive` + lasso rotation),
//!   automatic sound 1-slot/2-slot memory abstraction fallback (proving safe
//!   memories while never reporting spurious abstract CEXs), and word-level
//!   array CEX VCD replay via `informal-wkind`/`informal-wbmc`.

use informal_engine::{
    Capabilities, CheckRequest, Effort, Engine, EngineDomain, EngineKind, EngineResult,
    ModelFormat, RunContext, Verdict,
};
use informal_fpv::session::Clock;
use informal_fpv::{Session, Status};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

fn temp_dir(tag: &str) -> PathBuf {
    static SEQ: AtomicUsize = AtomicUsize::new(0);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!(
        "informal-w3core-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

fn bit_engines() -> Option<Vec<Arc<dyn Engine>>> {
    let mut e = informal_bmc::engines();
    if e.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return None;
    }
    e.extend(informal_liveness::engines());
    Some(e)
}

fn all_engines() -> Option<Vec<Arc<dyn Engine>>> {
    let mut e = bit_engines()?;
    e.extend(informal_bitwuzla::engines());
    Some(e)
}

/// Synthetic engine that stalls until its timeout on models containing a target
/// marker string (`hard_marker`), while returning `Unknown` quickly otherwise.
struct StallOnMarkerEngine {
    marker: String,
}

impl Engine for StallOnMarkerEngine {
    fn name(&self) -> &str {
        "test-stall"
    }
    fn capabilities(&self) -> Capabilities {
        Capabilities {
            formats: vec![ModelFormat::Btor2],
            proves: true,
            finds_bugs: true,
            domain: EngineDomain::BitLevel,
            kind: EngineKind::Ic3,
            min_effort: Effort::Low,
            ..Default::default()
        }
    }
    fn check(&self, req: &CheckRequest, ctx: &RunContext) -> anyhow::Result<EngineResult> {
        let t0 = Instant::now();
        let text = std::fs::read_to_string(&req.model).unwrap_or_default();
        if text.contains(&self.marker) {
            while !ctx.should_stop() {
                std::thread::sleep(Duration::from_millis(10));
            }
            return Ok(EngineResult {
                engine: self.name().into(),
                verdict: Verdict::Unknown {
                    reason: ctx.stop_reason().into(),
                },
                wall_ms: t0.elapsed().as_millis(),
                witness: None,
                certificate: None,
            });
        }
        Ok(EngineResult {
            engine: self.name().into(),
            verdict: Verdict::Unknown {
                reason: "not applicable".into(),
            },
            wall_ms: t0.elapsed().as_millis(),
            witness: None,
            certificate: None,
        })
    }
}

#[test]
fn staged_budget_prevents_hard_property_starvation_and_caps_vacuity() {
    let Some(mut eng) = bit_engines() else { return };
    let dir = temp_dir("staged_budget");
    let sv = dir.join("starve_test.sv");
    // Property 0 (`a_hard_first`): 24-bit counter with deep target `24'h80_0000`
    // (cannot settle in 3s under a tight total time limit).
    // Properties 1 & 2 (`a_easy_safe`, `a_easy_cex`): trivial properties placed AFTER
    // the hard property. With `prove_parallel = 1` and tight `total_time_limit`,
    // budget-aware 3-pass scheduling must settle both trivial properties instead of
    // letting `a_hard_first` burn the entire budget.
    std::fs::write(
        &sv,
        r#"
module starve_test (
  input  logic        clk,
  input  logic        rst_n,
  input  logic        en,
  output logic [23:0] deep_cnt,
  output logic [2:0]  small_cnt
);
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      deep_cnt  <= 24'd0;
      small_cnt <= 3'd0;
    end else begin
      if (en) deep_cnt <= deep_cnt + 24'd1;
      small_cnt <= (small_cnt == 3'd4) ? 3'd0 : (small_cnt + 3'd1);
    end
  end

  m_en: assume property (@(posedge clk) disable iff (!rst_n) en || !en);
  a_hard_first: assert property (@(posedge clk) disable iff (!rst_n) deep_cnt != 24'h80_0000);
  a_easy_safe:  assert property (@(posedge clk) disable iff (!rst_n) small_cnt <= 3'd4);
  a_easy_cex:   assert property (@(posedge clk) disable iff (!rst_n) small_cnt != 3'd3);
endmodule
"#,
    )
    .unwrap();

    eng.push(Arc::new(StallOnMarkerEngine {
        marker: "a_hard_first".into(),
    }));
    let mut sess = Session::new(eng, dir.join("work"));
    sess.design.files.push(sv);
    sess.elaborate(Some("starve_test".into())).unwrap();
    sess.clocks.push(Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess.reset = Some("!rst_n".into());
    sess.prove_parallel = 1;
    sess.time_limit = Duration::from_secs(60);
    sess.total_time_limit = Some(Duration::from_secs(4));

    let t0 = Instant::now();
    sess.prove(&[]).unwrap();
    let elapsed = t0.elapsed();

    let status_of = |suffix: &str| {
        sess.props
            .iter()
            .find(|p| p.name.ends_with(suffix))
            .unwrap()
            .status
            .clone()
    };
    assert!(
        matches!(status_of("a_easy_safe"), Status::Proven { .. }),
        "easy safe property after hard property must be Proven, got {:?}",
        status_of("a_easy_safe")
    );
    // Cycle 0 is reset (`rst_n == 0`), so `small_cnt == 3` fires at cycle 4.
    assert!(
        matches!(status_of("a_easy_cex"), Status::Cex { depth: Some(4), .. }),
        "easy CEX property after hard property must be Cex at depth 4, got {:?}",
        status_of("a_easy_cex")
    );
    // Total wall time must stay close to `total_time_limit` (vacuity/env capped too).
    assert!(
        elapsed < Duration::from_secs(10),
        "total run including env/vacuity exceeded cap: {elapsed:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn multi_bad_presweep_retires_clustered_cex_and_covers_with_certs_and_lazy_btor() {
    let Some(eng) = bit_engines() else { return };
    let dir = temp_dir("multibad_presweep");
    let sv = dir.join("cluster.sv");
    std::fs::write(
        &sv,
        r#"
module cluster_dut (
  input  logic       clk,
  input  logic       rst_n,
  output logic [3:0] cnt
);
  always_ff @(posedge clk) begin
    if (!rst_n) cnt <= 4'd0;
    else        cnt <= (cnt == 4'd6) ? 4'd0 : (cnt + 4'd1);
  end

  a_hit_2:  assert property (@(posedge clk) disable iff (!rst_n) cnt != 4'd2);
  a_hit_4:  assert property (@(posedge clk) disable iff (!rst_n) cnt != 4'd4);
  c_hit_3:  cover  property (@(posedge clk) disable iff (!rst_n) cnt == 4'd3);
  a_safe_9: assert property (@(posedge clk) disable iff (!rst_n) cnt != 4'd9);
endmodule
"#,
    )
    .unwrap();

    let cert_dir = dir.join("certs");
    let mut sess = Session::new(eng, dir.join("work"));
    sess.certificates = Some(cert_dir.clone());
    sess.design.files.push(sv);
    sess.elaborate(Some("cluster_dut".into())).unwrap();
    sess.clocks.push(Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess.reset = Some("!rst_n".into());
    sess.prove(&[]).unwrap();

    let find = |suffix: &str| {
        sess.props
            .iter()
            .find(|p| p.name.ends_with(suffix))
            .unwrap()
    };
    // Cycle 0 is reset (`rst_n == 0`), so cnt == 2, 3, 4 fire at depths 3, 4, 5.
    assert!(matches!(
        find("a_hit_2").status,
        Status::Cex { depth: Some(3), .. }
    ));
    assert!(find("a_hit_2").trace.is_some());
    assert!(matches!(
        find("a_hit_4").status,
        Status::Cex { depth: Some(5), .. }
    ));
    assert!(find("a_hit_4").trace.is_some());
    assert!(matches!(
        find("c_hit_3").status,
        Status::Covered { depth: Some(4), .. }
    ));
    assert!(find("c_hit_3").trace.is_some());
    assert!(matches!(find("a_safe_9").status, Status::Proven { .. }));
    assert!(cert_dir.exists(), "certificate directory should be populated");

    // Verify lazy `.btor2` creation: when stopped immediately before any target
    // runs, zero `prop_*.btor2` files are written eagerly to `workdir`.
    let lazy_work = dir.join("work_lazy");
    let mut sess_lazy = Session::new(bit_engines().unwrap(), lazy_work.clone());
    sess_lazy.design.files.push(dir.join("cluster.sv"));
    sess_lazy.elaborate(Some("cluster_dut".into())).unwrap();
    sess_lazy.clocks.push(Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess_lazy.reset = Some("!rst_n".into());
    sess_lazy.stop.store(true, Ordering::SeqCst);
    sess_lazy.prove(&[]).unwrap();
    for idx in 0..4 {
        assert!(
            !lazy_work.join(format!("prop_{idx}.btor2")).exists(),
            "prop_{idx}.btor2 must not be eagerly written before target runs"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn multiclock_liveness_proves_safe_and_finds_verified_lasso_cex() {
    let Some(eng) = bit_engines() else { return };
    let dir = temp_dir("multiclock_live");
    let sv = dir.join("mc_live.sv");
    std::fs::write(
        &sv,
        r#"
module mc_live (
  input  logic clk_fast,
  input  logic clk_slow,
  input  logic rst_n,
  input  logic req,
  output logic gnt,
  output logic [1:0] phase_cnt
);
  always_ff @(posedge clk_fast) begin
    if (!rst_n) phase_cnt <= 2'd0;
    else        phase_cnt <= phase_cnt + 2'd1;
  end

  always_ff @(posedge clk_slow) begin
    if (!rst_n) gnt <= 1'b0;
    else        gnt <= (phase_cnt == 2'd0) || !gnt;
  end

  // Safe: `gnt` toggles on every slow clock when not forced high, so `s_eventually gnt` holds.
  a_live_safe: assert property (@(posedge clk_slow) disable iff (!rst_n) req |-> s_eventually gnt);

  // Unsafe: `req` can stay 0 forever after being raised, or `gnt` is not permanently 1.
  a_live_cex:  assert property (@(posedge clk_slow) disable iff (!rst_n) req |-> s_eventually (gnt && req));
endmodule
"#,
    )
    .unwrap();

    let mut sess = Session::new(eng, dir.join("work"));
    sess.design.files.push(sv);
    sess.elaborate(Some("mc_live".into())).unwrap();
    sess.clocks.push(Clock {
        signal: "clk_fast".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess.clocks.push(Clock {
        signal: "clk_slow".into(),
        edge: "posedge",
        factor: 2,
        phase: 0,
    });
    sess.reset = Some("!rst_n".into());
    sess.time_limit = Duration::from_secs(20);
    sess.prove(&[]).unwrap();

    let safe_p = sess
        .props
        .iter()
        .find(|p| p.name.ends_with("a_live_safe"))
        .unwrap();
    assert!(
        matches!(safe_p.status, Status::Proven { .. }),
        "multi-clock safe liveness should be Proven, got {:?}",
        safe_p.status
    );

    let cex_p = sess
        .props
        .iter()
        .find(|p| p.name.ends_with("a_live_cex"))
        .unwrap();
    assert!(
        matches!(cex_p.status, Status::Cex { .. }),
        "multi-clock unsafe liveness should be Cex, got {:?}",
        cex_p.status
    );
    assert!(
        cex_p.trace.is_some(),
        "multi-clock liveness CEX must produce a replayed VCD trace"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn auto_memory_abstraction_proves_safe_and_never_reports_spurious_abstract_cex() {
    let Some(bit_only) = bit_engines() else {
        return;
    };
    let dir = temp_dir("auto_mem_abs");

    // 1. Safe wide-memory (8192-word `Sort::Array`) coherence property tracking 1 slot:
    //    With bit-level engines only, the primary portfolio returns `Undetermined`
    //    (cannot bit-blast `Sort::Array`), and `try_auto_memory_abstraction` proves
    //    it `Safe` automatically via `[mem-abs-1slot]`!
    let sv_safe = dir.join("mem_abs_safe.sv");
    std::fs::write(
        &sv_safe,
        r#"
module mem_abs_safe (
  input  logic        clk,
  input  logic        rst_n,
  input  logic        wr_en,
  input  logic [12:0] wr_addr,
  input  logic [15:0] wr_data,
  output logic [15:0] rd_data
);
  logic [15:0] mem [0:8191];
  logic [12:0] last_addr;
  logic [15:0] last_data;
  logic        has_write;

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      has_write <= 1'b0;
      last_addr <= 13'd0;
      last_data <= 16'd0;
    end else if (wr_en) begin
      mem[wr_addr] <= wr_data;
      last_addr    <= wr_addr;
      last_data    <= wr_data;
      has_write    <= 1'b1;
    end
  end

  assign rd_data = mem[last_addr];

  a_coherent_1slot: assert property (
    @(posedge clk) disable iff (!rst_n)
      has_write |-> (rd_data == last_data)
  );
endmodule
"#,
    )
    .unwrap();

    let mut sess_safe = Session::new(bit_only.clone(), dir.join("work_safe"));
    sess_safe.design.files.push(sv_safe);
    sess_safe.elaborate(Some("mem_abs_safe".into())).unwrap();
    sess_safe.clocks.push(Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess_safe.reset = Some("!rst_n".into());
    sess_safe.time_limit = Duration::from_secs(15);
    sess_safe.prove(&[]).unwrap();

    let p_safe = sess_safe
        .props
        .iter()
        .find(|p| p.name.ends_with("a_coherent_1slot"))
        .unwrap();
    assert!(
        matches!(
            &p_safe.status,
            Status::Proven { engine, .. } if engine.contains("[mem-abs-1slot]") || engine.contains("[mem-abs-2slot]")
        ),
        "expected automatic memory abstraction proof, got {:?}",
        p_safe.status
    );

    // 2. Soundness test: Safe 8192-word `Sort::Array` property that requires 3
    //    distinct tracked addresses simultaneously (`a0`, `a1`, `a2`).
    //    Both 1-slot AND 2-slot abstractions have SPURIOUS abstract CEXs!
    //    With bit-level engines only (no word solver to prove concrete model),
    //    `Session::prove` MUST NEVER report `Status::Cex`!
    let sv_spurious = dir.join("mem_abs_3addr.sv");
    std::fs::write(
        &sv_spurious,
        r#"
module mem_abs_3addr (
  input  logic        clk,
  input  logic        rst_n,
  output logic [7:0]  check_val
);
  logic [7:0] mem [0:8191];
  logic [1:0] step;

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      step <= 2'd0;
    end else begin
      if (step == 2'd0) begin
        mem[13'd0] <= 8'hAA;
        step <= 2'd1;
      end else if (step == 2'd1) begin
        mem[13'd1] <= 8'hBB;
        step <= 2'd2;
      end else if (step == 2'd2) begin
        mem[13'd2] <= 8'hCC;
        step <= 2'd3;
      end
    end
  end

  assign check_val = mem[13'd0];

  // After writing addr 0, then addr 1, then addr 2 (3 distinct addresses!),
  // addr 0 is evicted from a 1-slot or 2-slot MRU cache, producing a spurious
  // abstract CEX, whereas concrete `mem[0]` is ALWAYS `8'hAA` at `step == 3`!
  a_needs_3_slots: assert property (
    @(posedge clk) disable iff (!rst_n)
      (step == 2'd3) |-> (check_val == 8'hAA)
  );
endmodule
"#,
    )
    .unwrap();

    let mut sess_sp = Session::new(bit_only, dir.join("work_spurious"));
    sess_sp.design.files.push(sv_spurious);
    sess_sp.elaborate(Some("mem_abs_3addr".into())).unwrap();
    sess_sp.clocks.push(Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess_sp.reset = Some("!rst_n".into());
    sess_sp.time_limit = Duration::from_secs(10);
    sess_sp.prove(&[]).unwrap();

    let p_sp = sess_sp
        .props
        .iter()
        .find(|p| p.name.ends_with("a_needs_3_slots"))
        .unwrap();
    assert!(
        !matches!(p_sp.status, Status::Cex { .. }),
        "spurious abstract memory CEX must NEVER be reported as Status::Cex, got {:?}",
        p_sp.status
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn wkind_array_cex_emits_real_vcd_trace_in_session_instead_of_withdrawing() {
    if !informal_bitwuzla::available() {
        informal_engine::tool_missing("needs Bitwuzla");
        return;
    }
    let Some(eng) = all_engines() else { return };
    let dir = temp_dir("wkind_array_vcd");
    let sv = dir.join("sram_bug.sv");
    std::fs::write(
        &sv,
        r#"
module sram_bug (
  input  logic        clk,
  input  logic        rst_n,
  input  logic        wr_en,
  input  logic [12:0] wr_addr,
  input  logic [15:0] wr_data,
  output logic [15:0] rd_data
);
  logic [15:0] mem [0:8191];
  logic [12:0] last_addr;
  logic [15:0] last_data;
  logic        valid;

  always_ff @(posedge clk) begin
    if (!rst_n) begin
      valid     <= 1'b0;
      last_addr <= 13'd0;
      last_data <= 16'd0;
    end else if (wr_en) begin
      // Intentional bug: corrupt LSB when wr_addr == 13'd5.
      mem[wr_addr] <= (wr_addr == 13'd5) ? (wr_data ^ 16'h0001) : wr_data;
      last_addr    <= wr_addr;
      last_data    <= wr_data;
      valid        <= 1'b1;
    end
  end

  assign rd_data = mem[last_addr];

  a_sram_bug: assert property (
    @(posedge clk) disable iff (!rst_n)
      valid |-> (rd_data == last_data)
  );
endmodule
"#,
    )
    .unwrap();

    let mut sess = Session::new(eng, dir.join("work"));
    sess.design.files.push(sv);
    sess.elaborate(Some("sram_bug".into())).unwrap();
    sess.clocks.push(Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess.reset = Some("!rst_n".into());
    sess.engine_filter = vec!["informal-wkind".into()];
    sess.time_limit = Duration::from_secs(15);
    sess.prove(&[]).unwrap();

    let p = sess
        .props
        .iter()
        .find(|p| p.name.ends_with("a_sram_bug"))
        .unwrap();
    assert!(
        matches!(p.status, Status::Cex { depth: Some(_), .. }),
        "expected confirmed Cex (not withdrawn!) on Sort::Array bug, got {:?}",
        p.status
    );
    let trace_rel = p
        .trace
        .as_deref()
        .expect("array CEX must write a real VCD trace");
    let vcd_text = std::fs::read_to_string(trace_rel)
        .or_else(|_| std::fs::read_to_string(dir.join("work").join(trace_rel)))
        .expect("VCD file must exist on disk");
    assert!(vcd_text.contains("$enddefinitions"), "{vcd_text}");
    assert!(vcd_text.contains("a_sram_bug"), "{vcd_text}");
    let _ = std::fs::remove_dir_all(&dir);
}
