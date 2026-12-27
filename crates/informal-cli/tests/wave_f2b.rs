//! Wave F2b end-to-end integration tests:
//! 1. Bit-budgeted memory blasting (`BLAST_MAX_BITS`), automatic `abstract -memory`
//!    blast exclusion (`-slots 0` and `-slots 2`), `elaborate -bbox_a_bits`, and
//!    `set_lowering blast_max_bits` Tier-2 cache invalidation.
//! 2. Aligned multi-clock `steps_per_cycle == 1` and `create_clock -period`
//!    exact integer ratio normalization.
//! 3. `FreeAsync` CDC verification via `clock -async` and `read_sdc`
//!    (`set_clock_groups -asynchronous`).
//! 4. Fail-closed `prove_cache` + `--certificate` stale `file: null` sidecar cleanup.

use informal_fpv::compat::{Flavor, Shell};
use informal_fpv::session::{Kind, Session, Status};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static N: AtomicUsize = AtomicUsize::new(0);
        let p = std::env::temp_dir().join(format!(
            "informal_wave_f2b_{tag}_{}_{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p).unwrap();
        Self(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn status_of(sh: &Shell, name: &str) -> Status {
    sh.session
        .borrow()
        .props
        .iter()
        .find(|p| p.name == name)
        .unwrap_or_else(|| panic!("missing property `{name}`"))
        .status
        .clone()
}

#[test]
fn wide_memory_bit_budget_abstract_exclusion_bbox_bits_and_tier2_cache() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    // --- A: Unused wide 8 x 2197b FIFO payload stays unblasted under BLAST_MAX_BITS
    // and is stripped out by COI pruning for control-path assertions. ---
    {
        let dir = TempDir::new("wide_fifo");
        let sv = dir.0.join("wide_fifo.sv");
        std::fs::write(
            &sv,
            r#"
module wide_fifo (
    input  logic          clk,
    input  logic          rst,
    input  logic          push,
    input  logic          pop,
    input  logic [2196:0] din,
    output logic [2196:0] dout,
    output logic [3:0]    count
);
    logic [2196:0] mem [0:7];
    logic [2:0]    wptr, rptr;

    always_ff @(posedge clk) begin
        if (rst) begin
            wptr  <= 3'd0;
            rptr  <= 3'd0;
            count <= 4'd0;
        end else begin
            if (push && count < 4'd8) begin
                mem[wptr] <= din;
                wptr <= wptr + 3'd1;
            end
            if (pop && count > 4'd0) begin
                rptr <= rptr + 3'd1;
            end
            case ({push && count < 4'd8, pop && count > 4'd0})
                2'b10: count <= count + 4'd1;
                2'b01: count <= count - 4'd1;
                default: ;
            endcase
        end
    end

    assign dout = mem[rptr];
endmodule
"#,
        )
        .unwrap();

        let sh = Shell::new(Session::new(eng.clone(), dir.0.join("work")), Flavor::Jg);
        sh.eval(&format!(
            r#"
            analyze -sv {{{sv}}}
            elaborate -top wide_fifo
            clock clk
            reset -expression {{rst}}
            assert -name a_count_bound {{count <= 4'd8}}
            prove -all
            "#,
            sv = sv.display()
        ))
        .unwrap();
        assert!(
            matches!(status_of(&sh, "a_count_bound"), Status::Proven { .. }),
            "expected Proven, got {:?}",
            status_of(&sh, "a_count_bound")
        );
        let pruned = sh.session.borrow().model_for(0).unwrap();
        assert!(
            !pruned.contains("2197"),
            "unused 8x2197b payload must be stripped from COI-pruned model:\n{pruned}"
        );
    }

    // --- B: Small 8 x 32b memory targeted by `abstract -memory` is automatically
    // excluded from register blasting (`blast_exclude`), working for both `-slots 0`
    // and `-slots 2`. ---
    {
        let dir = TempDir::new("abs_mem_excl");
        let sv = dir.0.join("small_mem.sv");
        std::fs::write(
            &sv,
            r#"
module small_mem (
    input  logic        clk,
    input  logic        rst,
    input  logic        we,
    input  logic [2:0]  waddr,
    input  logic [31:0] wdata,
    input  logic [2:0]  raddr,
    output logic [31:0] rdata,
    output logic [3:0]  writes
);
    logic [31:0] mem [0:7];
    logic        last_we;
    logic [2:0]  last_addr;
    logic [31:0] last_data;

    always_ff @(posedge clk) begin
        if (rst) begin
            writes    <= 4'd0;
            last_we   <= 1'b0;
            last_addr <= 3'd0;
            last_data <= 32'd0;
        end else begin
            last_we   <= we;
            last_addr <= waddr;
            last_data <= wdata;
            if (we) begin
                mem[waddr] <= wdata;
                if (writes < 4'd10) writes <= writes + 4'd1;
            end
        end
    end

    assign rdata = mem[raddr];
endmodule
"#,
        )
        .unwrap();

        let sh = Shell::new(Session::new(eng.clone(), dir.0.join("work")), Flavor::Jg);
        sh.eval(&format!(
            r#"
            analyze -sv {{{sv}}}
            elaborate -top small_mem
            clock clk
            reset -expression {{rst}}
            assert -name a_ctrl {{writes <= 4'd10}}
            assert -name a_data {{(last_we && raddr == last_addr) |-> (rdata == last_data)}}
            abstract -memory mem -slots 0
            prove -all
            "#,
            sv = sv.display()
        ))
        .unwrap();
        assert!(
            matches!(status_of(&sh, "a_ctrl"), Status::Proven { .. }),
            "control assertion must prove under -slots 0: {:?}",
            status_of(&sh, "a_ctrl")
        );

        // Now verify `-slots 2` proves the read-after-write data invariant cleanly.
        sh.eval(
            r#"
            abstract -clear
            abstract -memory mem -slots 2
            prove -property a_data
            "#,
        )
        .unwrap();
        assert!(
            matches!(status_of(&sh, "a_data"), Status::Proven { .. }),
            "read-after-write invariant must prove under -slots 2 on an 8x32b memory: {:?}",
            status_of(&sh, "a_data")
        );
    }

    // --- C: `elaborate -bbox_a_bits 4096` black-boxes an 8x1024b memory (8192 bits)
    // while keeping an 8x16b memory (128 bits) intact. ---
    {
        let dir = TempDir::new("bbox_a_bits");
        let sv = dir.0.join("dual_mem.sv");
        std::fs::write(
            &sv,
            r#"
module dual_mem (
    input  logic          clk,
    input  logic          rst,
    input  logic          we,
    input  logic [2:0]    addr,
    input  logic [15:0]   s_din,
    input  logic [1023:0] b_din,
    output logic [15:0]   s_dout,
    output logic [1023:0] b_dout
);
    logic [15:0]   small_mem [0:7];
    logic [1023:0] big_mem   [0:7];
    logic          last_we;
    logic [2:0]    last_addr;
    logic [15:0]   last_s;
    logic [1023:0] last_b;

    always_ff @(posedge clk) begin
        if (rst) begin
            last_we   <= 1'b0;
            last_addr <= 3'd0;
            last_s    <= 16'd0;
            last_b    <= 1024'd0;
        end else begin
            last_we   <= we;
            last_addr <= addr;
            last_s    <= s_din;
            last_b    <= b_din;
            if (we) begin
                small_mem[addr] <= s_din;
                big_mem[addr]   <= b_din;
            end
        end
    end

    assign s_dout = small_mem[addr];
    assign b_dout = big_mem[addr];
endmodule
"#,
        )
        .unwrap();

        let sh = Shell::new(Session::new(eng.clone(), dir.0.join("work")), Flavor::Jg);
        sh.eval(&format!(
            r#"
            analyze -sv {{{sv}}}
            elaborate -top dual_mem -bbox_a_bits 4096
            clock clk
            reset -expression {{rst}}
            assert -name a_small {{(last_we && addr == last_addr) |-> (s_dout == last_s)}}
            assert -name a_big   {{(last_we && addr == last_addr) |-> (b_dout == last_b)}}
            prove -all
            "#,
            sv = sv.display()
        ))
        .unwrap();
        assert_eq!(sh.session.borrow().design.bbox_a_bits, Some(4096));
        assert!(
            matches!(status_of(&sh, "a_small"), Status::Proven { .. }),
            "8x16b memory (<4096 bits) must remain intact: {:?}",
            status_of(&sh, "a_small")
        );
        assert!(
            matches!(status_of(&sh, "a_big"), Status::Cex { .. }),
            "8x1024b memory (>=4096 bits) must be black-boxed to free reads: {:?}",
            status_of(&sh, "a_big")
        );
        sh.eval("elaborate -top dual_mem -disable_auto_bbox")
            .unwrap();
        assert_eq!(sh.session.borrow().design.bbox_a_bits, None);
    }

    // --- D: `set_lowering blast_max_bits` controls array blasting and invalidates
    // Tier-2 cache while keeping Tier-1 compilation hot. ---
    {
        let dir = TempDir::new("tier2_blast");
        let sv = dir.0.join("mid_mem.sv");
        std::fs::write(
            &sv,
            r#"
module mid_mem (
    input  logic        clk,
    input  logic        rst,
    input  logic        we,
    input  logic [1:0]  addr,
    input  logic [63:0] din,
    output logic [63:0] dout
);
    logic [63:0] mem [0:3];
    always_ff @(posedge clk) begin
        if (!rst && we) mem[addr] <= din;
    end
    assign dout = mem[addr];
endmodule
"#,
        )
        .unwrap();

        let sh = Shell::new(Session::new(eng, dir.0.join("work")), Flavor::Jg);
        sh.eval(&format!(
            r#"
            analyze -sv {{{sv}}}
            set_lowering blast_max_bits 128
            elaborate -top mid_mem
            clock clk
            reset -expression {{rst}}
            assert -name a_nz {{dout == dout}}
            "#,
            sv = sv.display()
        ))
        .unwrap();
        assert_eq!(sh.eval("set_lowering blast_max_bits").unwrap(), "128");
        let m_unblasted = sh.session.borrow().task_model("<embedded>").unwrap();
        assert!(
            m_unblasted.contains("sort array"),
            "4x64b (256-bit) memory must remain an array when blast_max_bits=128:\n{m_unblasted}"
        );

        let before = informal_svlang::cache_stats();
        sh.eval("set_lowering blast_max_bits off").unwrap();
        assert_eq!(sh.eval("set_lowering blast_max_bits").unwrap(), "off");
        let m_blasted = sh.session.borrow().task_model("<embedded>").unwrap();
        let after = informal_svlang::cache_stats();
        assert!(
            !m_blasted.contains("sort array"),
            "4x64b memory must blast when blast_max_bits=off:\n{m_blasted}"
        );
        assert_eq!(
            after.tier1_compiles, before.tier1_compiles,
            "toggling blast_max_bits must keep Tier-1 compilation cached"
        );
        assert!(
            after.tier2_lowers > before.tier2_lowers,
            "toggling blast_max_bits must trigger a Tier-2 netlist cache miss (before={before:?}, after={after:?})"
        );
    }
}

#[test]
fn aligned_multiclock_and_create_clock_period_ratios() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    let dir = TempDir::new("clock_ratios");
    let sv = dir.0.join("two_cnt.sv");
    std::fs::write(
        &sv,
        r#"
module two_cnt (
    input  logic       clk_fast,
    input  logic       clk_slow,
    input  logic       rst,
    output logic [3:0] f_cnt,
    output logic [3:0] s_cnt
);
    always_ff @(posedge clk_fast) begin
        if (rst) f_cnt <= 4'd0;
        else     f_cnt <= f_cnt + 4'd1;
    end
    always_ff @(posedge clk_slow) begin
        if (rst) s_cnt <= 4'd0;
        else     s_cnt <= s_cnt + 4'd1;
    end
endmodule
"#,
    )
    .unwrap();

    // --- A: Equal-period posedge clocks collapse to steps_per_cycle == 1 (`half_cycle == false`) ---
    let sh = Shell::new(
        Session::new(eng.clone(), dir.0.join("work_eq")),
        Flavor::Vcf,
    );
    sh.eval(&format!(
        r#"
        read_file -format sverilog -top two_cnt {{{sv}}}
        create_clock clk_fast -period 10
        create_clock clk_slow -period 10
        create_reset rst -sense high
        fvassert a_eq -expr {{f_cnt == s_cnt}}
        "#,
        sv = sv.display()
    ))
    .unwrap();
    {
        let sess = sh.session.borrow();
        let btor = sess.task_model("<embedded>").unwrap();
        assert!(
            !btor.contains("_clock_phase"),
            "aligned equal-period posedge clocks must collapse without a phase counter:\n{btor}"
        );
        let req = informal_svlang::Request {
            files: vec![sv.clone()],
            top: Some("two_cnt".into()),
            clocks: vec![("clk_fast".into(), 1, 0), ("clk_slow".into(), 1, 0)],
            reset: Some("rst".into()),
            ..Default::default()
        };
        let lowered = informal_svlang::lower(&req);
        assert!(
            lowered.ok && !lowered.half_cycle,
            "aligned equal-period posedge clocks must lower with steps_per_cycle == 1"
        );
    }
    sh.eval("check_fv").unwrap();
    assert!(
        matches!(status_of(&sh, "a_eq"), Status::Proven { .. }),
        "equal-period counters must stay equal: {:?}",
        status_of(&sh, "a_eq")
    );

    // --- B: 10ns vs 20ns produces exact 1:2 clock factors, verified formally ---
    let sh2 = Shell::new(Session::new(eng, dir.0.join("work_ratio")), Flavor::Vcf);
    sh2.eval(&format!(
        r#"
        read_file -format sverilog -top two_cnt {{{sv}}}
        create_clock clk_fast -period 10
        create_clock clk_slow -period 20
        create_reset rst -sense high
        fvassert a_ratio -expr {{((s_cnt - 4'd1) << 1) == (f_cnt & 4'hE)}}
        fvassert a_same  -expr {{s_cnt == f_cnt}}
        check_fv
        "#,
        sv = sv.display()
    ))
    .unwrap();
    {
        let sess = sh2.session.borrow();
        let f = sess.clocks.iter().find(|c| c.signal == "clk_fast").unwrap();
        let s = sess.clocks.iter().find(|c| c.signal == "clk_slow").unwrap();
        assert_eq!((f.factor, s.factor), (1, 2));
    }
    assert!(
        matches!(status_of(&sh2, "a_ratio"), Status::Proven { .. }),
        "1:2 clock ratio invariant must prove: {:?}",
        status_of(&sh2, "a_ratio")
    );
    assert!(
        matches!(status_of(&sh2, "a_same"), Status::Cex { .. }),
        "1:1 equality must fail under 1:2 clock ratio: {:?}",
        status_of(&sh2, "a_same")
    );

    // Fractional periods (2.5 & 5.0 -> 1 & 2) and non-unit ratios (15 & 10 -> 3 & 2),
    // plus invalid period rejection.
    sh2.eval("create_clock clk_fast -period 2.5").unwrap();
    sh2.eval("create_clock clk_slow -period 5.0").unwrap();
    {
        let sess = sh2.session.borrow();
        let f = sess.clocks.iter().find(|c| c.signal == "clk_fast").unwrap();
        let s = sess.clocks.iter().find(|c| c.signal == "clk_slow").unwrap();
        assert_eq!((f.factor, s.factor), (1, 2));
    }
    sh2.eval("create_clock clk_slow -period 15").unwrap();
    sh2.eval("create_clock clk_fast -period 10").unwrap();
    {
        let sess = sh2.session.borrow();
        let f = sess.clocks.iter().find(|c| c.signal == "clk_fast").unwrap();
        let s = sess.clocks.iter().find(|c| c.signal == "clk_slow").unwrap();
        assert_eq!((f.factor, s.factor), (2, 3));
    }
    assert!(sh2.eval("create_clock clk_fast -period 0").is_err());
    assert!(sh2.eval("create_clock clk_fast -period -5").is_err());
    assert!(sh2.eval("create_clock clk_fast -period NaN").is_err());
}

#[test]
fn free_async_cdc_via_clock_async_and_read_sdc() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    let dir = TempDir::new("free_async_cdc");
    let sv = dir.0.join("cdc_dut.sv");
    std::fs::write(
        &sv,
        r#"
module cdc_dut (
    input  logic       clk_a,
    input  logic       clk_b,
    input  logic       rst,
    input  logic       go_a,
    output logic [3:0] tx_cnt,
    output logic [3:0] rx_raw,
    output logic       armed_a,
    output logic       sync2_b
);
    logic sync1_b;

    always_ff @(posedge clk_a or posedge rst) begin
        if (rst) begin
            tx_cnt  <= 4'd0;
            armed_a <= 1'b0;
        end else begin
            tx_cnt  <= tx_cnt + 4'd1;
            if (go_a) armed_a <= 1'b1;
        end
    end

    always_ff @(posedge clk_b or posedge rst) begin
        if (rst) begin
            rx_raw  <= 4'd0;
            sync1_b <= 1'b0;
            sync2_b <= 1'b0;
        end else begin
            rx_raw  <= tx_cnt;
            sync1_b <= armed_a;
            sync2_b <= sync1_b;
        end
    end
endmodule
"#,
    )
    .unwrap();

    // --- A: `clock -async` detects broken multi-bit CDC crossing & proves 2-FF sticky invariant ---
    let sh = Shell::new(
        Session::new(eng.clone(), dir.0.join("work_cmd")),
        Flavor::Jg,
    );
    sh.eval(&format!(
        r#"
        analyze -sv {{{sv}}}
        elaborate -top cdc_dut
        clock -async clk_a
        clock -async clk_b
        reset -expression {{rst}}
        assert -name a_cdc_broken {{@(posedge clk_b) disable iff (rst) (rx_raw == tx_cnt) |=> (rx_raw == tx_cnt || rx_raw + 4'd1 == tx_cnt)}}
        assert -name a_sync_safe  {{@(posedge clk_b) disable iff (rst) sync2_b |-> armed_a}}
        prove -all
        "#,
        sv = sv.display()
    ))
    .unwrap();
    assert!(
        matches!(status_of(&sh, "a_cdc_broken"), Status::Cex { .. }),
        "broken multi-bit CDC crossing must return real CEX under clock -async: {:?}",
        status_of(&sh, "a_cdc_broken")
    );
    assert!(
        matches!(status_of(&sh, "a_sync_safe"), Status::Proven { .. }),
        "synchronized sticky invariant must prove under clock -async: {:?}",
        status_of(&sh, "a_sync_safe")
    );
    assert_eq!(sh.eval("set_lowering async_progress").unwrap(), "on");
    sh.eval("set_lowering async_progress off").unwrap();
    assert_eq!(sh.eval("set_lowering async_progress").unwrap(), "off");
    sh.eval("clock -clear").unwrap();
    assert!(sh.session.borrow().async_clock_groups.is_empty());

    // --- B: `read_sdc -apply` with `set_clock_groups -asynchronous` wires FreeAsync ---
    let sdc = dir.0.join("cdc.sdc");
    std::fs::write(
        &sdc,
        r#"
create_clock -name clk_a -period 10 [get_ports clk_a]
create_clock -name clk_b -period 13 [get_ports clk_b]
set_clock_groups -asynchronous -group {clk_a} -group {clk_b}
"#,
    )
    .unwrap();

    let sh_sdc = Shell::new(Session::new(eng, dir.0.join("work_sdc")), Flavor::Jg);
    sh_sdc
        .eval(&format!(
            r#"
            analyze -sv {{{sv}}}
            elaborate -top cdc_dut
            reset -expression {{rst}}
            read_sdc -apply {{{sdc}}}
            assert -name a_cdc_broken {{@(posedge clk_b) disable iff (rst) (rx_raw == tx_cnt) |=> (rx_raw == tx_cnt || rx_raw + 4'd1 == tx_cnt)}}
            assert -name a_sync_safe  {{@(posedge clk_b) disable iff (rst) sync2_b |-> armed_a}}
            prove -all
            "#,
            sv = sv.display(),
            sdc = sdc.display()
        ))
        .unwrap();
    assert_eq!(
        sh_sdc.session.borrow().async_clock_groups,
        vec![vec!["clk_a".to_string()], vec!["clk_b".to_string()]]
    );
    assert!(
        matches!(status_of(&sh_sdc, "a_cdc_broken"), Status::Cex { .. }),
        "broken CDC crossing must return real CEX via read_sdc set_clock_groups -asynchronous: {:?}",
        status_of(&sh_sdc, "a_cdc_broken")
    );
    assert!(
        matches!(status_of(&sh_sdc, "a_sync_safe"), Status::Proven { .. }),
        "synchronized sticky invariant must prove via read_sdc: {:?}",
        status_of(&sh_sdc, "a_sync_safe")
    );
}

#[test]
fn prove_cache_cert_fail_closed_cleans_stale_null_sidecar() {
    let dir = TempDir::new("cert_cleanup");
    let sv = dir.0.join("tiny.sv");
    std::fs::write(
        &sv,
        r#"
module tiny (
    input logic clk,
    input logic rst,
    output logic [3:0] q
);
    always_ff @(posedge clk) begin
        if (rst) q <= 4'd0;
        else if (q < 4'd5) q <= q + 4'd1;
    end
endmodule
"#,
    )
    .unwrap();

    let cache_dir = dir.0.join("cache");
    let cert_dir = dir.0.join("certs");
    // Session with no engines: re-prove will settle as Undetermined (not Proven),
    // verifying that a rejected `file: null` cache certificate leaves no stale
    // `.cert.json` sidecar behind in `cert_dir`.
    let mut sess = Session::new(Vec::new(), dir.0.join("work"));
    sess.design.files.push(sv);
    sess.elaborate(Some("tiny".into())).unwrap();
    sess.clocks.push(informal_fpv::session::Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess.reset = Some("rst".into());
    sess.preconditions = false;
    sess.environment_depth = 0;
    sess.prove_cache = true;
    sess.prove_cache_dir = Some(cache_dir.clone());
    sess.certificates = Some(cert_dir.clone());
    sess.add_property(Kind::Assert, Some("a_le5".into()), "q <= 4'd5")
        .unwrap();

    // Seed cache with a syntactically certifiable but witness-incompatible
    // Invariant certificate (invalid latch lit) so `certificate::write` returns
    // `Ok(Summary { file: None, .. })` and triggers fail-closed cleanup.
    let model = sess.model_for(0).unwrap();
    let key = informal_fpv::cache::cache_key(Kind::Assert, &model);
    let bad_cert = informal_engine::Certificate::Invariant {
        clauses: vec![vec![999_999]],
    };
    let status = Status::Proven {
        engine: "informal-ic3".into(),
        ms: 1,
    };
    let stats = informal_fpv::stats::ProofStats::of_run(&status, &[], 1, Some(&bad_cert), None);
    informal_fpv::cache::store_with_cert(
        &cache_dir,
        &key,
        Kind::Assert,
        &status,
        Some(&stats),
        Some(&model),
        Some(&bad_cert),
    );

    let _ = sess.prove(&[0]);
    assert!(
        matches!(sess.props[0].status, Status::Undetermined { .. }),
        "expected fail-closed fallthrough to Undetermined with no engines, got {:?}",
        sess.props[0].status
    );
    let summaries = informal_bmc::certificate::summaries(&cert_dir).unwrap_or_default();
    assert!(
        summaries.iter().all(|(_, s)| s.file.is_some()),
        "cert_dir must not retain any stale `file: null` sidecar: {summaries:?}"
    );
}
