//! Wave F2b Round 1 review regression tests covering all 6 formal-soundness,
//! concurrency, and exactness fixes.

use informal_fpv::compat::{Flavor, Shell};
use informal_fpv::session::{Kind, Session, Status};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static N: AtomicUsize = AtomicUsize::new(0);
        let p = std::env::temp_dir().join(format!(
            "informal_wave_f2b_reg_{tag}_{}_{}",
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

/// Fix 1: `full_period_reset_steps` must scan the post-property netlist `nl`
/// so a clock used only in an RTL/command property (`clk_b` with factor=2,
/// phase=2 alongside `clk_a` with factor=2, phase=0) produces the exact
/// compressed stride and preserves post-reset cycle 0.
#[test]
fn fix1_property_only_clock_included_in_full_period_reset_steps() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    let dir = TempDir::new("prop_only_clk");
    let sv = dir.0.join("prop_only_clk.sv");
    std::fs::write(
        &sv,
        r#"
module prop_only_clk (
    input  logic       clk_a,
    input  logic       clk_b,
    input  logic       rst,
    output logic [3:0] cnt
);
    // Only `clk_a` clocks registers; `clk_b` is referenced only by `a_clk_b_only`.
    always_ff @(posedge clk_a) begin
        if (rst) cnt <= 4'd0;
        else if (cnt < 4'd15) cnt <= cnt + 4'd1;
    end

    // Violated ONLY on `clk_a`'s post-reset cycle 0 (when `cnt == 0` before incrementing to 1).
    a_edge0_bug:  assert property (@(posedge clk_a) disable iff (rst) cnt != 4'd0);
    a_clk_b_only: assert property (@(posedge clk_b) disable iff (rst) cnt <= 4'd15);
endmodule
"#,
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng, dir.0.join("work")), Flavor::Jg);
    sh.eval(&format!(
        r#"
        analyze -sv {{{sv}}}
        elaborate -top prop_only_clk
        clock clk_a -factor 2 -phase 0
        clock clk_b -factor 2 -phase 2
        reset -expression {{rst}}
        prove -all
        "#,
        sv = sv.display()
    ))
    .unwrap();
    assert!(
        matches!(
            status_of(&sh, "prop_only_clk.a_edge0_bug"),
            Status::Cex { .. }
        ),
        "post-reset cycle 0 bug must be caught when clk_b appears only in a property: {:?}",
        status_of(&sh, "prop_only_clk.a_edge0_bug")
    );
    assert!(
        matches!(
            status_of(&sh, "prop_only_clk.a_clk_b_only"),
            Status::Proven { .. }
        ),
        "property-only clock invariant must prove: {:?}",
        status_of(&sh, "prop_only_clk.a_clk_b_only")
    );
}

/// Fix 2: Mixed deterministic + `FreeAsync` clocks with `reset` must NOT apply
/// multi-edge `by_clock` / `skip_cycles` skips that hide post-reset edge-0 bugs
/// when the free `det_tick` leaves deterministic clocks idle during reset.
#[test]
fn fix2_mixed_det_and_free_async_reset_preserves_post_reset_edge0() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    let dir = TempDir::new("mixed_det_async");
    let sv = dir.0.join("mixed_det_async.sv");
    std::fs::write(
        &sv,
        r#"
module mixed_det_async (
    input  logic       clk_det,
    input  logic       clk_det2,
    input  logic       clk_async,
    input  logic       rst,
    output logic       bad,
    output logic [3:0] s,
    output logic       a
);
    // Synchronously reset on `clk_det`: if `det_tick == 0` during `rst`, `bad`
    // retains an arbitrary initial value (1) on `clk_det`'s first post-reset edge
    // and then clears to 0 on all subsequent edges.
    always_ff @(posedge clk_det) begin
        if (rst) bad <= 1'b0;
        else     bad <= 1'b0;
    end
    always_ff @(posedge clk_det2) begin
        if (rst) s <= 4'd0;
        else     s <= s + 4'd1;
    end
    always_ff @(posedge clk_async or posedge rst) begin
        if (rst) a <= 1'b0;
        else     a <= ~a;
    end

    a_det_edge0: assert property (@(posedge clk_det) disable iff (rst) !bad);
endmodule
"#,
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng, dir.0.join("work")), Flavor::Jg);
    sh.eval(&format!(
        r#"
        analyze -sv {{{sv}}}
        elaborate -top mixed_det_async
        clock clk_det -factor 1
        clock clk_det2 -factor 2
        clock -async clk_async
        reset -expression {{rst}}
        prove -all
        "#,
        sv = sv.display()
    ))
    .unwrap();
    assert!(
        matches!(
            status_of(&sh, "mixed_det_async.a_det_edge0"),
            Status::Cex { .. }
        ),
        "post-reset edge-0 bug on deterministic clock must not be masked by by_clock skip in mixed FreeAsync mode: {:?}",
        status_of(&sh, "mixed_det_async.a_det_edge0")
    );
}

/// Fix 3: Parallel `prove_parallel > 1` with `prove_cache` + `--certificate`
/// uses atomic writes and `write_if_certifiable` (zero `cert_dir` scan race
/// and zero stale `file: null` sidecars).
#[test]
fn fix3_parallel_prove_cache_cert_fail_closed_no_race() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    let dir = TempDir::new("par_cert_cache");
    let sv = dir.0.join("quad.sv");
    std::fs::write(
        &sv,
        r#"
module quad (
    input  logic       clk,
    input  logic       rst,
    output logic [3:0] q0,
    output logic [3:0] q1,
    output logic [3:0] q2,
    output logic [3:0] q3
);
    always_ff @(posedge clk) begin
        if (rst) begin
            q0 <= 4'd0;
            q1 <= 4'd0;
            q2 <= 4'd0;
            q3 <= 4'd0;
        end else begin
            if (q0 < 4'd3) q0 <= q0 + 4'd1;
            if (q1 < 4'd4) q1 <= q1 + 4'd1;
            if (q2 < 4'd5) q2 <= q2 + 4'd1;
            if (q3 < 4'd6) q3 <= q3 + 4'd1;
        end
    end
endmodule
"#,
    )
    .unwrap();

    let cache_dir = dir.0.join("cache");
    let cert_dir = dir.0.join("certs");

    // Pass 1: prove `a_0` and `a_2` with real engines to populate valid cached certificates.
    {
        let mut sess = Session::new(eng, dir.0.join("work_warm"));
        sess.design.files.push(sv.clone());
        sess.elaborate(Some("quad".into())).unwrap();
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
        sess.prove_parallel = 4;
        sess.add_property(Kind::Assert, Some("a_0".into()), "q0 <= 4'd3")
            .unwrap();
        sess.add_property(Kind::Assert, Some("a_2".into()), "q2 <= 4'd5")
            .unwrap();
        sess.prove(&[0, 1]).unwrap();
        assert!(matches!(sess.props[0].status, Status::Proven { .. }));
        assert!(matches!(sess.props[1].status, Status::Proven { .. }));
    }

    // Pass 2: run 4 properties concurrently with `prove_parallel = 4` and no engines:
    // `a_0` and `a_2` have valid cached certs, while `a_1` and `a_3` are seeded with
    // uncertifiable invalid invariants.
    let mut sess = Session::new(Vec::new(), dir.0.join("work_par"));
    sess.design.files.push(sv);
    sess.elaborate(Some("quad".into())).unwrap();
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
    sess.prove_parallel = 4;
    sess.add_property(Kind::Assert, Some("a_0".into()), "q0 <= 4'd3")
        .unwrap();
    sess.add_property(Kind::Assert, Some("a_1".into()), "q1 <= 4'd4")
        .unwrap();
    sess.add_property(Kind::Assert, Some("a_2".into()), "q2 <= 4'd5")
        .unwrap();
    sess.add_property(Kind::Assert, Some("a_3".into()), "q3 <= 4'd6")
        .unwrap();

    let bad_cert = informal_engine::Certificate::Invariant {
        clauses: vec![vec![999_999]],
    };
    let fake_status = Status::Proven {
        engine: "informal-ic3".into(),
        ms: 1,
    };
    let fake_stats =
        informal_fpv::stats::ProofStats::of_run(&fake_status, &[], 1, Some(&bad_cert), None);
    for idx in [1usize, 3usize] {
        let model = sess.model_for(idx).unwrap();
        let key = informal_fpv::cache::cache_key(Kind::Assert, &model);
        informal_fpv::cache::store_with_cert(
            &cache_dir,
            &key,
            Kind::Assert,
            &fake_status,
            Some(&fake_stats),
            Some(&model),
            Some(&bad_cert),
        );
    }

    let _ = sess.prove(&[0, 1, 2, 3]);
    assert!(matches!(sess.props[0].status, Status::Proven { .. }));
    assert!(matches!(sess.props[1].status, Status::Undetermined { .. }));
    assert!(matches!(sess.props[2].status, Status::Proven { .. }));
    assert!(matches!(sess.props[3].status, Status::Undetermined { .. }));

    let summaries = informal_bmc::certificate::summaries(&cert_dir).unwrap();
    assert_eq!(
        summaries.len(),
        2,
        "expected only the 2 valid cert sidecars"
    );
    assert!(
        summaries.iter().all(|(_, s)| s.file.is_some()),
        "cert_dir must contain zero `file: null` sidecars: {summaries:?}"
    );
}

/// Fix 4: Overlapping SDC `set_clock_groups -asynchronous` statements refine
/// partitions across all statements, and internal generated clocks are skipped
/// with a warning instead of corrupting `async_clock_groups`.
#[test]
fn fix4_overlapping_sdc_async_partition_refinement_and_genclk() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    let dir = TempDir::new("sdc_partition");
    let sv = dir.0.join("three_clk.sv");
    std::fs::write(
        &sv,
        r#"
module three_clk (
    input  logic       clk_a,
    input  logic       clk_b,
    input  logic       clk_c,
    input  logic       rst,
    output logic [3:0] tx_a,
    output logic [3:0] rx_b,
    output logic [3:0] c_cnt
);
    logic clk_div;
    always_ff @(posedge clk_a or posedge rst) begin
        if (rst) begin
            tx_a    <= 4'd0;
            clk_div <= 1'b0;
        end else begin
            tx_a    <= tx_a + 4'd1;
            clk_div <= ~clk_div;
        end
    end
    always_ff @(posedge clk_b or posedge rst) begin
        if (rst) rx_b <= 4'd0;
        else     rx_b <= tx_a;
    end
    always_ff @(posedge clk_c or posedge rst) begin
        if (rst) c_cnt <= 4'd0;
        else     c_cnt <= c_cnt + 4'd1;
    end
endmodule
"#,
    )
    .unwrap();

    let sdc = dir.0.join("overlap.sdc");
    std::fs::write(
        &sdc,
        r#"
create_clock -name clk_a -period 10 [get_ports clk_a]
create_clock -name clk_b -period 10 [get_ports clk_b]
create_clock -name clk_c -period 13 [get_ports clk_c]
create_generated_clock -name clk_div -source [get_ports clk_a] -divide_by 2 [get_pins clk_div]
set_clock_groups -asynchronous -group {clk_a clk_b} -group {clk_c}
set_clock_groups -asynchronous -group {clk_a} -group {clk_b}
set_clock_groups -asynchronous -group {clk_div} -group {clk_c}
"#,
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng, dir.0.join("work")), Flavor::Jg);
    sh.eval(&format!(
        r#"
        analyze -sv {{{sv}}}
        elaborate -top three_clk
        reset -expression {{rst}}
        read_sdc -apply {{{sdc}}}
        assert -name a_ab_cdc {{@(posedge clk_b) disable iff (rst) (rx_b == tx_a) |=> (rx_b == tx_a || rx_b + 4'd1 == tx_a)}}
        prove -all
        "#,
        sv = sv.display(),
        sdc = sdc.display()
    ))
    .unwrap();

    assert_eq!(
        sh.session.borrow().async_clock_groups,
        vec![
            vec!["clk_a".to_string()],
            vec!["clk_b".to_string()],
            vec!["clk_c".to_string()],
        ],
        "overlapping set_clock_groups -asynchronous must refine into 3 distinct input-port groups and omit internal clk_div"
    );
    assert!(
        matches!(status_of(&sh, "a_ab_cdc"), Status::Cex { .. }),
        "CDC bug between clk_a and clk_b must be caught after partition refinement: {:?}",
        status_of(&sh, "a_ab_cdc")
    );
}

/// Fix 5: Mutual cleanup when switching between deterministic and async clocks,
/// plus scale-invariant fail-closed `normalize_clock_periods`.
#[test]
fn fix5_clock_redeclaration_cleanup_and_scale_invariant_periods() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    let dir = TempDir::new("clk_redecl");
    let sv = dir.0.join("two_clk.sv");
    std::fs::write(
        &sv,
        r#"
module two_clk (
    input  logic       clk_a,
    input  logic       clk_b,
    input  logic       rst,
    output logic [3:0] a,
    output logic [3:0] b
);
    always_ff @(posedge clk_a or posedge rst) begin
        if (rst) a <= 4'd0;
        else     a <= a + 4'd1;
    end
    always_ff @(posedge clk_b or posedge rst) begin
        if (rst) b <= 4'd0;
        else     b <= b + 4'd1;
    end
endmodule
"#,
    )
    .unwrap();

    // Scale-invariant SI-unit periods (`1e-9` & `1.5e-9` -> factors `2` & `3`) and
    // fail-closed unrepresentable ratio (`3.333` & `5.0` -> Err).
    let sh_vcf = Shell::new(
        Session::new(eng.clone(), dir.0.join("work_vcf")),
        Flavor::Vcf,
    );
    sh_vcf
        .eval(&format!(
            r#"
            read_file -format sverilog -top two_clk {{{sv}}}
            create_clock clk_a -period 1e-9
            create_clock clk_b -period 1.5e-9
            "#,
            sv = sv.display()
        ))
        .unwrap();
    {
        let sess = sh_vcf.session.borrow();
        let a = sess.clocks.iter().find(|c| c.signal == "clk_a").unwrap();
        let b = sess.clocks.iter().find(|c| c.signal == "clk_b").unwrap();
        assert_eq!((a.factor, b.factor), (2, 3));
    }
    let sh_vcf2 = Shell::new(
        Session::new(eng.clone(), dir.0.join("work_vcf2")),
        Flavor::Vcf,
    );
    sh_vcf2
        .eval(&format!(
            r#"
            read_file -format sverilog -top two_clk {{{sv}}}
            create_clock clk_a -period 3.333
            "#,
            sv = sv.display()
        ))
        .unwrap();
    let err = sh_vcf2
        .eval("create_clock clk_b -period 5.0")
        .expect_err("3.333 vs 5.0 (3333:5000 > 4096) must fail closed instead of rounding");
    assert!(
        err.to_string().contains("exact integer ratio"),
        "unexpected error: {err}"
    );

    // Mutual cleanup between `clock -async` and deterministic `clock` / `create_clock`.
    let sh_jg = Shell::new(Session::new(eng, dir.0.join("work_jg")), Flavor::Jg);
    sh_jg
        .eval(&format!(
            r#"
            analyze -sv {{{sv}}}
            elaborate -top two_clk
            reset -expression {{rst}}
            clock -async clk_b
            clock clk_b -factor 2
            "#,
            sv = sv.display()
        ))
        .unwrap();
    assert!(
        sh_jg.session.borrow().async_clock_groups.is_empty(),
        "re-declaring clk_b with deterministic `clock` must remove it from async_clock_groups"
    );
    sh_jg
        .eval(
            r#"
            clock -async clk_b
            vcf::create_clock clk_b -period 10
            "#,
        )
        .unwrap();
    assert!(
        sh_jg.session.borrow().async_clock_groups.is_empty(),
        "re-declaring clk_b with `create_clock` must remove it from async_clock_groups"
    );

    // Deterministic `clock clk_a -factor 2 -phase 1` -> `clock -async {clk_a clk_b}`
    // must reset `clk_a` to `(1, 0)` so lowering succeeds cleanly in `sv-btor2`.
    sh_jg
        .eval(
            r#"
            clock clk_a -factor 2 -phase 1
            clock -async {clk_a clk_b}
            assert -name a_eq {a == b}
            prove -all
            "#,
        )
        .unwrap();
    {
        let sess = sh_jg.session.borrow();
        let a = sess.clocks.iter().find(|c| c.signal == "clk_a").unwrap();
        assert_eq!((a.factor, a.phase), (1, 0));
        assert_eq!(
            sess.async_clock_groups,
            vec![vec!["clk_a".to_string(), "clk_b".to_string()]]
        );
    }
    assert!(
        matches!(status_of(&sh_jg, "a_eq"), Status::Proven { .. }),
        "re-declared synchronous async group must lower and prove cleanly: {:?}",
        status_of(&sh_jg, "a_eq")
    );
}

/// Fix 6: `blast_exclude` uses the exact `<top>.`-qualified path so abstracting
/// `top.mem` does NOT suppress blasting on an unrelated submodule `top.u_sub.mem`.
#[test]
fn fix6_exact_top_qualified_blast_exclude_does_not_match_submodule() {
    let eng = informal_bmc::engines();
    if eng.is_empty() {
        informal_engine::tool_missing("needs CaDiCaL");
        return;
    }

    let dir = TempDir::new("exact_blast_excl");
    let sv = dir.0.join("hier_mem.sv");
    std::fs::write(
        &sv,
        r#"
module sub_mem (
    input  logic        clk,
    input  logic        rst,
    input  logic        we,
    input  logic [1:0]  addr,
    input  logic [15:0] din,
    output logic [15:0] dout
);
    logic [15:0] mem [0:3];
    always_ff @(posedge clk) begin
        if (!rst && we) mem[addr] <= din;
    end
    assign dout = mem[addr];
endmodule

module hier_mem (
    input  logic        clk,
    input  logic        rst,
    input  logic        we,
    input  logic [1:0]  addr,
    input  logic [15:0] din,
    output logic [15:0] top_dout,
    output logic [15:0] sub_dout
);
    logic [15:0] mem [0:3];
    logic        last_we;
    logic [1:0]  last_addr;
    logic [15:0] last_din;

    always_ff @(posedge clk) begin
        if (rst) begin
            last_we   <= 1'b0;
            last_addr <= 2'd0;
            last_din  <= 16'd0;
        end else begin
            last_we   <= we;
            last_addr <= addr;
            last_din  <= din;
            if (we) mem[addr] <= din;
        end
    end
    assign top_dout = mem[addr];

    sub_mem u_sub (
        .clk  (clk),
        .rst  (rst),
        .we   (we),
        .addr (addr),
        .din  (din),
        .dout (sub_dout)
    );
endmodule
"#,
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng, dir.0.join("work")), Flavor::Jg);
    sh.eval(&format!(
        r#"
        analyze -sv {{{sv}}}
        elaborate -top hier_mem
        clock clk
        reset -expression {{rst}}
        assert -name a_top_data {{(last_we && addr == last_addr) |-> (top_dout == last_din)}}
        assert -name a_sub_data {{(last_we && addr == last_addr) |-> (sub_dout == last_din)}}
        abstract -memory hier_mem.mem -slots 0
        prove -all
        "#,
        sv = sv.display()
    ))
    .unwrap();

    // `u_sub.mem` must have been blasted into registers (NOT left as a `sort array`).
    let sub_model = sh.session.borrow().model_for(1).unwrap();
    assert!(
        !sub_model.contains("sort array"),
        "unabstracted submodule u_sub.mem must still be register-blasted:\n{sub_model}"
    );
    assert!(
        matches!(status_of(&sh, "a_top_data"), Status::Cex { .. }),
        "abstracted hier_mem.mem (-slots 0) must yield free-read CEX: {:?}",
        status_of(&sh, "a_top_data")
    );
    assert!(
        matches!(status_of(&sh, "a_sub_data"), Status::Proven { .. }),
        "unabstracted u_sub.mem must prove cleanly: {:?}",
        status_of(&sh, "a_sub_data")
    );
}
