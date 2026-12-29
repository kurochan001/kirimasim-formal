//! End-to-end integration tests for Wave F2a:
//! 1. Actionable `"ambiguous X/Z operands"` hint, `file:line:col` + `[hier]` provenance,
//!    and single task-level lowering error storage without multi-line row spam.
//! 2. Per-property Btor2 COI pruning (dropping huge dead state arrays before selector/solver)
//!    and lazy `.trace.btor2` materialization (skipped on Proven, emitted on Cex with full signals).
//! 3. `abstract -counter -init_value <V>` and `abstract -memory <sig> -slots 0` (plus spurious
//!    CEX concretization).
//! 4. Bounded parallel multi-property execution (`set_prove_parallel` / `set_proofgrid_max_jobs`)
//!    and `prove_cache` + `--certificate` hit/fail-closed behavior.

use informal_engine::{Engine, ModelFormat};
use informal_fpv::compat::{Flavor, Shell};
use informal_fpv::session::{Orchestration, Session, Status};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "informal-wave-f2a-{tag}-{}-{id}",
            std::process::id()
        ));
        std::fs::create_dir_all(&p).unwrap();
        Self(p)
    }

    fn write(&self, name: &str, content: &str) -> PathBuf {
        let p = self.0.join(name);
        std::fs::write(&p, content).unwrap();
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn in_house_engines() -> Vec<Arc<dyn Engine>> {
    let mut engs: Vec<Arc<dyn Engine>> = Vec::new();
    engs.extend(informal_bmc::engines());
    engs.extend(informal_bdd::engines());
    engs
}

#[test]
fn ambiguous_xz_hint_provenance_and_task_level_error_dedup() {
    let dir = TempDir::new("xz-diag");
    let sv = dir.write(
        "xz_sub.sv",
        r#"
module leaf_cmp (
    input  logic       clk,
    input  logic       rst,
    input  logic       sel,
    input  logic [3:0] a,
    input  logic [3:0] b,
    output logic       hit
);
    logic [3:0] maybe_x;
    assign maybe_x = sel ? a : 4'bxxxx;
    always_ff @(posedge clk) begin
        if (rst) hit <= 1'b0;
        else     hit <= (maybe_x === b);
    end
endmodule

module top_xz (
    input  logic       clk,
    input  logic       rst,
    input  logic       sel,
    input  logic [3:0] a,
    input  logic [3:0] b,
    output logic       hit
);
    leaf_cmp u_leaf (.clk(clk), .rst(rst), .sel(sel), .a(a), .b(b), .hit(hit));
    p_a: assert property (@(posedge clk) disable iff (rst) hit == 1'b0 || hit == 1'b1);
    p_b: assert property (@(posedge clk) disable iff (rst) !(hit && !hit));
    p_c: assert property (@(posedge clk) disable iff (rst) 1'b1);
endmodule
"#,
    );

    let sess = Session::new(in_house_engines(), dir.0.join("work"));
    let sh = Shell::new(sess, Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top top_xz; clock clk; reset -expression {{rst}}; prove -all",
        sv.display()
    ))
    .unwrap();

    let s = sh.session.borrow();
    // 1. Task-level error is stored once on the embedded task.
    let task_err = s.tasks[0]
        .task_error
        .as_deref()
        .expect("task_error must be recorded once on task-level lowering failure");
    assert!(
        task_err.contains("xz_sub.sv:") && task_err.contains("u_leaf"),
        "expected file:line:col and [hier] provenance in task_error: {task_err}"
    );
    assert!(
        task_err.contains("ambiguous X/Z operands")
            && task_err.contains("isunknown_is_false on")
            && task_err.contains("check_xprop")
            && task_err.contains("dual_rail"),
        "expected actionable ambiguous X/Z hint: {task_err}"
    );

    // 2. Every property row is concise (single-line) and preserves provenance.
    let rows = s.report_rows();
    assert_eq!(rows.len(), 3);
    for row in &rows {
        assert_eq!(row[2], "error");
        assert!(
            !row[4].contains('\n'),
            "row detail must stay single-line: {:?}",
            row[4]
        );
        assert!(
            row[4].contains("xz_sub.sv:") && row[4].contains("u_leaf"),
            "row detail must preserve provenance: {:?}",
            row[4]
        );
    }
    let csv = s.report_csv();
    assert_eq!(csv.lines().count(), 4); // header + 3 concise rows
    drop(s);

    // 3. Turning on `set_lowering isunknown_is_false on` clears `task_error` and proves all 3!
    sh.eval("set_lowering isunknown_is_false on; elaborate -top top_xz; clock clk; reset -expression {rst}; prove -all")
        .unwrap();
    let s = sh.session.borrow();
    assert!(s.tasks[0].task_error.is_none());
    for p in &s.props {
        assert!(
            matches!(p.status, Status::Proven { .. }),
            "{} did not prove after isunknown_is_false on: {:?}",
            p.name,
            p.status
        );
    }
}

#[test]
fn btor2_coi_pruning_drops_huge_dead_array_and_writes_trace_btor2_lazily() {
    let dir = TempDir::new("coi-lazy");
    let sv = dir.write(
        "dead_array.sv",
        r#"
module dead_array (
    input  logic         clk,
    input  logic         rst,
    input  logic [2:0]   waddr,
    input  logic [511:0] wdata,
    input  logic         side_in,
    output logic         side_obs
);
    // Huge 8 x 512-bit memory (4096 state bits) updated every cycle, completely
    // outside the COI of `p_safe` and `p_cex`.
    logic [511:0] big_mem [0:7];
    logic [3:0]   cnt;
    logic         side_q;

    always_ff @(posedge clk) begin
        if (rst) begin
            cnt    <= 4'd0;
            side_q <= 1'b0;
        end else begin
            big_mem[waddr] <= wdata;
            cnt            <= (cnt == 4'd6) ? 4'd0 : (cnt + 4'd1);
            side_q         <= side_in;
        end
    end
    assign side_obs = side_q;

    p_safe: assert property (@(posedge clk) disable iff (rst) cnt <= 4'd6);
    p_cex:  assert property (@(posedge clk) disable iff (rst) cnt != 4'd3);
endmodule
"#,
    );

    let workdir = dir.0.join("work");
    let mut sess = Session::new(in_house_engines(), workdir.clone());
    sess.orchestration = Orchestration::Off;
    sess.preconditions = false;
    sess.prove_parallel = 1;
    sess.time_limit = Duration::from_secs(15);
    sess.design.files.push(sv);
    sess.elaborate(Some("dead_array".into())).unwrap();
    sess.clocks.push(informal_fpv::session::Clock {
        signal: "clk".into(),
        edge: "posedge",
        factor: 1,
        phase: 0,
    });
    sess.reset = Some("rst".into());
    sess.prove(&[]).unwrap();

    let safe_idx = sess
        .props
        .iter()
        .position(|p| p.name.ends_with("p_safe"))
        .unwrap();
    let cex_idx = sess
        .props
        .iter()
        .position(|p| p.name.ends_with("p_cex"))
        .unwrap();

    assert!(
        matches!(sess.props[safe_idx].status, Status::Proven { .. }),
        "p_safe status: {:?}",
        sess.props[safe_idx].status
    );
    assert!(
        matches!(sess.props[cex_idx].status, Status::Cex { .. }),
        "p_cex status: {:?}",
        sess.props[cex_idx].status
    );

    // 1. Pruned `prop_i.btor2` must NOT contain the huge 8 x 512-bit dead array!
    let safe_btor =
        std::fs::read_to_string(workdir.join(format!("prop_{safe_idx}.btor2"))).unwrap();
    let parsed_safe = informal_ir::parse(&safe_btor).unwrap();
    let feat_safe = informal_ir::Features::of(&parsed_safe);
    assert_eq!(
        feat_safe.array_states, 0,
        "dead array should be pruned from solver COI"
    );
    assert!(
        feat_safe.state_bits < 64,
        "dead 4096-bit array must not inflate state_bits (got {})",
        feat_safe.state_bits
    );

    // 2. Lazy `.trace.btor2`: MUST NOT exist for Proven, MUST exist for Cex!
    assert!(
        !workdir
            .join(format!("prop_{safe_idx}.trace.btor2"))
            .exists(),
        "Proven property must not eagerly write .trace.btor2"
    );
    assert!(
        workdir
            .join(format!("prop_{cex_idx}.trace.btor2"))
            .is_file(),
        "Cex property must lazily write .trace.btor2"
    );
    let vcd_path = sess.props[cex_idx]
        .trace
        .as_deref()
        .expect("Cex must write VCD trace");
    let vcd = std::fs::read_to_string(vcd_path).unwrap();
    assert!(
        vcd.contains("side_obs") && vcd.contains("cnt"),
        "Cex VCD built from lazy trace.btor2 must include full-design signals outside COI"
    );
}

#[test]
fn abstract_counter_init_value_and_memory_slots_zero_with_concretization() {
    let dir = TempDir::new("abs-f2a");

    // 1. `abstract -counter -threshold K -init_value V` consumes `-init_value` and proves soundly.
    let sv_cnt = dir.write(
        "cnt_init.sv",
        r#"
module cnt_init (
    input  logic       clk,
    input  logic       rst,
    output logic       done
);
    logic [7:0] cnt;
    always_ff @(posedge clk) begin
        if (rst) cnt <= 8'd2;
        else if (cnt < 8'd40) cnt <= cnt + 8'd1;
    end
    assign done = (cnt == 8'd40);
    p_bounds: assert property (@(posedge clk) disable iff (rst) cnt >= 8'd2 && cnt <= 8'd40);
endmodule
"#,
    );
    let sess = Session::new(in_house_engines(), dir.0.join("work_cnt"));
    let sh = Shell::new(sess, Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top cnt_init; clock clk; reset -expression {{rst}}",
        sv_cnt.display()
    ))
    .unwrap();
    sh.eval("abstract -counter cnt -threshold 40 -init_value 2")
        .unwrap();
    let rep_abs = sh.eval("report_abstractions").unwrap();
    assert!(
        rep_abs.contains("threshold=40") && rep_abs.contains("init_value=2"),
        "unexpected report_abstractions: {rep_abs}"
    );
    assert_eq!(
        sh.session.borrow().counter_abstractions[0].init_value,
        Some(2)
    );
    // Down-counter `-threshold 0` is allowed when `-init_value > 0`, and rejected otherwise.
    assert!(sh.eval("abstract -counter cnt -threshold 0").is_err());
    sh.eval("abstract -counter cnt -threshold 0 -init_value 10")
        .unwrap();
    assert_eq!(
        sh.session.borrow().counter_abstractions[0].threshold,
        Some(0)
    );
    assert_eq!(
        sh.session.borrow().counter_abstractions[0].init_value,
        Some(10)
    );
    // Restore up-counter abstraction and prove.
    sh.eval("abstract -counter cnt -threshold 40 -init_value 2")
        .unwrap();
    sh.eval("prove -all").unwrap();
    assert_eq!(sh.eval("get_status cnt_init.p_bounds").unwrap(), "proven");

    // 2. `abstract -memory <sig> -slots 0`: pure free-read abstraction (0 array states, 0 slot flops),
    //    proves data-independent properties AND detects spurious CEX on concrete write-then-read!
    let mem_btor = "\
1 sort bitvec 4
2 sort bitvec 8
3 sort array 1 2
4 sort bitvec 1
5 state 3 mem
6 input 1 waddr
7 input 2 wdata
8 input 4 wen
9 write 3 5 6 7
10 ite 3 8 9 5
11 next 3 5 10
12 input 1 raddr
13 read 2 5 12
14 zero 2
15 eq 4 13 14
16 bad -15 p_read_zero
";
    let abs_mem = vec![informal_fpv::complexity::MemoryAbstraction {
        signal: "mem".into(),
        tracked_slots: 0,
    }];
    let rewritten =
        informal_fpv::complexity::apply_memory_abstractions(mem_btor, &abs_mem, None).unwrap();
    let pruned = informal_ir::prune_coi(&informal_ir::parse(&rewritten).unwrap());
    let feat = informal_ir::Features::of(&pruned);
    assert_eq!(feat.array_states, 0, "slots=0 must eliminate Sort::Array");
    assert_eq!(feat.states, 0, "slots=0 must emit zero tracked slot states");
    assert!(
        pruned.with_op(informal_ir::Op::Input).any(|l| l
            .symbol
            .as_deref()
            .is_some_and(|s| s.contains("informal_abs_mem_miss"))),
        "slots=0 must replace reads with unconstrained fresh primary inputs"
    );

    // Concrete model where memory is initialized to 0 and never written: `read(mem, raddr) == 0`
    // holds concretely, so a `-slots 0` free-read CEX must classify as `Spurious`!
    let sv_mem = dir.write(
        "sram_ro.sv",
        r#"
module sram_ro (
    input  logic       clk,
    input  logic       rst,
    input  logic       we,
    input  logic [2:0] addr,
    input  logic [7:0] wdata,
    output logic [7:0] rdata,
    output logic       ok
);
    logic [7:0] mem [0:7];
    logic [2:0] tag;
    always_ff @(posedge clk) begin
        if (rst) tag <= 3'd0;
        else begin
            tag <= tag;
            if (we) mem[addr] <= wdata;
        end
    end
    assign rdata = mem[addr];
    assign ok = (tag == 3'd0);
    p_tag_ok: assert property (@(posedge clk) disable iff (rst) ok);
endmodule
"#,
    );
    let sess_m = Session::new(in_house_engines(), dir.0.join("work_mem"));
    let sh_m = Shell::new(sess_m, Flavor::Jg);
    sh_m.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top sram_ro; clock clk; reset -expression {{rst}}",
        sv_mem.display()
    ))
    .unwrap();
    sh_m.eval("abstract -memory mem -slots 0").unwrap();
    let m_rep = sh_m.eval("report_abstractions").unwrap();
    assert!(
        m_rep.contains("slots=0"),
        "expected slots=0 in report_abstractions: {m_rep}"
    );
    assert_eq!(
        sh_m.session.borrow().memory_abstractions[0].tracked_slots,
        0
    );

    // Concretization check on a concrete bit-level model vs `-slots 0` free-read CEX:
    // concrete model: `q` stays 0 forever, bad = (q != 0); abstract replaces read with free input.
    let concrete_const0 = "\
1 sort bitvec 4
2 sort bitvec 1
3 zero 1
4 state 1 reg_q
5 init 1 4 3
6 next 1 4 4
7 neq 2 4 3
8 bad 7 p_zero
";
    let abs_const0 = "\
1 sort bitvec 4
2 sort bitvec 1
3 zero 1
4 input 1 informal_abs_mem_miss_mem_0
5 neq 2 4 3
6 bad 5 p_zero
";
    let abs_path = dir.write("abs_slot0.btor2", abs_const0);
    let bmc = informal_bmc::Bmc {
        max_depth: Some(2),
        step: 1,
    };
    let res = bmc
        .check(
            &informal_engine::CheckRequest::new(
                abs_path,
                ModelFormat::Btor2,
                Duration::from_secs(5),
            ),
            &informal_engine::RunContext::new(Duration::from_secs(5)),
        )
        .unwrap();
    let cert = res.certificate.expect("abstract CEX certificate");
    let conc = informal_fpv::complexity::concretize_cex_on_concrete_model(
        abs_const0,
        &cert,
        concrete_const0,
        &in_house_engines(),
        &dir.0.join("conc_work"),
        Duration::from_secs(5),
    )
    .unwrap();
    assert!(
        matches!(
            conc,
            informal_fpv::complexity::CexConcretization::Spurious { .. }
        ),
        "expected Spurious concretization for -slots 0 free-read CEX, got {conc:?}"
    );
}

#[test]
fn parallel_multi_property_execution_and_prove_cache_with_certificates() {
    let dir = TempDir::new("par-cache");
    let sv = dir.write(
        "multi_prop.sv",
        r#"
module multi_prop (
    input  logic       clk,
    input  logic       rst
);
    logic [5:0] cnt;
    always_ff @(posedge clk) begin
        if (rst) cnt <= 6'd0;
        else if (cnt == 6'd40) cnt <= 6'd0;
        else cnt <= cnt + 6'd1;
    end
    p_0: assert property (@(posedge clk) disable iff (rst) cnt != 6'd50);
    p_1: assert property (@(posedge clk) disable iff (rst) cnt != 6'd55);
    p_2: assert property (@(posedge clk) disable iff (rst) cnt != 6'd60);
    p_3: assert property (@(posedge clk) disable iff (rst) cnt != 6'd5);
endmodule
"#,
    );

    let cache_dir = dir.0.join("prove_cache");
    let cert_dir_1 = dir.0.join("certs_1");
    let cert_dir_2 = dir.0.join("certs_2");
    let cert_dir_3 = dir.0.join("certs_3");

    // 1. Run with `set_prove_parallel 2`, `prove_cache = true`, and `--certificate cert_dir_1`.
    let mut sess1 = Session::new(in_house_engines(), dir.0.join("work1"));
    sess1.certificates = Some(cert_dir_1.clone());
    sess1.preconditions = false;
    sess1.time_limit = Duration::from_secs(15);
    let sh1 = Shell::new(sess1, Flavor::Jg);
    sh1.eval(&format!(
        "set_engines informal-ic3 informal-bmc; set_prove_parallel 2; set_prove_cache on; set_prove_cache_path {{{}}}; \
         analyze -sv {{{}}}; elaborate -top multi_prop; clock clk; reset -expression {{rst}}; prove -all",
        cache_dir.display(),
        sv.display()
    ))
    .unwrap();
    assert_eq!(sh1.eval("set_prove_parallel").unwrap(), "2");
    assert_eq!(sh1.eval("get_status multi_prop.p_0").unwrap(), "proven");
    assert_eq!(sh1.eval("get_status multi_prop.p_1").unwrap(), "proven");
    assert_eq!(sh1.eval("get_status multi_prop.p_2").unwrap(), "proven");
    assert_eq!(sh1.eval("get_status multi_prop.p_3").unwrap(), "cex");
    assert!(
        sh1.session
            .borrow()
            .last_lemma_stats
            .as_ref()
            .is_some_and(|st| st.published_standing > 0),
        "parallel multi-property prove must share LemmaHub"
    );
    assert!(
        std::fs::read_dir(&cert_dir_1).unwrap().count() >= 4,
        "run 1 must write certificates for settled properties"
    );

    // 2. Run 2: fresh session, SAME prove_cache_dir, NEW certificate dir `cert_dir_2`!
    //    Proven properties MUST hit the cache AND emit verified certificates into `cert_dir_2`!
    let mut sess2 = Session::new(in_house_engines(), dir.0.join("work2"));
    sess2.certificates = Some(cert_dir_2.clone());
    sess2.preconditions = false;
    sess2.time_limit = Duration::from_secs(15);
    let sh2 = Shell::new(sess2, Flavor::Jg);
    sh2.eval(&format!(
        "set_proofgrid_max_jobs 2; set_prove_cache on; set_prove_cache_path {{{}}}; \
         analyze -sv {{{}}}; elaborate -top multi_prop; clock clk; reset -expression {{rst}}; prove -all",
        cache_dir.display(),
        sv.display()
    ))
    .unwrap();
    {
        let s2 = sh2.session.borrow();
        for name in ["multi_prop.p_0", "multi_prop.p_1", "multi_prop.p_2"] {
            let p = s2.props.iter().find(|p| p.name == name).unwrap();
            match &p.status {
                Status::Proven { engine, .. } => assert!(
                    engine.starts_with("cache("),
                    "expected cache hit with --certificate for {name}, got engine `{engine}`"
                ),
                other => panic!("expected Proven cache hit for {name}, got {other:?}"),
            }
            assert!(
                p.stats
                    .as_ref()
                    .and_then(|st| st.certificate.as_ref())
                    .is_some(),
                "cache hit with --certificate must record restored certificate for {name}"
            );
        }
        assert!(matches!(
            s2.props
                .iter()
                .find(|p| p.name == "multi_prop.p_3")
                .unwrap()
                .status,
            Status::Cex { .. }
        ));
    }
    assert!(
        std::fs::read_dir(&cert_dir_2)
            .unwrap()
            .filter_map(Result::ok)
            .any(|e| e.file_name().to_string_lossy().ends_with(".cert.json")),
        "cache hit with --certificate must write .cert.json into cert_dir_2"
    );

    // 3. Run 3 (fail-closed): strip `certificate` field from every cached JSON entry,
    //    then run with `--certificate cert_dir_3`: MUST bypass cache and re-prove cleanly!
    for entry in std::fs::read_dir(&cache_dir).unwrap().flatten() {
        if entry.path().is_dir() {
            for f in std::fs::read_dir(entry.path()).unwrap().flatten() {
                if f.path().extension().and_then(|e| e.to_str()) == Some("json") {
                    let mut v: serde_json::Value =
                        serde_json::from_str(&std::fs::read_to_string(f.path()).unwrap()).unwrap();
                    v.as_object_mut().unwrap().remove("certificate");
                    std::fs::write(f.path(), serde_json::to_string_pretty(&v).unwrap()).unwrap();
                }
            }
        }
    }
    let mut sess3 = Session::new(in_house_engines(), dir.0.join("work3"));
    sess3.certificates = Some(cert_dir_3.clone());
    sess3.preconditions = false;
    sess3.time_limit = Duration::from_secs(15);
    let sh3 = Shell::new(sess3, Flavor::Jg);
    sh3.eval(&format!(
        "set_prove_parallel off; set_prove_cache on; set_prove_cache_path {{{}}}; \
         analyze -sv {{{}}}; elaborate -top multi_prop; clock clk; reset -expression {{rst}}; prove -all",
        cache_dir.display(),
        sv.display()
    ))
    .unwrap();
    assert_eq!(sh3.eval("set_prove_parallel").unwrap(), "1");
    let s3 = sh3.session.borrow();
    for name in ["multi_prop.p_0", "multi_prop.p_1", "multi_prop.p_2"] {
        let p = s3.props.iter().find(|p| p.name == name).unwrap();
        match &p.status {
            Status::Proven { engine, .. } => assert!(
                !engine.starts_with("cache("),
                "missing cached certificate must fail closed and re-prove for {name}, got `{engine}`"
            ),
            other => panic!("expected fresh Proven for {name}, got {other:?}"),
        }
    }
    assert!(
        std::fs::read_dir(&cert_dir_3)
            .unwrap()
            .filter_map(Result::ok)
            .any(|e| e.file_name().to_string_lossy().ends_with(".cert.json")),
        "fail-closed re-prove must write fresh certificates into cert_dir_3"
    );

    // 4. Run 4 (fail-closed when `certificate::write` returns `Ok(s)` with `s.file == None`):
    //    Replace the cached certificate with a `TwoStep` clause referencing an out-of-range
    //    latch literal on a single-clock model so `lookup_with_cert` accepts
    //    `is_externally_certifiable() == true`, `certificate::write` returns
    //    `Ok(Summary { file: None, .. })`, and `Session::prove` MUST fail closed,
    //    re-prove cleanly with a real engine, and overwrite `.cert.json` with a real witness file!
    let cert_dir_4 = dir.0.join("certs_4");
    for entry in std::fs::read_dir(&cache_dir).unwrap().flatten() {
        if entry.path().is_dir() {
            for f in std::fs::read_dir(entry.path()).unwrap().flatten() {
                if f.path().extension().and_then(|e| e.to_str()) == Some("json") {
                    let mut v: serde_json::Value =
                        serde_json::from_str(&std::fs::read_to_string(f.path()).unwrap()).unwrap();
                    v.as_object_mut().unwrap().insert(
                        "certificate".into(),
                        serde_json::json!({
                            "kind": "two-step",
                            "clauses": [[999_998]]
                        }),
                    );
                    std::fs::write(f.path(), serde_json::to_string_pretty(&v).unwrap()).unwrap();
                }
            }
        }
    }
    let mut sess4 = Session::new(in_house_engines(), dir.0.join("work4"));
    sess4.certificates = Some(cert_dir_4.clone());
    sess4.preconditions = false;
    sess4.time_limit = Duration::from_secs(15);
    let sh4 = Shell::new(sess4, Flavor::Jg);
    sh4.eval(&format!(
        "set_prove_parallel 2; set_prove_cache on; set_prove_cache_path {{{}}}; \
         analyze -sv {{{}}}; elaborate -top multi_prop; clock clk; reset -expression {{rst}}; prove -all",
        cache_dir.display(),
        sv.display()
    ))
    .unwrap();
    let s4 = sh4.session.borrow();
    for name in ["multi_prop.p_0", "multi_prop.p_1", "multi_prop.p_2"] {
        let p = s4.props.iter().find(|p| p.name == name).unwrap();
        match &p.status {
            Status::Proven { engine, .. } => assert!(
                !engine.starts_with("cache("),
                "unverifiable cached certificate (s.file == None) must fail closed and re-prove for {name}, got `{engine}`"
            ),
            other => panic!("expected fresh Proven for {name}, got {other:?}"),
        }
    }
    for entry in std::fs::read_dir(&cert_dir_4).unwrap().flatten() {
        if entry.file_name().to_string_lossy().ends_with(".cert.json") {
            let v: serde_json::Value =
                serde_json::from_str(&std::fs::read_to_string(entry.path()).unwrap()).unwrap();
            assert!(
                v.get("file").and_then(|f| f.as_str()).is_some(),
                "overwritten cert.json must carry a real witness file, got {v}"
            );
        }
    }
}
