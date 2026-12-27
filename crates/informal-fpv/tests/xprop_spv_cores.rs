//! End-to-end integration tests for X-propagation, security path verification,
//! bounded proofs, dead-end assumption checks, and proof cores:
//! 1. `check_xprop` (exact 2-copy self-composition X-propagation, reconvergence precision, waivers)
//! 2. `check_spv` (2-safety non-interference, conditional isolation, multi-cycle covert channels)
//! 3. `assert -bound K` / `prove -bound K` (`bounded_proven` vs `cex`) & `check_assumptions -dead_end` (2QBF trap-state detection)
//! 4. `prove -with_proof_core` / `get_property_info -proof_core` (minimal needed vs redundant assumptions) + `informal-ic3-mt` (EXCTG/DynAMic/BVE)

use informal_fpv::spv::SpvStatus;
use informal_fpv::xprop::XpropStatus;
use informal_fpv::{Flavor, Session, Shell};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("informal-t35-{tag}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn engines() -> Option<Vec<std::sync::Arc<dyn informal_engine::Engine>>> {
    let e = informal_bmc::engines();
    if e.is_empty() {
        informal_engine::tool_missing("needs the in-house engines (CaDiCaL)");
        return None;
    }
    Some(e)
}

#[test]
fn check_xprop_catches_resetless_x_leak_avoids_mux_x_pessimism_and_honours_waivers() {
    let Some(eng) = engines() else { return };
    let dir = temp_dir("xprop");
    let sv = dir.join("xprop_dut.sv");
    std::fs::write(
        &sv,
        "\
module xprop_dut(
    input logic clk,
    input logic rst_n,
    input logic load_en,
    input logic [7:0] din,
    output logic [7:0] clean_out,
    output logic [7:0] reconv_out,
    output logic [7:0] leaky_out
);
    logic [7:0] uninit_pipe_q;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            clean_out <= 8'd0;
        else
            clean_out <= din;
    end
    // Reset-less register: holds power-on X until `load_en` fires!
    always_ff @(posedge clk) begin
        if (load_en)
            uninit_pipe_q <= din;
    end
    // Reconvergent mux where both arms equal 8'hA5: ternary X-sim says 8'hxx,
    // whereas exact 2-copy self-composition proves it is 100% X-clean!
    assign reconv_out = uninit_pipe_q[0] ? 8'hA5 : 8'hA5;
    assign leaky_out = uninit_pipe_q;
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng, dir.join("work")), Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top xprop_dut; clock clk; reset {{!rst_n}}; set_prove_time_limit 20s",
        sv.display()
    ))
    .unwrap();
    sh.eval("check_xprop -init -targets {outputs} -prove")
        .unwrap();
    let rep = sh.eval("check_xprop -report").unwrap();
    assert!(rep.contains("xprop_dut.leaky_out"));
    {
        let s = sh.session.borrow();
        let item = |n: &str| s.xprop.items.iter().find(|i| i.name == n).unwrap();
        assert_eq!(item("xprop_dut.clean_out").status, XpropStatus::Proven);
        assert!(item("xprop_dut.clean_out").trace.is_none());
        assert!(informal_fpv::why_cex::slice_property_cex(&s, "xprop_dut.clean_out", 64).is_err());
        assert_eq!(
            item("xprop_dut.reconv_out").status,
            XpropStatus::Proven,
            "2-copy miter must not suffer ternary mux X-pessimism"
        );
        assert!(item("xprop_dut.reconv_out").trace.is_none());
        let leaky = item("xprop_dut.leaky_out");
        assert!(matches!(leaky.status, XpropStatus::Cex { .. }));
        let tp = leaky
            .trace
            .as_deref()
            .expect("leaky_out CEX must emit VCD trace");
        assert!(std::path::Path::new(tp).is_file());
        assert!(std::path::Path::new(tp)
            .with_extension("trace.btor2")
            .is_file());
        let vcd_text = std::fs::read_to_string(tp).unwrap();
        assert!(vcd_text.contains("$enddefinitions $end"));
        assert!(vcd_text.contains("$scope module m0 $end"));
        assert!(vcd_text.contains("$scope module m1 $end"));
        assert!(vcd_text.contains("leaky_out"));
        assert!(vcd_text.contains("uninit_pipe_q__m0"));
        assert!(vcd_text.contains("uninit_pipe_q__m1"));
        let slice = informal_fpv::why_cex::slice_property_cex(&s, "xprop_dut.leaky_out", 64)
            .expect("why_cex must slice xprop CEX");
        assert_eq!(slice.status, "cex");
        assert!(!slice.events.is_empty());
        assert!(slice
            .active_signals
            .iter()
            .any(|sig| sig.contains("uninit_pipe_q")));
    }

    let why_json = sh.eval("why_cex -json xprop_dut.leaky_out").unwrap();
    let why_v: serde_json::Value = serde_json::from_str(&why_json).unwrap();
    assert_eq!(why_v["status"], "cex");
    assert!(!why_v["events"].as_array().unwrap().is_empty());

    sh.eval("check_xprop -waiver -add -instance leaky_out -comment {datapath qualified by valid}")
        .unwrap();
    {
        let s = sh.session.borrow();
        let leaky = s
            .xprop
            .items
            .iter()
            .find(|i| i.name == "xprop_dut.leaky_out")
            .unwrap();
        assert_eq!(leaky.status, XpropStatus::Waived);
    }
}

#[test]
fn check_spv_proves_key_isolation_and_catches_multi_cycle_covert_channel() {
    let Some(eng) = engines() else { return };
    let dir = temp_dir("spv");
    let sv = dir.join("crypto_wrap.sv");
    std::fs::write(
        &sv,
        "\
module crypto_wrap(
    input logic clk,
    input logic rst_n,
    input logic [7:0] secret_key,
    input logic [7:0] pub_data,
    input logic debug_unlock,
    output logic [7:0] pub_status_o,
    output logic [7:0] debug_port_o,
    output logic [7:0] covert_port_o
);
    logic s1, s2;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            pub_status_o <= 8'd0;
            s1 <= 1'b0;
            s2 <= 1'b0;
        end else begin
            pub_status_o <= pub_data + 8'd1;
            s1 <= secret_key[0];
            s2 <= s1;
        end
    end
    assign debug_port_o = debug_unlock ? secret_key : pub_data;
    assign covert_port_o = pub_data ^ {7'd0, s2};
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng, dir.join("work")), Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top crypto_wrap; clock clk; reset {{!rst_n}}; set_prove_time_limit 20s",
        sv.display()
    ))
    .unwrap();
    sh.eval("check_spv -create -name iso_pub -from secret_key -to pub_status_o")
        .unwrap();
    sh.eval("check_spv -create -name iso_dbg_locked -from secret_key -to debug_port_o -cond {!debug_unlock}")
        .unwrap();
    sh.eval("check_spv -create -name leak_dbg_open -from secret_key -to debug_port_o")
        .unwrap();
    sh.eval("check_spv -create -name leak_covert_2cyc -from secret_key -to covert_port_o")
        .unwrap();
    sh.eval("check_spv -prove").unwrap();
    let rep = sh.eval("check_spv -report").unwrap();
    assert!(rep.contains("iso_pub"));
    {
        let s = sh.session.borrow();
        let rule_of = |n: &str| s.spv.iter().find(|r| r.name == n).unwrap();
        assert_eq!(rule_of("iso_pub").status, SpvStatus::Proven);
        assert!(rule_of("iso_pub").trace.is_none());
        assert!(informal_fpv::why_cex::slice_property_cex(&s, "iso_pub", 64).is_err());
        assert_eq!(rule_of("iso_dbg_locked").status, SpvStatus::Proven);
        assert!(rule_of("iso_dbg_locked").trace.is_none());
        assert!(matches!(
            rule_of("leak_dbg_open").status,
            SpvStatus::Cex { .. }
        ));
        assert!(
            matches!(rule_of("leak_covert_2cyc").status, SpvStatus::Cex { depth: Some(d) } if d >= 2),
            "expected multi-cycle covert storage channel leak, got {:?}",
            rule_of("leak_covert_2cyc").status
        );

        for name in ["leak_dbg_open", "leak_covert_2cyc"] {
            let r = rule_of(name);
            let tp = r
                .trace
                .as_deref()
                .unwrap_or_else(|| panic!("{name} must emit VCD trace"));
            assert!(std::path::Path::new(tp).is_file());
            assert!(std::path::Path::new(tp)
                .with_extension("trace.btor2")
                .is_file());
            let vcd_text = std::fs::read_to_string(tp).unwrap();
            assert!(vcd_text.contains("$enddefinitions $end"));
            assert!(vcd_text.contains("$scope module m0 $end"));
            assert!(vcd_text.contains("$scope module m1 $end"));
            assert!(vcd_text.contains("secret_key__m0"));
            assert!(vcd_text.contains("secret_key__m1"));

            let slice = informal_fpv::why_cex::slice_property_cex(&s, name, 64)
                .unwrap_or_else(|e| panic!("why_cex failed for {name}: {e}"));
            assert_eq!(slice.status, "cex");
            assert!(!slice.events.is_empty());
            assert!(slice
                .active_signals
                .iter()
                .any(|sig| sig.contains("secret_key")));
        }
    }

    for name in ["leak_dbg_open", "leak_covert_2cyc"] {
        let why_json = sh.eval(&format!("why_cex -json {name}")).unwrap();
        let why_v: serde_json::Value = serde_json::from_str(&why_json).unwrap();
        assert_eq!(why_v["status"], "cex");
        assert!(!why_v["events"].as_array().unwrap().is_empty());
    }
}

#[test]
fn bounded_proofs_and_2qbf_dead_end_environment_detection() {
    let Some(eng) = engines() else { return };
    let dir = temp_dir("bound_deadend");
    let sv = dir.join("proto.sv");
    std::fs::write(
        &sv,
        "\
module proto(
    input logic clk,
    input logic rst_n,
    input logic req,
    input logic ack,
    output logic [3:0] cnt,
    output logic busy
);
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            cnt <= 4'd0;
            busy <= 1'b0;
        end else begin
            cnt <= cnt + 4'd1;
            if (req)
                busy <= 1'b1;
        end
    end
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng, dir.join("work")), Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top proto; clock clk; reset {{!rst_n}}; set_prove_time_limit 20s",
        sv.display()
    ))
    .unwrap();

    // 1. Bounded assertions: `cnt != 4'd8` holds up to bound 5 (`bounded_proven`), fails within bound 12 (`cex`).
    sh.eval("assert -name a_short -bound 5 {cnt != 4'd8}")
        .unwrap();
    sh.eval("assert -name a_long -bound 12 {cnt != 4'd8}")
        .unwrap();
    sh.eval("prove -all").unwrap();
    assert_eq!(sh.eval("get_status a_short").unwrap(), "bounded_proven");
    assert_eq!(sh.eval("get_status a_long").unwrap(), "cex");

    // 2. Dead-end environment detection:
    // While `req == 0`, `busy` stays `0`, so a 6-step trace EXISTS (`check_assumptions -depth 6` == 6).
    // Yet if `req == 1`, `busy` becomes `1`, where `!(busy && ack)` and `!(busy && !ack)` trap ALL next inputs!
    sh.eval("assume -name m_no_ack_when_busy {!(busy && ack)}")
        .unwrap();
    sh.eval("assume -name m_must_ack_when_busy {!(busy && !ack)}")
        .unwrap();
    assert_eq!(sh.eval("check_assumptions -depth 6").unwrap(), "6");
    let de = sh.eval("check_assumptions -dead_end -depth 6").unwrap();
    assert!(
        de.starts_with("dead_end at step "),
        "expected 2QBF dead-end trap state when req=1 sets busy=1, got `{de}`"
    );
}

#[test]
fn proof_core_identifies_needed_vs_redundant_assumptions_and_ic3_mt_converges() {
    let Some(eng) = engines() else { return };
    let dir = temp_dir("pcore");
    let sv = dir.join("acc.sv");
    std::fs::write(
        &sv,
        "\
module acc(
    input logic clk,
    input logic rst_n,
    input logic [3:0] step_i,
    input logic bystander_i,
    output logic [3:0] q,
    output logic [3:0] mirror_q
);
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            q <= 4'd0;
            mirror_q <= 4'd0;
        end else if (q < 4'd10) begin
            q <= q + step_i;
            mirror_q <= mirror_q + step_i;
        end
    end
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(eng, dir.join("work")), Flavor::Jg);
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top acc; clock clk; reset {{!rst_n}}; set_prove_time_limit 20s",
        sv.display()
    ))
    .unwrap();
    sh.eval("assume -name m_needed {step_i <= 4'd1}").unwrap();
    sh.eval("assume -name m_redundant_in_cone {step_i <= 4'd3}")
        .unwrap();
    sh.eval("assume -name m_disjoint {bystander_i == 1'b0}")
        .unwrap();
    sh.eval("assert -name a_bound {q <= 4'd10}").unwrap();
    sh.eval("assert -name a_eq {q == mirror_q}").unwrap();

    sh.eval("informal::set_engines informal-ic3-mt").unwrap();
    sh.eval("prove -all -with_proof_core").unwrap();
    assert_eq!(sh.eval("get_status a_bound").unwrap(), "proven");
    assert_eq!(sh.eval("get_status a_eq").unwrap(), "proven");

    let json_text = sh
        .eval("get_property_info a_bound -proof_core -json")
        .unwrap();
    let v: serde_json::Value = serde_json::from_str(&json_text).unwrap();
    let pc = &v["proof_core"];
    let needed: Vec<&str> = pc["needed_assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_str().unwrap())
        .collect();
    let unused: Vec<&str> = pc["unused_assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_str().unwrap())
        .collect();
    assert_eq!(needed, ["m_needed"]);
    assert!(unused.contains(&"m_redundant_in_cone"));
    assert!(unused.contains(&"m_disjoint"));
}

#[test]
fn check_xprop_valid_qualified_cond_catches_x_valid_and_caps_time_limit() {
    let Some(eng) = engines() else { return };
    let dir = temp_dir("xprop_cond");

    // 1. Cleanly reset `rd_vld` gating an unreset payload flop `rd_data`.
    let clean_vld_sv = dir.join("clean_vld_pipe.sv");
    std::fs::write(
        &clean_vld_sv,
        "\
module clean_vld_pipe(
    input logic clk,
    input logic rst_n,
    input logic rd_en,
    input logic [7:0] din,
    output logic rd_vld,
    output logic [7:0] rd_data
);
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            rd_vld <= 1'b0;
        else
            rd_vld <= rd_en;
    end
    always_ff @(posedge clk) begin
        if (rd_en)
            rd_data <= din;
    end
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(
        Session::new(eng.clone(), dir.join("work_clean")),
        Flavor::Jg,
    );
    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top clean_vld_pipe; clock clk; reset {{!rst_n}}; set_prove_time_limit 20s",
        clean_vld_sv.display()
    ))
    .unwrap();

    // Unconditional check finds benign idle X on `rd_data` before first `rd_en`.
    sh.eval("check_xprop -init -to rd_data -prove").unwrap();
    {
        let s = sh.session.borrow();
        let it = s
            .xprop
            .items
            .iter()
            .find(|i| i.name == "clean_vld_pipe.rd_data")
            .unwrap();
        assert!(
            matches!(it.status, XpropStatus::Cex { .. }),
            "unconditional check_xprop -to rd_data must find idle X CEX, got {:?}",
            it.status
        );
    }

    // Valid-qualified check proves `rd_data` is X-clean whenever `rd_vld` is asserted.
    sh.eval("check_xprop -init -to rd_data -cond rd_vld -prove")
        .unwrap();
    {
        let s = sh.session.borrow();
        let it = s
            .xprop
            .items
            .iter()
            .find(|i| i.name == "clean_vld_pipe.rd_data")
            .unwrap();
        assert_eq!(
            it.status,
            XpropStatus::Proven,
            "valid-qualified check_xprop -to rd_data -cond rd_vld must prove"
        );
        assert!(
            !s.props.iter().any(|p| p.name.contains("__xprop_cond_")),
            "temporary -cond helper covers must be cleaned up"
        );
    }

    // Per-target `-to <sig> -cond <expr>` overrides global `-cond`, even if user already has `__xprop_cond_0`.
    sh.eval("cover -name __xprop_cond_0 {rd_vld}").unwrap();
    sh.eval("check_xprop -init -cond {1'b1}").unwrap();
    sh.eval("check_xprop -to rd_data -cond rd_vld").unwrap();
    sh.eval("check_xprop -prove -time_limit 15s").unwrap();
    {
        let s = sh.session.borrow();
        let it = s
            .xprop
            .items
            .iter()
            .find(|i| i.name == "clean_vld_pipe.rd_data")
            .unwrap();
        assert_eq!(it.status, XpropStatus::Proven);
        assert!(
            s.props.iter().any(|p| p.name == "__xprop_cond_0"),
            "user property __xprop_cond_0 must remain intact"
        );
        assert!(
            !s.props.iter().any(|p| p.name == "__xprop_cond_1"),
            "temporary collision-avoiding cover must be cleaned up"
        );
    }

    // Invalid `-cond` expression must return an error AND leave no temporary props behind.
    assert!(sh
        .eval("check_xprop -init -to rd_data -cond no_such_signal -prove")
        .is_err());
    {
        let s = sh.session.borrow();
        let remaining: Vec<&str> = s
            .props
            .iter()
            .filter(|p| p.name.contains("__xprop_cond_"))
            .map(|p| p.name.as_str())
            .collect();
        assert_eq!(
            remaining,
            vec!["__xprop_cond_0"],
            "only the user's own __xprop_cond_0 should remain after error cleanup"
        );
    }

    // 2. Unreset / X-corrupted `rd_vld` with cleanly reset `rd_data`:
    //    Default `CleanAndValid` MUST catch X on `rd_vld`; `-cond_known_only` waives it.
    let bad_vld_sv = dir.join("unreset_vld_pipe.sv");
    std::fs::write(
        &bad_vld_sv,
        "\
module unreset_vld_pipe(
    input logic clk,
    input logic rst_n,
    input logic set_vld,
    input logic [7:0] din,
    output logic rd_vld,
    output logic [7:0] rd_data
);
    // Bug: rd_vld is NOT reset!
    always_ff @(posedge clk) begin
        if (set_vld)
            rd_vld <= 1'b1;
    end
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            rd_data <= 8'd0;
        else
            rd_data <= din;
    end
endmodule
",
    )
    .unwrap();

    let sh_bad = Shell::new(Session::new(eng.clone(), dir.join("work_bad")), Flavor::Jg);
    sh_bad
        .eval(&format!(
            "analyze -sv {{{}}}; elaborate -top unreset_vld_pipe; clock clk; reset {{!rst_n}}; set_prove_time_limit 20s",
            bad_vld_sv.display()
        ))
        .unwrap();
    sh_bad
        .eval("check_xprop -init -to rd_data -cond rd_vld -prove")
        .unwrap();
    {
        let s = sh_bad.session.borrow();
        let it = s
            .xprop
            .items
            .iter()
            .find(|i| i.name == "unreset_vld_pipe.rd_data")
            .unwrap();
        assert!(
            matches!(it.status, XpropStatus::Cex { .. }),
            "CleanAndValid must catch X on rd_vld itself, got {:?}",
            it.status
        );
    }

    sh_bad
        .eval("check_xprop -init -to rd_data -cond rd_vld -cond_known_only -prove")
        .unwrap();
    {
        let s = sh_bad.session.borrow();
        let it = s
            .xprop
            .items
            .iter()
            .find(|i| i.name == "unreset_vld_pipe.rd_data")
            .unwrap();
        assert_eq!(
            it.status,
            XpropStatus::Proven,
            "-cond_known_only should waive X on rd_vld when rd_data is clean"
        );
    }

    // 3. `-time_limit` caps runtime cleanly on a hard deep-trigger X-leak target.
    let hard_sv = dir.join("deep_xprop.sv");
    std::fs::write(
        &hard_sv,
        "\
module deep_xprop(
    input logic clk,
    input logic rst_n,
    input logic [7:0] din,
    output logic [7:0] dout
);
    logic [27:0] cnt;
    logic [7:0] uninit_q;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            cnt <= 28'd0;
        else
            cnt <= cnt + 28'd1;
    end
    always_ff @(posedge clk) begin
        if (cnt == 28'h000_0001)
            uninit_q <= din;
    end
    assign dout = (cnt == 28'hFFF_FFFF) ? uninit_q : 8'd0;
endmodule
",
    )
    .unwrap();
    let sh_tl = Shell::new(Session::new(eng, dir.join("work_tl")), Flavor::Jg);
    sh_tl
        .eval(&format!(
            "analyze -sv {{{}}}; elaborate -top deep_xprop; clock clk; reset {{!rst_n}}; set_prove_time_limit 60s",
            hard_sv.display()
        ))
        .unwrap();
    let t0 = std::time::Instant::now();
    sh_tl
        .eval("check_xprop -init -to dout -prove -time_limit 200ms")
        .unwrap();
    let elapsed = t0.elapsed();
    assert!(
        elapsed < std::time::Duration::from_secs(5),
        "check_xprop -time_limit 200ms took too long: {elapsed:?}"
    );
}
