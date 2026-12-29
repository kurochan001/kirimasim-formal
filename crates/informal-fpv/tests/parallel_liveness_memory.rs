//! End-to-end integration test for memory-capped parallel liveness proving
//! (`set_prove_max_memory`, liveness-aware worker throttling, RSS backpressure,
//! and staged Wave-0/Wave-1/Wave-2 liveness portfolio scheduling).

mod common;

use common::core_engines;
use informal_fpv::{Flavor, Session, Shell};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "informal-live-mem-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn parallel_multi_channel_liveness_proves_under_memory_budget() {
    let Some(engines) = core_engines() else {
        return;
    };

    let dir = temp_dir("multi_ch");
    let sv = dir.join("multi_ch_arb.sv");
    std::fs::write(
        &sv,
        "\
module multi_ch_arb #(
    parameter int CH = 8
)(
    input  logic          clk,
    input  logic          rst_n,
    input  logic [CH-1:0] req,
    output logic [CH-1:0] gnt
);
    logic [CH-1:0] pending;
    logic [1:0]    timer [CH];

    genvar i;
    generate
        for (i = 0; i < CH; i++) begin : g_ch
            always_ff @(posedge clk or negedge rst_n) begin
                if (!rst_n) begin
                    pending[i] <= 1'b0;
                    timer[i]   <= 2'd0;
                    gnt[i]     <= 1'b0;
                end else begin
                    gnt[i] <= 1'b0;
                    if (!pending[i]) begin
                        if (req[i]) begin
                            pending[i] <= 1'b1;
                            timer[i]   <= 2'd2;
                        end
                    end else if (timer[i] == 2'd0) begin
                        pending[i] <= 1'b0;
                        gnt[i]     <= 1'b1;
                    end else begin
                        timer[i] <= timer[i] - 2'd1;
                    end
                end
            end
        end
    endgenerate
endmodule
",
    )
    .unwrap();

    let sh = Shell::new(Session::new(engines, dir.join("work")), Flavor::Jg);

    // Verify `set_prove_max_memory` parsing, query formatting, and error handling.
    assert_eq!(sh.eval("set_prove_max_memory").unwrap(), "off");
    sh.eval("set_prove_max_memory 512MB").unwrap();
    assert_eq!(sh.eval("set_prove_max_memory").unwrap(), "512M");
    assert_eq!(sh.session.borrow().max_memory_bytes, 512 << 20);
    sh.eval("set_prove_max_memory 4096M").unwrap();
    assert_eq!(sh.eval("set_prove_max_memory").unwrap(), "4G");
    assert_eq!(sh.session.borrow().max_memory_bytes, 4 << 30);
    assert!(sh.eval("set_prove_max_memory 4Z").is_err());
    assert!(sh.eval("set_prove_max_memory 0.1B").is_err());
    assert!(sh
        .eval("set_prove_max_memory 18446744073709551616.0B")
        .is_err());

    sh.eval(&format!(
        "analyze -sv {{{}}}; elaborate -top multi_ch_arb; clock clk; reset {{!rst_n}}; \
         set_prove_time_limit 20s; set_prove_parallel auto; set_prove_max_memory 4G",
        sv.display()
    ))
    .unwrap();

    for ch in 0..8 {
        sh.eval(&format!(
            "assert -name live_ch{ch} {{(req[{ch}] && !pending[{ch}]) |-> s_eventually gnt[{ch}]}}"
        ))
        .unwrap();
    }

    sh.eval("prove -all").unwrap();

    for ch in 0..8 {
        let name = format!("live_ch{ch}");
        let status = sh.eval(&format!("get_status {name}")).unwrap();
        assert_eq!(
            status, "proven",
            "channel {ch} liveness must prove cleanly under memory cap"
        );
    }

    // Verify native Wave-0 liveness engines solved without launching every heavy l2s fallback.
    {
        let s = sh.session.borrow();
        assert!(
            s.props.iter().any(|p| p
                .engines
                .iter()
                .any(|r| r.engine == "informal-klive" || r.engine == "informal-rlive")),
            "expected native liveness provers in Wave 0"
        );
    }

    // Reset process-wide memory budget cleanly at end of test.
    sh.eval("set_prove_max_memory off").unwrap();
    assert_eq!(sh.session.borrow().max_memory_bytes, 0);
    assert_eq!(informal_engine::memory::budget(), 0);

    let _ = std::fs::remove_dir_all(&dir);
}
