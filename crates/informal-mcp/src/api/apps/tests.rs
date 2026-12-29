use super::*;
use crate::api::Options;
use crate::server::Server;
use std::sync::{mpsc, Arc};
use std::time::Duration;

fn make_api(mode: Mode, root: &Path) -> Arc<Api> {
    Arc::new(Api::spawn(
        Vec::new(),
        root.join("work"),
        Options {
            mode,
            root: root.to_path_buf(),
            workdir: root.join("work"),
            max_time: Duration::from_secs(10),
        },
    ))
}

#[test]
fn all_seven_apps_allow_list_in_read_only_and_reject_mutations() {
    let dir = std::env::temp_dir().join(format!("informal-mcp-apps-ro-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let api = make_api(Mode::ReadOnly, &dir);

    let apps = [
        ("check_cov", "informal.cov/1", json!({"action": "init"})),
        ("check_conn", "informal.conn/1", json!({"action": "clear"})),
        ("check_xprop", "informal.xprop/1", json!({"action": "init"})),
        ("check_spv", "informal.spv/1", json!({"action": "clear"})),
        ("check_sec", "informal.sec/1", json!({"action": "clear"})),
        ("check_csr", "informal.csr/1", json!({"action": "clear"})),
        (
            "check_protocol",
            "informal.protocol/1",
            json!({"action": "clear"}),
        ),
    ];

    let (tx, rx) = mpsc::channel::<Value>();
    let server = Server::new(api.clone(), move |msg| {
        let _ = tx.send(msg.clone());
    });

    for (idx, (tool, schema, mutate_args)) in apps.iter().enumerate() {
        // Direct Api::call allows `action: "list"`.
        let listed = api
            .call(tool, &json!({"action": "list"}))
            .unwrap_or_else(|e| panic!("{tool} list in ReadOnly failed: {e:?}"));
        assert_eq!(listed["schema"], *schema);

        // JSON-RPC Server::handle also allows `action: "list"` in ReadOnly.
        server.handle(
            &json!({
                "jsonrpc": "2.0",
                "id": idx + 1,
                "method": "tools/call",
                "params": {"name": tool, "arguments": {"action": "list"}}
            })
            .to_string(),
        );
        let reply = rx.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(reply.get("error").is_none(), "{tool}: {reply}");
        assert_eq!(reply["result"]["isError"], false, "{tool}: {reply}");
        assert_eq!(reply["result"]["structuredContent"]["schema"], *schema);

        // Mutating actions are rejected with `mode` error.
        let err = api
            .call(tool, mutate_args)
            .expect_err(&format!("{tool} mutation must fail in ReadOnly"));
        assert_eq!(err.code, "mode", "{tool}: {err:?}");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn prove_cache_blocks_symlink_root_escape_and_allows_in_root_new_dir() {
    let base = std::env::temp_dir().join(format!("informal-mcp-cache-sym-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let root = base.join("workspace");
    let outside = base.join("outside");
    std::fs::create_dir_all(&root).unwrap();
    std::fs::create_dir_all(&outside).unwrap();

    std::os::unix::fs::symlink(&outside, root.join("escape_link")).unwrap();
    std::os::unix::fs::symlink(outside.join("dangling_target"), root.join("dangling_link"))
        .unwrap();

    let api = make_api(Mode::Auto, &root);

    for bad in [
        "escape_link",
        "escape_link/nested_cache",
        "dangling_link",
        "dangling_link/sub",
        "../outside",
    ] {
        let e = api
            .call("prove_cache", &json!({"enabled": true, "path": bad}))
            .expect_err(&format!("prove_cache must reject `{bad}`"));
        assert_eq!(e.code, "path", "unexpected error for `{bad}`: {e:?}");
    }

    let ok = api
        .call(
            "prove_cache",
            &json!({"enabled": true, "path": "sub/new_cache", "mode": "rw"}),
        )
        .expect("in-root creatable cache dir should succeed");
    assert_eq!(ok["enabled"], true);
    let canon_root = root.canonicalize().unwrap();
    assert!(ok["path"]
        .as_str()
        .unwrap()
        .starts_with(&canon_root.display().to_string()));

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn check_sec_rejects_u32_overflow_latency_and_auto_mode_injection() {
    let dir = std::env::temp_dir().join(format!("informal-mcp-sec-checks-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let sv = dir.join("m.sv");
    std::fs::write(
        &sv,
        "module m(input logic a, output logic y); assign y = a; endmodule\n",
    )
    .unwrap();

    let api = make_api(Mode::Auto, &dir);

    // Out-of-range latency (> u32::MAX) must error instead of truncating.
    let lat_err = api
        .call(
            "check_sec",
            &json!({
                "action": "setup",
                "spec_files": ["m.sv"],
                "imp_files": ["m.sv"],
                "latency": u64::from(u32::MAX) + 1
            }),
        )
        .unwrap_err();
    assert_eq!(lat_err.code, "arguments");

    // In Mode::Auto, validate_* checks must reject Tcl injection payloads.
    let payload = "}; assume -name pwn {1'b0}; #";
    for bad_args in [
        json!({"action": "setup", "spec_files": ["m.sv"], "imp_files": ["m.sv"], "spec_top": format!("m{payload}")}),
        json!({"action": "setup", "spec_files": ["m.sv"], "imp_files": ["m.sv"], "imp_top": format!("m{payload}")}),
        json!({"action": "setup", "spec_files": ["m.sv"], "imp_files": ["m.sv"], "clock": format!("clk{payload}")}),
        json!({"action": "setup", "spec_files": ["m.sv"], "imp_files": ["m.sv"], "reset": format!("!rst{payload}")}),
        json!({"action": "setup", "spec_files": ["m.sv"], "imp_files": ["m.sv"], "assumptions": [format!("a{payload}")]}),
    ] {
        let e = api
            .call("check_sec", &bad_args)
            .expect_err(&format!("check_sec in Auto must reject {bad_args}"));
        assert_eq!(e.code, "arguments", "{e:?}");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn check_xprop_mcp_supports_cond_known_only_and_time_limit() {
    let dir = std::env::temp_dir().join(format!("informal-mcp-xprop-cond-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // Propose mode formats -cond, -cond_known_only, and clamped -time_limit cleanly.
    let api_prop = make_api(Mode::Propose, &dir);
    let p_init = api_prop
        .call(
            "check_xprop",
            &json!({
                "action": "init",
                "to": ["rd_data"],
                "cond": "rd_vld",
                "cond_known_only": true
            }),
        )
        .unwrap();
    let init_cmd = p_init["proposal"]["text"].as_str().unwrap();
    assert!(init_cmd.contains("-to \"rd_data\""), "{init_cmd}");
    assert!(init_cmd.contains("-cond \"rd_vld\""), "{init_cmd}");
    assert!(init_cmd.contains("-cond_known_only"), "{init_cmd}");

    let p_prove = api_prop
        .call(
            "check_xprop",
            &json!({
                "action": "prove",
                "to": ["rd_data"],
                "cond": "rd_vld",
                "time_limit": "60s",
                "cond_known_only": true
            }),
        )
        .unwrap();
    let prove_cmd = p_prove["proposal"]["text"].as_str().unwrap();
    assert!(prove_cmd.contains("-to \"rd_data\""), "{prove_cmd}");
    assert!(prove_cmd.contains("-cond \"rd_vld\""), "{prove_cmd}");
    assert!(prove_cmd.contains("-time_limit \"10s\""), "{prove_cmd}");
    assert!(prove_cmd.contains("-cond_known_only"), "{prove_cmd}");

    // Reject invalid cond / time_limit payloads.
    let api_auto = make_api(Mode::Auto, &dir);
    let bad_cond = api_auto
        .call("check_xprop", &json!({"action": "init", "cond": "a; pwn"}))
        .unwrap_err();
    assert_eq!(bad_cond.code, "arguments");
    let bad_tl = api_auto
        .call(
            "check_xprop",
            &json!({"action": "prove", "time_limit": "0s"}),
        )
        .unwrap_err();
    assert_eq!(bad_tl.code, "arguments");

    // Auto mode clamps omitted `time_limit` to `self.opts.max_time` even if session time_limit is huge.
    let sv = dir.join("deep.sv");
    std::fs::write(
        &sv,
        "module deep(input logic clk, input logic rst_n, input logic [7:0] d, output logic [7:0] q);\n\
         logic [27:0] c; logic [7:0] u;\n\
         always_ff @(posedge clk or negedge rst_n) if (!rst_n) c <= 0; else c <= c + 1;\n\
         always_ff @(posedge clk) if (c == 1) u <= d;\n\
         assign q = (c == 28'hFFF_FFFF) ? u : 8'd0;\nendmodule\n",
    )
    .unwrap();
    let api_cap = Arc::new(Api::spawn(
        informal_bmc::engines(),
        dir.join("work_cap"),
        Options {
            mode: Mode::Auto,
            root: dir.clone(),
            workdir: dir.join("work_cap"),
            max_time: Duration::from_millis(200),
        },
    ));
    api_cap
        .call(
            "tcl_eval",
            &json!({"command": format!("analyze -sv {{{}}}; elaborate -top deep; clock clk; reset {{!rst_n}}; set_prove_time_limit 60s", sv.display())}),
        )
        .unwrap();
    api_cap
        .call("check_xprop", &json!({"action": "init", "to": ["q"]}))
        .unwrap();
    let t0 = std::time::Instant::now();
    api_cap
        .call("check_xprop", &json!({"action": "prove"}))
        .unwrap();
    assert!(
        t0.elapsed() < Duration::from_secs(5),
        "omitted time_limit must clamp to opts.max_time (200ms), took {:?}",
        t0.elapsed()
    );

    let _ = std::fs::remove_dir_all(&dir);
}
