use super::{
    err, opt_bool, opt_str, opt_u64, prop_view, req_str, strings, wrong, Api, ApiError, Mode,
    Proposal, Reply,
};
use serde_json::{json, Value};
use std::collections::HashMap;
use std::path::Path;

/// Quote a string as a single inert Tcl word so it can never break out into
/// another command, variable substitution, or command substitution.
fn tcl_quote(s: &str) -> Result<String, ApiError> {
    if s.contains('\0') {
        return Err(err("arguments", "argument must not contain NUL bytes"));
    }
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '$' => out.push_str("\\$"),
            '[' => out.push_str("\\["),
            ']' => out.push_str("\\]"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(ch),
        }
    }
    out.push('"');
    Ok(out)
}

fn validate_ident_arg(what: &str, s: &str) -> Result<(), ApiError> {
    if s.trim().is_empty()
        || s.contains(['{', '}', '\\', '[', ']', '$', ';', '\n', '\r', '\0'])
    {
        return Err(err("arguments", format!("{what} `{s}` cannot be used")));
    }
    Ok(())
}

fn validate_signal_arg(what: &str, s: &str) -> Result<(), ApiError> {
    if s.trim().is_empty() || s.contains(['{', '}', '\\', '$', ';', '\n', '\r', '\0']) {
        return Err(err("arguments", format!("{what} `{s}` cannot be used")));
    }
    Ok(())
}

fn validate_expr_arg(what: &str, s: &str) -> Result<(), ApiError> {
    if s.trim().is_empty() || s.contains([';', '\\', '\n', '\r', '\0']) {
        return Err(err("arguments", format!("{what} `{s}` cannot be used")));
    }
    let mut depth: i32 = 0;
    for ch in s.chars() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth < 0 {
                    return Err(err("arguments", format!("{what} `{s}` has unbalanced braces")));
                }
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(err("arguments", format!("{what} `{s}` has unbalanced braces")));
    }
    Ok(())
}

fn validate_path_arg(what: &str, p: &Path) -> Result<String, ApiError> {
    let s = p.display().to_string();
    if s.trim().is_empty() || s.contains(['{', '}', '\\', '[', ']', '$', ';', '\n', '\r', '\0']) {
        return Err(err("arguments", format!("{what} `{s}` cannot be used")));
    }
    Ok(s)
}

fn prove_task_props(s: &mut informal_fpv::Session, task: &str) -> Result<(), ApiError> {
    let t = s.task_name(task).map_err(|e| err("rejected", e))?;
    let which: Vec<usize> = s
        .props_of(&t)
        .into_iter()
        .filter(|&i| s.props[i].enabled && s.props[i].kind != informal_fpv::Kind::Assume)
        .collect();
    if !which.is_empty() {
        s.prove(&which)
            .map_err(|e| err("rejected", format!("{e:#}")))?;
    }
    Ok(())
}

impl Api {
    fn propose_app_command(&self, cmd: String, rationale: String) -> Reply {
        self.propose(Proposal {
            id: 0,
            kind: "command".into(),
            name: None,
            text: cmd,
            rationale,
            state: "pending".into(),
            error: None,
        })
    }

    // -------------------------------------------------------- formal apps

    pub(super) fn prove_cache(&self, args: &Value) -> Reply {
        self.changing()?;
        let enabled = opt_bool(args, "enabled")?;
        let mode = opt_str(args, "mode")?;
        let path_opt = match opt_str(args, "path")? {
            Some(raw) => {
                if Path::new(&raw)
                    .components()
                    .any(|c| matches!(c, std::path::Component::ParentDir))
                {
                    return Err(err("path", format!("{raw} must not contain '..'")));
                }
                let joined = self.opts.root.join(&raw);
                if !joined.starts_with(&self.opts.root) {
                    return Err(err(
                        "path",
                        format!("{raw} is outside {}", self.opts.root.display()),
                    ));
                }
                Some(joined)
            }
            None => None,
        };
        if let Some(ref m) = mode {
            if !matches!(m.as_str(), "rw" | "ro" | "wo") {
                return Err(wrong("mode", "one of rw, ro, wo"));
            }
        }
        self.on_shell(false, move |sh| {
            let mut s = sh.session.borrow_mut();
            if let Some(en) = enabled {
                s.prove_cache = en;
            }
            if let Some(p) = path_opt {
                s.prove_cache_dir = Some(p);
            }
            if let Some(m) = mode {
                s.prove_cache_mode = informal_fpv::cache::CacheMode::parse(&m)
                    .ok_or_else(|| wrong("mode", "one of rw, ro, wo"))?;
            }
            let mode_str = match s.prove_cache_mode {
                informal_fpv::cache::CacheMode::ReadWrite => "rw",
                informal_fpv::cache::CacheMode::ReadOnly => "ro",
                informal_fpv::cache::CacheMode::WriteOnly => "wo",
            };
            let mut reply = serde_json::Map::new();
            reply.insert("schema".into(), json!("informal.prove_cache/1"));
            reply.insert("enabled".into(), json!(s.prove_cache));
            reply.insert("mode".into(), json!(mode_str));
            if let Some(ref dir) = s.prove_cache_dir {
                reply.insert("path".into(), json!(dir.display().to_string()));
            }
            Ok(Value::Object(reply))
        })?
    }

    pub(super) fn check_cov(&self, args: &Value, long: bool) -> Reply {
        self.changing()?;
        let action = req_str(args, "action")?;
        let models = strings(args, "models")?;
        let proof_core = opt_bool(args, "proof_core")?.unwrap_or(false);
        let mut parsed_models = Vec::new();
        for m in &models {
            validate_ident_arg("model", m)?;
            for cm in informal_fpv::cov::CovModel::parse_list(m).map_err(|e| err("rejected", e))? {
                if !parsed_models.contains(&cm) {
                    parsed_models.push(cm);
                }
            }
        }
        if !matches!(action.as_str(), "init" | "measure" | "clear" | "list") {
            return Err(wrong(
                "action",
                &format!("init, measure, list, or clear (got {action})"),
            ));
        }
        if action != "list" && self.opts.mode == Mode::Propose {
            let cmd = match action.as_str() {
                "init" => {
                    let mut c = String::from("check_cov -init");
                    if !models.is_empty() {
                        c.push_str(&format!(" -model {}", tcl_quote(&models.join(" "))?));
                    }
                    if proof_core {
                        c.push_str(" -enable_prove_based_proof_core");
                    }
                    c
                }
                "measure" => {
                    let mut c = String::from("check_cov -measure");
                    if !models.is_empty() {
                        c.push_str(&format!(" -type {}", tcl_quote(&models.join(" "))?));
                    }
                    c
                }
                "clear" => "check_cov -clear".into(),
                _ => unreachable!(),
            };
            let rationale = opt_str(args, "rationale")?
                .unwrap_or_else(|| format!("Run formal coverage action `{action}`"));
            return self.propose_app_command(cmd, rationale);
        }
        self.on_shell(long, move |sh| {
            match action.as_str() {
                "init" => {
                    let mut s = sh.session.borrow_mut();
                    let imported_hits = std::mem::take(&mut s.cov.imported_hits);
                    let security_patterns = std::mem::take(&mut s.cov.security_patterns);
                    s.cov = informal_fpv::cov::CovState {
                        initialized: true,
                        models: parsed_models,
                        prove_based: proof_core,
                        waivers: Vec::new(),
                        items: Vec::new(),
                        measured: false,
                        imported_hits,
                        security_patterns,
                        formal_checks_run: 0,
                        sim_skipped: 0,
                    };
                }
                "measure" => {
                    let mut s = sh.session.borrow_mut();
                    informal_fpv::cov::measure(&mut s, &[], &parsed_models, None)
                        .map_err(|e| err("rejected", e))?;
                }
                "clear" => {
                    sh.session.borrow_mut().cov = Default::default();
                }
                "list" => {}
                _ => unreachable!(),
            }
            let s = sh.session.borrow();
            let active_models: Vec<String> = s
                .cov
                .active_models()
                .into_iter()
                .map(|m| m.as_str().to_string())
                .collect();
            let items: Vec<Value> = s
                .cov
                .items
                .iter()
                .map(|it| {
                    json!({
                        "id": it.id,
                        "task": it.task,
                        "model": it.model.as_str(),
                        "name": it.name,
                        "status": it.status.word(),
                        "detail": it.detail,
                    })
                })
                .collect();
            let report = informal_fpv::cov::format_report(&s.cov, None, None, &[], false);
            Ok(json!({
                "schema": "informal.cov/1",
                "initialized": s.cov.initialized,
                "measured": s.cov.measured,
                "proof_core": s.cov.prove_based,
                "models": active_models,
                "report": report,
                "items": items,
            }))
        })?
    }

    pub(super) fn check_conn(&self, args: &Value, long: bool) -> Reply {
        self.changing()?;
        let action = req_str(args, "action")?;
        if !matches!(action.as_str(), "load" | "prove" | "clear" | "list") {
            return Err(wrong(
                "action",
                &format!("load, prove, list, or clear (got {action})"),
            ));
        }
        let csv_path = match opt_str(args, "file")? {
            Some(f) => {
                validate_signal_arg("file", &f)?;
                let p = self.below_root(&f)?;
                validate_path_arg("file", &p)?;
                Some(p)
            }
            None => None,
        };
        if action == "load" && csv_path.is_none() {
            return Err(err("arguments", "`file` is required when action is `load`"));
        }
        if action != "list" && self.opts.mode == Mode::Propose {
            let cmd = match action.as_str() {
                "load" => format!(
                    "check_conn -load {}",
                    tcl_quote(&csv_path.as_ref().unwrap().display().to_string())?
                ),
                "prove" => "check_conn -prove".into(),
                "clear" => "check_conn -clear".into(),
                _ => unreachable!(),
            };
            let rationale = opt_str(args, "rationale")?
                .unwrap_or_else(|| format!("Run connectivity check action `{action}`"));
            return self.propose_app_command(cmd, rationale);
        }
        self.on_shell(long, move |sh| {
            match action.as_str() {
                "load" => {
                    let p = csv_path.expect("validated above");
                    let mut s = sh.session.borrow_mut();
                    informal_fpv::conn::load_csv_into_session(
                        &mut s,
                        &p,
                        informal_fpv::conn::DEFAULT_CONN_TASK,
                    )
                    .map_err(|e| err("rejected", e))?;
                }
                "prove" => {
                    let mut s = sh.session.borrow_mut();
                    prove_task_props(&mut s, informal_fpv::conn::DEFAULT_CONN_TASK)?;
                }
                "clear" => {
                    let mut s = sh.session.borrow_mut();
                    let task_name = informal_fpv::conn::DEFAULT_CONN_TASK;
                    if s.tasks.iter().any(|t| t.name == task_name) {
                        s.props.retain(|p| {
                            !(p.task == task_name && p.kind == informal_fpv::Kind::Assert)
                        });
                    }
                }
                "list" => {}
                _ => unreachable!(),
            }
            let s = sh.session.borrow();
            let props: Vec<Value> = s
                .props
                .iter()
                .filter(|p| p.task == informal_fpv::conn::DEFAULT_CONN_TASK)
                .map(|p| prop_view(p, false))
                .collect();
            Ok(json!({
                "schema": "informal.conn/1",
                "count": props.len(),
                "properties": props,
            }))
        })?
    }

    pub(super) fn check_xprop(&self, args: &Value, long: bool) -> Reply {
        self.changing()?;
        let action = req_str(args, "action")?;
        if !matches!(action.as_str(), "init" | "prove" | "clear" | "list") {
            return Err(wrong(
                "action",
                &format!("init, prove, list, or clear (got {action})"),
            ));
        }
        let targets = strings(args, "targets")?;
        let x_sources = strings(args, "x_sources")?;
        let to = strings(args, "to")?;
        let mut parsed_targets = Vec::new();
        for t in &targets {
            validate_ident_arg("target", t)?;
            for tok in t.split(|c: char| c.is_whitespace() || c == ',') {
                if tok.is_empty() {
                    continue;
                }
                let lower = tok.to_ascii_lowercase();
                if !matches!(
                    lower.as_str(),
                    "outputs" | "control" | "memories" | "assertions" | "all"
                ) {
                    return Err(wrong(
                        "targets",
                        &format!(
                            "one of outputs, control, memories, assertions, all (got {tok})"
                        ),
                    ));
                }
                parsed_targets.push(lower);
            }
        }
        let mut parsed_sources = Vec::new();
        for src in &x_sources {
            validate_signal_arg("x_source", src)?;
            parsed_sources.extend(src.split_whitespace().map(String::from));
        }
        let mut parsed_to = Vec::new();
        for dst in &to {
            validate_signal_arg("to", dst)?;
            parsed_to.extend(dst.split_whitespace().map(String::from));
        }
        if action != "list" && self.opts.mode == Mode::Propose {
            let cmd = match action.as_str() {
                "init" => {
                    let mut c = String::from("check_xprop -init");
                    if !parsed_targets.is_empty() {
                        c.push_str(&format!(" -targets {}", tcl_quote(&parsed_targets.join(" "))?));
                    }
                    for src in &parsed_sources {
                        c.push_str(&format!(" -x_source {}", tcl_quote(src)?));
                    }
                    for dst in &parsed_to {
                        c.push_str(&format!(" -to {}", tcl_quote(dst)?));
                    }
                    c
                }
                "prove" => "check_xprop -prove".into(),
                "clear" => "check_xprop -clear".into(),
                _ => unreachable!(),
            };
            let rationale = opt_str(args, "rationale")?
                .unwrap_or_else(|| format!("Run X-propagation check action `{action}`"));
            return self.propose_app_command(cmd, rationale);
        }
        self.on_shell(long, move |sh| {
            match action.as_str() {
                "init" => {
                    let mut s = sh.session.borrow_mut();
                    s.xprop = informal_fpv::xprop::XpropState {
                        initialized: true,
                        categories: parsed_targets,
                        x_sources: parsed_sources,
                        explicit_targets: parsed_to,
                        waivers: Vec::new(),
                        items: Vec::new(),
                    };
                }
                "prove" => {
                    let mut s = sh.session.borrow_mut();
                    informal_fpv::xprop::prove(&mut s, None, None)
                        .map_err(|e| err("rejected", e))?;
                }
                "clear" => {
                    sh.session.borrow_mut().xprop = Default::default();
                }
                "list" => {}
                _ => unreachable!(),
            }
            let s = sh.session.borrow();
            let items: Vec<Value> = s
                .xprop
                .items
                .iter()
                .map(|it| {
                    let mut o = serde_json::Map::new();
                    o.insert("name".into(), json!(it.name));
                    o.insert("category".into(), json!(it.category));
                    o.insert("status".into(), json!(it.status.word()));
                    if let informal_fpv::xprop::XpropStatus::Cex { depth: Some(d) } = it.status {
                        o.insert("depth".into(), json!(d));
                    }
                    if let Some(ref eng) = it.engine {
                        o.insert("engine".into(), json!(eng));
                    }
                    if let Some(ref tr) = it.trace {
                        o.insert("trace".into(), json!(tr));
                    }
                    Value::Object(o)
                })
                .collect();
            let report = informal_fpv::xprop::format_report(&s.xprop);
            Ok(json!({
                "schema": "informal.xprop/1",
                "initialized": s.xprop.initialized,
                "report": report,
                "items": items,
            }))
        })?
    }

    pub(super) fn check_spv(&self, args: &Value, long: bool) -> Reply {
        self.changing()?;
        let action = req_str(args, "action")?;
        if !matches!(action.as_str(), "create" | "prove" | "clear" | "list") {
            return Err(wrong(
                "action",
                &format!("create, prove, list, or clear (got {action})"),
            ));
        }
        let name = opt_str(args, "name")?;
        let from = strings(args, "from")?;
        let to = strings(args, "to")?;
        let cond = opt_str(args, "cond")?;
        if let Some(ref n) = name {
            validate_ident_arg("name", n)?;
        }
        let mut parsed_from = Vec::new();
        for f in &from {
            validate_signal_arg("from", f)?;
            parsed_from.extend(f.split_whitespace().map(String::from));
        }
        let mut parsed_to = Vec::new();
        for t in &to {
            validate_signal_arg("to", t)?;
            parsed_to.extend(t.split_whitespace().map(String::from));
        }
        if let Some(ref c) = cond {
            validate_expr_arg("cond", c)?;
        }
        if action == "create" && (parsed_from.is_empty() || parsed_to.is_empty()) {
            return Err(err(
                "arguments",
                "`from` and `to` are required when action is `create`",
            ));
        }
        if action != "list" && self.opts.mode == Mode::Propose {
            let cmd = match action.as_str() {
                "create" => {
                    let mut c = String::from("check_spv -create");
                    if let Some(ref n) = name {
                        c.push_str(&format!(" -name {}", tcl_quote(n)?));
                    }
                    c.push_str(&format!(" -from {}", tcl_quote(&parsed_from.join(" "))?));
                    c.push_str(&format!(" -to {}", tcl_quote(&parsed_to.join(" "))?));
                    if let Some(ref expr) = cond {
                        c.push_str(&format!(" -cond {}", tcl_quote(expr)?));
                    }
                    c
                }
                "prove" => "check_spv -prove".into(),
                "clear" => "check_spv -clear".into(),
                _ => unreachable!(),
            };
            let rationale = opt_str(args, "rationale")?
                .unwrap_or_else(|| format!("Run SPV check action `{action}`"));
            return self.propose_app_command(cmd, rationale);
        }
        self.on_shell(long, move |sh| {
            match action.as_str() {
                "create" => {
                    let mut s = sh.session.borrow_mut();
                    let rule_name = name.unwrap_or_else(|| format!("spv_{}", s.spv.len() + 1));
                    if s.spv.iter().any(|r| r.name == rule_name) {
                        return Err(err(
                            "rejected",
                            format!("check_spv: rule `{rule_name}` already exists"),
                        ));
                    }
                    let task = s.current_task.clone();
                    s.spv.push(informal_fpv::spv::SpvRule {
                        name: rule_name,
                        task,
                        from: parsed_from,
                        to: parsed_to,
                        cond,
                        status: informal_fpv::spv::SpvStatus::Unprocessed,
                        engine: None,
                        ms: 0,
                        trace: None,
                    });
                }
                "prove" => {
                    let mut s = sh.session.borrow_mut();
                    informal_fpv::spv::prove_spv(&mut s, None, None)
                        .map_err(|e| err("rejected", e))?;
                }
                "clear" => {
                    sh.session.borrow_mut().spv.clear();
                }
                "list" => {}
                _ => unreachable!(),
            }
            let s = sh.session.borrow();
            let rules: Vec<Value> = s
                .spv
                .iter()
                .map(|r| {
                    let mut o = serde_json::Map::new();
                    o.insert("name".into(), json!(r.name));
                    o.insert("task".into(), json!(r.task));
                    o.insert("from".into(), json!(r.from));
                    o.insert("to".into(), json!(r.to));
                    if let Some(ref c) = r.cond {
                        o.insert("cond".into(), json!(c));
                    }
                    o.insert("status".into(), json!(r.status.word()));
                    if let informal_fpv::spv::SpvStatus::Cex { depth: Some(d) } = r.status {
                        o.insert("depth".into(), json!(d));
                    }
                    if let Some(ref eng) = r.engine {
                        o.insert("engine".into(), json!(eng));
                    }
                    if let Some(ref tr) = r.trace {
                        o.insert("trace".into(), json!(tr));
                    }
                    Value::Object(o)
                })
                .collect();
            let report = informal_fpv::spv::format_report(&s.spv);
            Ok(json!({
                "schema": "informal.spv/1",
                "report": report,
                "rules": rules,
            }))
        })?
    }

    pub(super) fn check_sec(&self, args: &Value, long: bool) -> Reply {
        self.changing()?;
        let action = req_str(args, "action")?;
        if !matches!(action.as_str(), "setup" | "prove" | "clear" | "list") {
            return Err(wrong(
                "action",
                &format!("setup, prove, list, or clear (got {action})"),
            ));
        }
        let spec_raw = strings(args, "spec_files")?;
        let imp_raw = strings(args, "imp_files")?;
        let mut spec_files = Vec::with_capacity(spec_raw.len());
        for f in &spec_raw {
            spec_files.push(self.below_root(f)?);
        }
        let mut imp_files = Vec::with_capacity(imp_raw.len());
        for f in &imp_raw {
            imp_files.push(self.below_root(f)?);
        }
        let spec_top = opt_str(args, "spec_top")?;
        let imp_top = opt_str(args, "imp_top")?;
        let clock = opt_str(args, "clock")?;
        let reset = opt_str(args, "reset")?;
        let lec = opt_bool(args, "lec")?.unwrap_or(false);
        let latency = opt_u64(args, "latency")?.unwrap_or(0) as u32;
        let x_mode = match opt_str(args, "x_mode")? {
            Some(v) => informal_fpv::sec::SecXMode::parse(&v).map_err(|e| wrong("x_mode", &e))?,
            None => informal_fpv::sec::SecXMode::Free,
        };
        let assumptions = strings(args, "assumptions")?;

        if action == "setup" && (spec_files.is_empty() || imp_files.is_empty()) {
            return Err(err(
                "arguments",
                "`spec_files` and `imp_files` are required when action is `setup`",
            ));
        }

        if action != "list" && self.opts.mode == Mode::Propose {
            let cmd = match action.as_str() {
                "setup" => {
                    let mut c = String::from("check_sec -setup");
                    if lec {
                        c.push_str(" -lec");
                    }
                    if latency > 0 {
                        c.push_str(&format!(" -latency {latency}"));
                    }
                    if x_mode != informal_fpv::sec::SecXMode::Free {
                        c.push_str(&format!(" -x_mode {}", x_mode.as_str()));
                    }
                    let sf: Vec<String> = spec_files
                        .iter()
                        .map(|p| validate_path_arg("spec_files", p))
                        .collect::<Result<_, _>>()?;
                    let ifiles: Vec<String> = imp_files
                        .iter()
                        .map(|p| validate_path_arg("imp_files", p))
                        .collect::<Result<_, _>>()?;
                    c.push_str(&format!(" -spec_files {}", tcl_quote(&sf.join(" "))?));
                    c.push_str(&format!(" -imp_files {}", tcl_quote(&ifiles.join(" "))?));
                    if let Some(ref st) = spec_top {
                        validate_ident_arg("spec_top", st)?;
                        c.push_str(&format!(" -spec_top {}", tcl_quote(st)?));
                    }
                    if let Some(ref it) = imp_top {
                        validate_ident_arg("imp_top", it)?;
                        c.push_str(&format!(" -imp_top {}", tcl_quote(it)?));
                    }
                    if let Some(ref clk) = clock {
                        validate_signal_arg("clock", clk)?;
                        c.push_str(&format!(" -clock {}", tcl_quote(clk)?));
                    }
                    if let Some(ref rst) = reset {
                        validate_expr_arg("reset", rst)?;
                        c.push_str(&format!(" -reset {}", tcl_quote(rst)?));
                    }
                    for a in &assumptions {
                        validate_expr_arg("assumptions", a)?;
                        c.push_str(&format!(" -assume {}", tcl_quote(a)?));
                    }
                    c
                }
                "prove" => "check_sec -prove".into(),
                "clear" => "check_sec -clear".into(),
                _ => unreachable!(),
            };
            let rationale = opt_str(args, "rationale")?
                .unwrap_or_else(|| format!("Run equivalence check action `{action}`"));
            return self.propose_app_command(cmd, rationale);
        }

        self.on_shell(long, move |sh| {
            match action.as_str() {
                "setup" => {
                    let setup = informal_fpv::sec::SecSetup {
                        spec_files,
                        spec_top,
                        imp_files,
                        imp_top,
                        clock,
                        reset,
                        lec,
                        latency,
                        x_mode,
                        assumptions,
                        ..Default::default()
                    };
                    let mut s = sh.session.borrow_mut();
                    informal_fpv::sec::setup_sec(&mut s, setup).map_err(|e| err("rejected", e))?;
                }
                "prove" => {
                    let mut s = sh.session.borrow_mut();
                    informal_fpv::sec::prove_sec(&mut s, None, None)
                        .map_err(|e| err("rejected", e))?;
                }
                "clear" => {
                    sh.session.borrow_mut().sec = Default::default();
                }
                "list" => {}
                _ => unreachable!(),
            }
            let s = sh.session.borrow();
            let configured = s.sec.setup.is_some();
            let cur_lec = s.sec.setup.as_ref().is_some_and(|st| st.lec);
            let cur_lat = s.sec.setup.as_ref().map_or(0, |st| st.latency);
            let checks: Vec<Value> = s
                .sec
                .checks
                .iter()
                .map(|c| {
                    let mut o = serde_json::Map::new();
                    o.insert("name".into(), json!(c.name));
                    o.insert("kind".into(), json!(c.kind));
                    o.insert("spec_sig".into(), json!(c.spec_sig));
                    o.insert("imp_sig".into(), json!(c.imp_sig));
                    o.insert("width".into(), json!(c.width));
                    o.insert("latency".into(), json!(c.latency));
                    o.insert("status".into(), json!(c.status.word()));
                    if let informal_fpv::sec::SecStatus::Cex { depth: Some(d) } = c.status {
                        o.insert("depth".into(), json!(d));
                    }
                    if let Some(ref eng) = c.engine {
                        o.insert("engine".into(), json!(eng));
                    }
                    if let Some(ref tr) = c.trace {
                        o.insert("trace".into(), json!(tr));
                    }
                    Value::Object(o)
                })
                .collect();
            let report = informal_fpv::sec::format_report(&s.sec);
            Ok(json!({
                "schema": "informal.sec/1",
                "configured": configured,
                "lec": cur_lec,
                "latency": cur_lat,
                "report": report,
                "checks": checks,
            }))
        })?
    }

    pub(super) fn check_csr(&self, args: &Value, long: bool) -> Reply {
        self.changing()?;
        let action = req_str(args, "action")?;
        if !matches!(action.as_str(), "load" | "prove" | "clear" | "list") {
            return Err(wrong(
                "action",
                &format!("load, prove, list, or clear (got {action})"),
            ));
        }
        let spec_path = match opt_str(args, "file")? {
            Some(f) => {
                validate_signal_arg("file", &f)?;
                let p = self.below_root(&f)?;
                validate_path_arg("file", &p)?;
                Some(p)
            }
            None => None,
        };
        let prefix = opt_str(args, "prefix")?;
        let addr = opt_str(args, "addr")?;
        let wdata = opt_str(args, "wdata")?;
        let rdata = opt_str(args, "rdata")?;
        let we = opt_str(args, "we")?;
        let re = opt_str(args, "re")?;
        if let Some(ref v) = prefix {
            validate_signal_arg("prefix", v)?;
        }
        if let Some(ref v) = addr {
            validate_signal_arg("addr", v)?;
        }
        if let Some(ref v) = wdata {
            validate_signal_arg("wdata", v)?;
        }
        if let Some(ref v) = rdata {
            validate_signal_arg("rdata", v)?;
        }
        if let Some(ref v) = we {
            validate_expr_arg("we", v)?;
        }
        if let Some(ref v) = re {
            validate_expr_arg("re", v)?;
        }
        if action == "load" && spec_path.is_none() {
            return Err(err("arguments", "`file` is required when action is `load`"));
        }
        if action != "list" && self.opts.mode == Mode::Propose {
            let cmd = match action.as_str() {
                "load" => {
                    let mut c = format!(
                        "check_csr -load {}",
                        tcl_quote(&spec_path.as_ref().unwrap().display().to_string())?
                    );
                    if let Some(ref v) = prefix {
                        c.push_str(&format!(" -prefix {}", tcl_quote(v)?));
                    }
                    if let Some(ref v) = addr {
                        c.push_str(&format!(" -addr {}", tcl_quote(v)?));
                    }
                    if let Some(ref v) = wdata {
                        c.push_str(&format!(" -wdata {}", tcl_quote(v)?));
                    }
                    if let Some(ref v) = rdata {
                        c.push_str(&format!(" -rdata {}", tcl_quote(v)?));
                    }
                    if let Some(ref v) = we {
                        c.push_str(&format!(" -we {}", tcl_quote(v)?));
                    }
                    if let Some(ref v) = re {
                        c.push_str(&format!(" -re {}", tcl_quote(v)?));
                    }
                    c
                }
                "prove" => "check_csr -prove".into(),
                "clear" => "check_csr -clear".into(),
                _ => unreachable!(),
            };
            let rationale = opt_str(args, "rationale")?
                .unwrap_or_else(|| format!("Run CSR check action `{action}`"));
            return self.propose_app_command(cmd, rationale);
        }

        self.on_shell(long, move |sh| {
            match action.as_str() {
                "load" => {
                    let p = spec_path.expect("validated above");
                    let bus = informal_fpv::csr::CsrBusConfig {
                        addr,
                        wdata,
                        rdata,
                        we,
                        re,
                        prefix: prefix.unwrap_or_default(),
                        read_latency: 0,
                    };
                    let mut s = sh.session.borrow_mut();
                    informal_fpv::csr::load_csr_into_session(
                        &mut s,
                        &p,
                        informal_fpv::csr::DEFAULT_CSR_TASK,
                        &bus,
                    )
                    .map_err(|e| err("rejected", e))?;
                }
                "prove" => {
                    let mut s = sh.session.borrow_mut();
                    prove_task_props(&mut s, informal_fpv::csr::DEFAULT_CSR_TASK)?;
                }
                "clear" => {
                    let mut s = sh.session.borrow_mut();
                    let task_name = informal_fpv::csr::DEFAULT_CSR_TASK;
                    if s.tasks.iter().any(|t| t.name == task_name) {
                        s.props
                            .retain(|p| !(p.task == task_name && !p.rtl && p.copy_of.is_none()));
                    }
                }
                "list" => {}
                _ => unreachable!(),
            }
            let s = sh.session.borrow();
            let props: Vec<Value> = s
                .props
                .iter()
                .filter(|p| p.task == informal_fpv::csr::DEFAULT_CSR_TASK)
                .map(|p| prop_view(p, false))
                .collect();
            Ok(json!({
                "schema": "informal.csr/1",
                "count": props.len(),
                "properties": props,
            }))
        })?
    }

    pub(super) fn check_protocol(&self, args: &Value, long: bool) -> Reply {
        self.changing()?;
        let action = req_str(args, "action")?;
        if !matches!(action.as_str(), "create" | "prove" | "clear" | "list") {
            return Err(wrong(
                "action",
                &format!("create, prove, list, or clear (got {action})"),
            ));
        }
        let protocol_raw = opt_str(args, "protocol")?;
        let role_raw = opt_str(args, "role")?;
        let name = opt_str(args, "name")?;
        let prefix = opt_str(args, "prefix")?;

        if let Some(ref p) = protocol_raw {
            validate_ident_arg("protocol", p)?;
        }
        if let Some(ref r) = role_raw {
            validate_ident_arg("role", r)?;
        }
        if let Some(ref n) = name {
            validate_ident_arg("name", n)?;
        }
        if let Some(ref p) = prefix {
            validate_signal_arg("prefix", p)?;
        }

        let parsed_proto = if action == "create" {
            let Some(ref proto) = protocol_raw else {
                return Err(err(
                    "arguments",
                    "`protocol` is required when action is `create`",
                ));
            };
            Some(
                informal_fpv::protocol::BusProtocol::parse(proto)
                    .map_err(|e| err("rejected", e))?,
            )
        } else {
            None
        };
        let parsed_role = match role_raw.as_deref() {
            Some(r) => informal_fpv::protocol::BusRole::parse(r).map_err(|e| err("rejected", e))?,
            None => informal_fpv::protocol::BusRole::Slave,
        };

        if action != "list" && self.opts.mode == Mode::Propose {
            let cmd = match action.as_str() {
                "create" => {
                    let mut c = format!(
                        "check_protocol -create -protocol {}",
                        tcl_quote(parsed_proto.unwrap().as_str())?
                    );
                    if let Some(ref r) = role_raw {
                        c.push_str(&format!(" -role {}", tcl_quote(r)?));
                    }
                    if let Some(ref n) = name {
                        c.push_str(&format!(" -name {}", tcl_quote(n)?));
                    }
                    if let Some(ref p) = prefix {
                        c.push_str(&format!(" -prefix {}", tcl_quote(p)?));
                    }
                    c
                }
                "prove" => "check_protocol -prove".into(),
                "clear" => "check_protocol -clear".into(),
                _ => unreachable!(),
            };
            let rationale = opt_str(args, "rationale")?
                .unwrap_or_else(|| format!("Run protocol VIP action `{action}`"));
            return self.propose_app_command(cmd, rationale);
        }

        self.on_shell(long, move |sh| {
            match action.as_str() {
                "create" => {
                    let protocol = parsed_proto.expect("validated above");
                    let spec = informal_fpv::protocol::ProtocolSpec {
                        name: name.unwrap_or_else(|| protocol.as_str().to_string()),
                        protocol,
                        role: parsed_role,
                        prefix: prefix.unwrap_or_default(),
                        map: HashMap::new(),
                        task: informal_fpv::protocol::DEFAULT_PROTOCOL_TASK.to_string(),
                    };
                    let mut s = sh.session.borrow_mut();
                    informal_fpv::protocol::create_protocol_vip(&mut s, &spec)
                        .map_err(|e| err("rejected", e))?;
                }
                "prove" => {
                    let mut s = sh.session.borrow_mut();
                    prove_task_props(&mut s, informal_fpv::protocol::DEFAULT_PROTOCOL_TASK)?;
                }
                "clear" => {
                    let mut s = sh.session.borrow_mut();
                    let task_name = informal_fpv::protocol::DEFAULT_PROTOCOL_TASK;
                    if s.tasks.iter().any(|t| t.name == task_name) {
                        s.props
                            .retain(|p| !(p.task == task_name && !p.rtl && p.copy_of.is_none()));
                    }
                }
                "list" => {}
                _ => unreachable!(),
            }
            let s = sh.session.borrow();
            let props: Vec<Value> = s
                .props
                .iter()
                .filter(|p| p.task == informal_fpv::protocol::DEFAULT_PROTOCOL_TASK)
                .map(|p| prop_view(p, false))
                .collect();
            Ok(json!({
                "schema": "informal.protocol/1",
                "count": props.len(),
                "properties": props,
            }))
        })?
    }
}
