// SPDX-License-Identifier: Apache-2.0
//! Strict bounded batch adapter added by the kirimasim-formal fork.
//! This is a separate executable. The upstream shell and solvers are unchanged.
use anyhow::{anyhow, bail, ensure, Context, Result};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::Path;
use std::process::{Command, ExitCode};

fn identifier(s: &str) -> bool {
    matches!(s.as_bytes().first(), Some(b'a'..=b'z' | b'A'..=b'Z' | b'_'))
        && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Only allow identifier scopes, optional integer indices and an explicit
/// label. Retain the complete path under the top even for repeated labels.
fn property_id(id: &str) -> bool {
    let mut parts = id.rsplit('.');
    let label = parts.next().unwrap_or_default();
    identifier(label)
        && !["_assert_", "_assume_", "_cover_"]
            .iter()
            .any(|prefix| label.starts_with(prefix))
        && parts.all(|scope| {
            let mut fields = scope.split('[');
            identifier(fields.next().unwrap_or_default())
                && fields.all(|field| {
                    field.strip_suffix(']').is_some_and(|index| {
                        let digits = index.strip_prefix('-').unwrap_or(index);
                        !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
                    })
                })
        })
}

/// The pinned svlang can silently omit an entire generate branch when
/// constant evaluation encounters these operators (#10). Inspect expanded
/// syntax so comments, ordinary expressions and macro calls are distinguished.
fn check_generate(source: &Path) -> Result<()> {
    use svlang::{syntax::Child, SyntaxKind::*};

    for tree in svlang::Driver::new().add_file(source).parse()? {
        for node in &tree.nodes {
            if !matches!(node.kind, IfGenerate | LoopGenerate | CaseGenerate) {
                continue;
            }
            // Only direct children belong to the header. Case labels are
            // expressions too, but each ':' or 'default' introduces a body.
            let mut case_body = false;
            for child in &node.children {
                match *child {
                    Child::Token(i) => match &*tree.tokens[i as usize].text {
                        ")" if node.kind != CaseGenerate => break,
                        ":" | "default" => case_body = true,
                        _ => {}
                    },
                    Child::Node(_) if case_body => case_body = false,
                    Child::Node(expr) => {
                        for i in tree.token_range(expr) {
                            let op = &*tree.tokens[i as usize].text;
                            if matches!(op, "inside" | "==?" | "!=?") {
                                bail!("svlang may omit a generate branch with '{op}'. Use explicit comparisons instead.");
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn tagged<'a>(log: &'a str, tag: &str) -> Result<&'a str> {
    let mut lines = log.lines().filter_map(|line| line.strip_prefix(tag));
    let val = lines
        .next()
        .with_context(|| format!("missing marker {tag}"))?;
    ensure!(lines.next().is_none(), "duplicate marker {tag}");
    Ok(val.trim())
}

/// Tcl braces list elements containing brackets. No spaces or escapes
/// are valid in the property ID grammar, so never evaluate a Tcl string.
fn inventory<'a>(log: &'a str, tag: &str) -> Result<impl Iterator<Item = &'a str>> {
    Ok(tagged(log, tag)?.split_whitespace().map(|word| {
        word.strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .unwrap_or(word)
    }))
}

fn classify(dir: &Path, top: &str, depth: u32, log: &str, raw: &Value) -> Result<(Value, u8)> {
    ensure!(
        raw["schema"] == "informal.shell/1" && raw["top"] == top,
        "unexpected report"
    );
    let bound = depth - 1;
    let last: u32 = tagged(log, "KF_LEGAL ")?.parse()?;
    ensure!(last <= bound, "invalid assumption depth");
    // Zero can mean no legal samples OR just sample zero. Do not infer the first
    // impossible sample here. A truncated prefix cannot certify the full horizon.
    let inconsistent = last < bound;
    let mut ids = BTreeMap::new();
    let mut assumptions = Vec::new();
    let prefix = format!("{top}.");
    for (tag, kind) in [
        ("KF_ASSERT ", "assert"),
        ("KF_ASSUME ", "assume"),
        ("KF_COVER ", "cover"),
    ] {
        for name in inventory(log, tag)? {
            let id = name.strip_prefix(&prefix).context("unexpected hierarchy")?;
            ensure!(
                property_id(id),
                "invalid property path or implicit label: {name}"
            );
            ensure!(ids.insert(name, kind).is_none(), "duplicate label {name}");
            if kind == "assume" {
                assumptions.push(id);
            }
        }
    }
    let all: Vec<_> = inventory(log, "KF_ALL ")?.collect();
    ensure!(
        all.len() == ids.len()
            && all.iter().copied().collect::<BTreeSet<_>>() == ids.keys().copied().collect(),
        "incomplete inventory"
    );
    let list = raw["properties"].as_array().context("missing properties")?;
    ensure!(
        !list.is_empty() && raw["summary"]["total"].as_u64() == Some(list.len() as u64),
        "empty or inconsistent report"
    );
    let mut properties = Vec::new();
    let mut witnesses = BTreeSet::new();
    let mut failed = false;
    let mut pending = false;
    let mut any_assert = false;
    for p in list {
        let name = p["name"].as_str().context("name missing")?;
        let kind = ids.remove(name).context("unknown or duplicate property")?;
        ensure!(
            kind != "assume" && p["kind"] == kind,
            "kind mismatch for {name}"
        );
        any_assert |= kind == "assert";
        let status = match (kind, p["status"].as_str()) {
            ("assert", Some("cex")) => {
                failed = true;
                "FAILED"
            }
            ("cover", Some("covered")) => "COVERED",
            ("assert", Some("bounded_proven")) if !inconsistent => {
                ensure!(p["depth"] == bound, "incomplete horizon for {name}");
                "BOUNDED_SAFE"
            }
            ("assert", Some("bounded_proven"))
            | (_, Some("undetermined" | "unprocessed" | "unreachable")) => {
                pending = true;
                "INCONCLUSIVE"
            }
            _ => bail!("unrecognized result for {name}"),
        };
        let mut normalized = json!({"id": &name[prefix.len()..], "kind":kind, "status":status});
        if matches!(status, "FAILED" | "COVERED") {
            let sample = p["depth"].as_u64().context("missing witness depth")?;
            ensure!(
                sample < u64::from(depth),
                "witness outside requested horizon"
            );
            let vcd = format!("work/{}", informal_fpv::trace::file_name(name));
            let meta = fs::metadata(dir.join(&vcd))?;
            ensure!(meta.is_file() && meta.len() > 0, "missing or empty VCD");
            // The shell maps brackets to underscores. Distinct names may
            // therefore refer to the same file, also on case-folding volumes.
            #[cfg(unix)]
            let key = {
                use std::os::unix::fs::MetadataExt;
                (meta.dev(), meta.ino())
            };
            #[cfg(not(unix))]
            let key = vcd.to_ascii_lowercase();
            ensure!(
                witnesses.insert(key),
                "shared VCD for distinct goals: {vcd}"
            );
            normalized["sample"] = json!(sample);
            normalized["vcd"] = json!(vcd);
        }
        properties.push(normalized);
    }
    ensure!(
        ids.values().all(|kind| *kind == "assume"),
        "missing assertion or cover"
    );
    let (status, rc) = if inconsistent {
        ("INCONSISTENT", 2)
    } else if failed {
        ("FAILED", 1)
    } else if pending {
        ("INCONCLUSIVE", 4)
    } else if any_assert {
        ("BOUNDED_SAFE", 0)
    } else {
        ("COVERED", 0)
    };
    Ok((
        json!({"schema":"kirimasim-formal/1","backend":"informal","top":top,
               "depth":depth,"status":status,"assumptions":assumptions,
               "assumption_depth_raw":last,"properties":properties}),
        rc,
    ))
}

fn run() -> Result<u8> {
    let args: Vec<_> = env::args().collect();
    if args.len() != 5 || !identifier(&args[1]) {
        eprintln!("usage: kirimasim-formal TOP DEPTH SOURCE.sv NEW_DIR");
        return Ok(2);
    }
    let top = &args[1];
    let depth = match args[2].parse::<u32>() {
        Ok(d @ 2..=256) => d,
        _ => {
            eprintln!("depth must be 2..256 samples");
            return Ok(2);
        }
    };
    let dir = Path::new(&args[4]);
    if dir.exists() || !Path::new(&args[3]).is_file() {
        eprintln!("expected an existing source and a new output directory");
        return Ok(2);
    }
    fs::create_dir(dir)?;
    // Never interpolate arbitrary paths or source text into Tcl.
    let source = dir.join("design.sv");
    fs::copy(&args[3], &source)?;
    if let Err(error) = check_generate(&source) {
        let message = format!("cannot validate generate expressions: {error:#}");
        fs::write(dir.join("stderr.log"), format!("{message}\n"))?;
        eprintln!("{message}");
        return Ok(2);
    }
    let bound = depth - 1;
    let script = format!(
        r#"analyze -sv12 design.sv
elaborate -top {top} -disable_auto_bbox
clock clk
reset -none
set_engines informal-bmc
set_prove_cache off
puts "KF_ASSERT [get_property_list -include {{type assert}}]"
puts "KF_ASSUME [get_property_list -include {{type assume}}]"
puts "KF_COVER [get_property_list -include {{type cover}}]"
puts "KF_ALL [get_property_list]"
puts "KF_LEGAL [check_assumptions -depth {bound}]"
prove -all -time_limit 3s -total_time_limit 25s -bound {bound}
report -detail
"#
    );
    fs::write(dir.join("run.tcl"), script)?;
    let shell = env::current_exe()?.with_file_name("informal");
    let result = Command::new(shell)
        .current_dir(dir)
        .args([
            "shell",
            "run.tcl",
            "--workdir",
            "work",
            "--report-json",
            "raw.json",
        ])
        .output()
        .context("build both informal-cli binaries first")?;
    fs::write(dir.join("stdout.log"), &result.stdout)?;
    fs::write(dir.join("stderr.log"), &result.stderr)?;
    if !result.status.success() {
        eprintln!("InFormal shell failed, see stderr.log");
        return Ok(if result.status.code() == Some(1) {
            2
        } else {
            3
        });
    }
    let log = std::str::from_utf8(&result.stdout)?;
    let raw: Value = serde_json::from_slice(&fs::read(dir.join("raw.json"))?)?;
    if raw["properties"].as_array().is_some_and(Vec::is_empty) {
        eprintln!("no assertion or cover goals");
        return Ok(2);
    }
    let (report, rc) = classify(dir, top, depth, log, &raw)?;
    fs::write(dir.join("report.json"), serde_json::to_vec_pretty(&report)?)?;
    println!(
        "{}",
        report["status"]
            .as_str()
            .ok_or_else(|| anyhow!("status missing"))?
    );
    Ok(rc)
}

fn main() -> ExitCode {
    match run() {
        Ok(rc) => rc.into(),
        Err(e) => {
            eprintln!("error: {e:#}");
            ExitCode::from(3)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const LOG: &str = "KF_ASSERT m.p\nKF_ASSUME m.a\nKF_COVER \nKF_ALL m.a m.p\nKF_LEGAL 2\n";

    fn report() -> Value {
        json!({"schema":"informal.shell/1","top":"m","summary":{"total":1},
          "properties":[{"kind":"assert","name":"m.p","status":"bounded_proven","depth":2}]})
    }

    #[test]
    fn bounded_success_needs_full_inventory_and_depth() {
        let (r, exit) = classify(Path::new("."), "m", 3, LOG, &report()).unwrap();
        assert_eq!(exit, 0);
        assert_eq!(r["assumptions"], json!(["a"]));
        assert_eq!(r["status"], "BOUNDED_SAFE");
        let mut bad = report();
        bad["properties"][0]["depth"] = json!(1);
        assert!(classify(Path::new("."), "m", 3, LOG, &bad).is_err());
        assert!(classify(
            Path::new("."),
            "m",
            3,
            &LOG.replace("m.a m.p", "m.p"),
            &report()
        )
        .is_err());
        assert!(classify(Path::new("."), "m", 3, &LOG.repeat(2), &report()).is_err());
    }
    #[test]
    fn no_success_after_prefix_disappears() {
        let (r, rc) = classify(
            Path::new("."),
            "m",
            3,
            &LOG.replace("LEGAL 2", "LEGAL 0"),
            &report(),
        )
        .unwrap();
        assert_eq!(rc, 2);
        assert_eq!(r["status"], "INCONSISTENT");
        assert_eq!(r["properties"][0]["status"], "INCONCLUSIVE");
    }
    #[test]
    fn missing_trace_or_unknown_schema_is_an_error() {
        let mut bad = report();
        bad["properties"][0]["status"] = json!("cex");
        assert!(classify(Path::new("absent-directory"), "m", 3, LOG, &bad).is_err());
        bad["schema"] = json!("future/2");
        assert!(classify(Path::new("."), "m", 3, LOG, &bad).is_err());
    }
    #[test]
    fn accept_only_indexed_scopes_and_explicit_labels() {
        for valid in ["p", "a.b[2].c[-1].p", "items[1][2].cp"] {
            assert!(property_id(valid), "{valid}");
        }
        for invalid in [
            ".p",
            "a..p",
            "p[0]",
            "a[].p",
            "a[-].p",
            "a[1]x.p",
            "a[0]._assert_1",
            "a._assume_3",
            "a._cover_5",
            "../a.p",
            "a[expr 1].p",
            "a;exit.p",
            "{a}.p",
        ] {
            assert!(!property_id(invalid), "{invalid}");
        }
    }
    #[test]
    fn never_interpolate_tcl_in_top() {
        for invalid in ["m;exit", "a b", "m[x]", "$top", "", "9bad", "a\nexit"] {
            assert!(!identifier(invalid));
        }
    }
}
