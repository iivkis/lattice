//! Current normative §14 examples, extracted from the specification rather
//! than duplicated as corpus fixtures.
//!
//! This is a frontend measurement, not a conformance claim. In particular,
//! `E1002` rows record unsupported current syntax; they are not an invitation
//! to restore the old fixture corpus or to preserve its previous syntax.

use std::path::{Path, PathBuf};
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn normative_block(spec: &str, section: &str) -> String {
    let marker = format!("### {section} `");
    let heading = spec
        .find(&marker)
        .unwrap_or_else(|| panic!("missing normative heading for §{section}"));
    let tail = &spec[heading..];
    let fence = tail
        .find("```lat\n")
        .unwrap_or_else(|| panic!("missing lat block for §{section}"));
    let body = &tail[fence + "```lat\n".len()..];
    let end = body
        .find("\n```")
        .unwrap_or_else(|| panic!("unterminated lat block for §{section}"));
    body[..end].to_string()
}

/// Add root `pub` in memory using the policy-root convention of the old
/// corpus. This keeps the normative block itself unchanged in the specification.
/// Nested module items are already public where required.
fn with_corpus_roots(section: &str, body: &str) -> String {
    let mut out = String::new();
    for line in body.lines() {
        let mut line = line.to_string();
        if line.starts_with("fn ")
            || line.starts_with("unsafe fn ")
            || line.starts_with("chor fn ")
            || line.starts_with("stream fn ")
            || line.starts_with("async fn ")
        {
            line = format!("pub {line}");
        }
        if section == "14.6" && line.starts_with("const SCALE:") {
            line = format!("pub {line}");
        }
        if section == "14.9" && line.starts_with("enum BotState") {
            line = format!("pub {line}");
        }
        out.push_str(&line);
        out.push('\n');
    }
    out
}

fn field(json: &str, key: &str) -> String {
    let Some(i) = json.find(key) else {
        return String::new();
    };
    let rest = &json[i + key.len()..];
    match rest.find('"') {
        Some(j) => rest[..j].to_string(),
        None => String::new(),
    }
}

fn first_code(path: &Path) -> String {
    let out = Command::new(BIN)
        .args(["check", path.to_str().unwrap(), "--json"])
        .output()
        .expect("run lat check");
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    if !text.contains("\"code\":") {
        return if text.contains("[") {
            "clean".to_string()
        } else {
            format!("no-json: {text}")
        };
    }
    let code = field(&text, "\"code\":\"");
    let sub = field(&text, "\"subcode\":\"");
    if code.is_empty() {
        "clean".to_string()
    } else if sub.is_empty() {
        code
    } else {
        format!("{code}:{sub}")
    }
}

#[test]
fn normative_examples_have_current_frontend_verdicts() {
    let spec_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/LATTICE_v3.0.6_SPEC.md");
    let spec = std::fs::read_to_string(spec_path).expect("read normative specification");
    let dir = std::env::temp_dir().join(format!("lat-normative-examples-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();

    // `clean` means the current frontend accepted the example. `E1002` is an
    // explicit measurement of a current parser gap, not a pass or a requirement
    // to preserve the previous syntax.
    let cases = [
        ("14.1", "clean"),
        ("14.2", "clean"),
        ("14.3", "E1002"),
        ("14.4", "E1002"),
        ("14.5", "E1004:UNKNOWN_NAME"),
        ("14.6", "clean"),
        ("14.7", "E3001:DOUBLE_CONSUME"),
        // §14.8 passes `dto.email.as_str()` to a trait method, and the frontend
        // now refuses `StringBuf::as_str`: a native `&str` is read through the
        // runtime header, which a buffer's own length prefix is not
        // (DEVIATIONS D-01.4). The capability error this section used to reach
        // is covered by `corpus/min/effect_without_cap.lat`.
        ("14.8", "E2001:TYPE_MISMATCH"),
        ("14.9", "clean"),
        ("14.10", "clean"),
        ("14.11", "E1002"),
        ("14.12", "E1002"),
    ];
    let mut bad = Vec::new();
    for (section, want) in cases {
        let body = normative_block(&spec, section);
        let path = dir.join(format!("{section}.lat"));
        std::fs::write(&path, with_corpus_roots(section, &body)).unwrap();
        let got = first_code(&path);
        if got != want {
            bad.push(format!("§{section}: expected {want}, got {got}"));
        }
    }
    assert!(
        bad.is_empty(),
        "normative example verdicts changed; update this test and DEVIATIONS:\n{}",
        bad.join("\n")
    );
}
