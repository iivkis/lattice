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
        // This test measures the *frontend* verdict, so the §7.2 header
        // preflight is deliberately left without a C frontend: `unchecked` is
        // the deterministic answer for a bind block, and whether §14.10's
        // prototypes match the *real* `sqlite3.h` is §16 evidence (D-02), not a
        // parser measurement (D-08).
        .env("LAT_CLANG", "/nonexistent/lat-frontend-only")
        .output()
        .expect("run lat check");
    if out.status.code() == Some(3) {
        return "unchecked".to_string();
    }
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
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/spec/LATTICE_v3.0.6_SPEC.md");
    let spec = std::fs::read_to_string(spec_path).expect("read normative specification");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lat-normative-examples");
    std::fs::create_dir_all(&dir).unwrap();

    let mut bad = Vec::new();
    for (section, want) in CASES {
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

// `clean` means the current frontend accepted the example. `E1002` is an
// explicit measurement of a current parser gap, not a pass or a requirement to
// preserve the previous syntax. `unchecked` means the frontend accepted it but
// the run cannot answer a question the program asks (§7.2 without a C frontend)
// — that is not a pass either.
const CASES: [(&str, &str); 12] = [
    ("14.1", "clean"),
    ("14.2", "clean"),
    ("14.3", "E1002"),
    ("14.4", "E1002"),
    ("14.5", "E1004:UNKNOWN_NAME"),
    ("14.6", "clean"),
    // §14.7's `unsafe { }` is §7.1 surface: refused, not lowered as a
    // plain safe block (D-87). The example stays normative; this row
    // records what the frontend does with it today.
    ("14.7", "E5001:RAW_ESCAPE"),
    // §14.8 passes `dto.email.as_str()` to a trait method without reaching
    // a capability: the view carries its own length now (D-01.5), so the
    // refusal it used to hit is gone and the section reaches the
    // capability error it is about.
    ("14.8", "E3005:CAP_MISSING"),
    ("14.9", "clean"),
    // The frontend accepts §14.10's bind block; whether it matches a real
    // `sqlite3.h` is the §7.2 preflight's question and §16's evidence
    // (D-02/D-08), so the verdict here is `unchecked`, not `clean`.
    ("14.10", "unchecked"),
    // §14.11 is written in the removed `async fn`/`.await` surface: the
    // diagnostic is now the deliberate E1002/ASYNC_REMOVED (no-legacy,
    // D-104), not a parser gap. The example is rewritten to the nursery
    // form with the strand driver (ASYNC.md phase 3).
    ("14.11", "E1002:ASYNC_REMOVED"),
    ("14.12", "E1002"),
];

/// `corpus/CASES.md` lists the same verdicts, and a document that says `clean`
/// while the test measures `unchecked` reads like an answer (this row was wrong
/// for §14.10 until 2026-12-29). The table is therefore checked against `CASES`:
/// one row per section, and the row agrees about `clean` / `unchecked` / a code.
#[test]
fn the_corpus_document_lists_the_same_verdicts() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../corpus/CASES.md");
    let doc = std::fs::read_to_string(&path).expect("read corpus/CASES.md");
    let mut bad = Vec::new();
    for (section, want) in CASES {
        let Some(row) = doc
            .lines()
            .find(|line| line.trim_start().starts_with(&format!("| {section} ")))
        else {
            bad.push(format!("§{section}: no row in corpus/CASES.md"));
            continue;
        };
        // The verdict is the second cell: the first one carries the section and
        // the example's name, and §14.8's name is `clean_users_service`.
        let verdict = row.split('|').nth(2).unwrap_or("");
        let clean = verdict.contains("clean");
        let unchecked = verdict.contains("unchecked");
        let (want_clean, want_unchecked) = (want == "clean", want == "unchecked");
        let code = if want_clean || want_unchecked {
            None
        } else {
            Some(want.split([':', '/']).next().unwrap_or(want))
        };
        let code_named = code.is_none_or(|c| verdict.contains(c));
        if clean != want_clean || unchecked != want_unchecked || !code_named {
            bad.push(format!(
                "§{section}: expected `{want}`, the document says: {row}"
            ));
        }
    }
    assert!(
        bad.is_empty(),
        "corpus/CASES.md disagrees with the measured verdicts:\n{}",
        bad.join("\n")
    );
}
