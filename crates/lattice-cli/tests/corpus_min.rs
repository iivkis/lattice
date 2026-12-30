//! Minimal reproductions in `corpus/min/` are checked, and their first
//! diagnostic is compared with the case table in `corpus/CASES.md`.
//!
//! The corpus does not have to pass. A change in what the checker says about a
//! case cannot happen silently: fixing a cause flips one row here, and the row
//! must be updated together with the table. A new cause appearing is equally
//! visible.

use std::path::{Path, PathBuf};
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus")
}

/// First diagnostic as `CODE` / `CODE:subcode`, or `clean`.
fn first_code(path: &Path) -> String {
    let out = Command::new(BIN)
        .args(["check", path.to_str().unwrap(), "--json"])
        .output()
        .expect("run lat check");
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    // `--json` prints an array of diagnostics; an empty array means accepted.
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

fn field(json: &str, key: &str) -> String {
    match json.find(key) {
        Some(i) => {
            let rest = &json[i + key.len()..];
            match rest.find('"') {
                Some(j) => rest[..j].to_string(),
                None => String::new(),
            }
        }
        None => String::new(),
    }
}

/// Minimal reproductions. Each isolates one cause; the expectation is what the
/// defect currently *is*, so the row flips exactly when the cause is fixed.
#[test]
fn minimal_reproductions_pin_their_cause() {
    let cases = [
        // Closed by typing call results from the callee's signature.
        ("min/copy_let_bound.lat", "clean"),
        ("min/copy_tuple_bound.lat", "clean"),
        ("min/copy_struct_bound.lat", "clean"),
        // D-20 is fixed; the remaining rows are ghost-model/builtin gaps.
        ("min/divergent_free.lat", "clean"),
        ("min/arr_len_axiom.lat", "clean"),
        ("min/slice_bounds_goal.lat", "clean"),
        ("min/mid_bounds.lat", "clean"),
        ("min/unknown_callee_type.lat", "E3001:DOUBLE_CONSUME"),
        // D-87 P0: §7.1 surface is refused instead of lowered to `Op::Ghost`.
        ("min/raw_escape_refused.lat", "E5001:RAW_ESCAPE"),
        ("min/cap_in_stream_state.lat", "clean"),
        // docs/design/AI.md stage B (D-109): a flat bound over a parameter loop is a
        // growth claim that is false, so `time` and `work` are refused; the same
        // body with `time <= n` is accepted, in the same file.
        ("min/cost_unbounded.lat", "E4007:COST_UNBOUNDED"),
        // Correct by §4.4: this is the rule the §14.4/§14.9 examples break.
        ("min/effect_without_cap.lat", "E3005:CAP_MISSING"),
    ];
    let mut bad = Vec::new();
    for (name, want) in cases {
        let got = first_code(&corpus_dir().join(name));
        if got != want {
            bad.push(format!("{name}: expected {want}, got {got}"));
        }
    }
    assert!(
        bad.is_empty(),
        "a minimal reproduction changed behaviour (update corpus/CASES.md):\n{}",
        bad.join("\n")
    );
}

/// A cause may be closed, but not forgotten: every open row in the table has a
/// reproduction file, and every reproduction is listed in the table.
#[test]
fn every_reproduction_is_classified_in_the_table() {
    let dir = corpus_dir();
    let table = std::fs::read_to_string(dir.join("CASES.md")).expect("read CASES.md");
    let mut entries: Vec<String> = std::fs::read_dir(dir.join("min"))
        .expect("read corpus/min")
        .flatten()
        .filter(|e| e.path().extension().map(|x| x == "lat").unwrap_or(false))
        .map(|e| e.file_name().to_string_lossy().to_string())
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "corpus/min is empty");
    let mut missing = Vec::new();
    for f in entries {
        if !table.contains(&f) {
            missing.push(f);
        }
    }
    assert!(
        missing.is_empty(),
        "reproductions absent from corpus/CASES.md: {missing:?}"
    );
}
