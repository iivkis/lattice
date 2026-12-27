//! `lat test --cross` (D-70): every `#[test]` runs in the VM **and** natively, and
//! the two verdicts are compared.
//!
//! What these tests pin down is the *comparison*, not the build: a test that agrees
//! says so, a test that disagrees is a `E5005/DIVERGENCE` diagnostic rather than
//! silence, a failing test is still just a failing test, and a machine without a C
//! compiler reports a comparison that did not happen instead of inventing one.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn lat_with_path(args: &[&str], path: &str) -> Output {
    Command::new(BIN)
        .args(args)
        .env("PATH", path)
        .output()
        .expect("run lat")
}

fn file(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-cross-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::write(&p, src).unwrap();
    p
}

fn stdout(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn a_passing_test_is_cross_checked() {
    let p = file(
        "agree.lat",
        "#[test]\npub fn adds() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 2u64\n}\n\n#[test]\npub fn units() -> bool\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  true\n}\n",
    );
    let out = lat(&["test", p.to_str().unwrap(), "--cross"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("ok      adds (vm == native)"),
        "a passing test must show that both executors agreed: {text}"
    );
}

/// A test that answers `false` in the VM answers `false` natively too. That is
/// agreement about a failure, not a divergence, and the two must not be confused:
/// otherwise every red test would also look like a broken executor.
#[test]
fn a_failing_test_is_not_a_divergence() {
    let p = file(
        "fails.lat",
        "#[test]\npub fn wrong() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 3u64\n}\n",
    );
    let out = lat(&["test", p.to_str().unwrap(), "--cross"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("FAILED  wrong"), "{text}");
    assert!(
        !text.contains("DIVERGED"),
        "an ordinary failing test is not a divergence: {text}"
    );
}

/// The real thing: a program the checker accepts, where the executors genuinely
/// disagree. `D-67`'s stale view over a freed owner reads as `2` in the VM (bytes
/// are copied) and aborts natively (the block is gone) — so one test, two answers.
#[test]
fn a_divergence_is_a_diagnostic() {
    let p = file(
        "diverges.lat",
        "#[test]\npub fn stale_view() -> bool\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  let mut s: own String = String::new();\n  s.push_str(\"ab\");\n  let text = s.as_str();\n  s.free();\n  text.len() == 2u64\n}\n",
    );
    let out = lat(&["test", p.to_str().unwrap(), "--cross"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("DIVERGED stale_view"), "{text}");
    assert!(
        text.contains("VM saw bool true") && text.contains("native saw"),
        "the diagnosis must say what each executor saw: {text}"
    );

    let json = lat(&["test", p.to_str().unwrap(), "--cross", "--json"]);
    let out = stdout(&json);
    assert_eq!(json.status.code(), Some(1), "{out}");
    assert!(out.contains("\"code\":\"E5005\""), "{out}");
    assert!(out.contains("diverges"), "{out}");
    assert!(out.contains("\"failed\":1"), "{out}");
}

#[test]
fn cross_outside_a_test_source_is_a_usage_error() {
    let out = lat(&["test", "--suite", "all", "--cross"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(2), "{text}");
    assert!(text.contains("`--cross` needs a source file"), "{text}");
}

/// No C compiler means no second executor. The VM verdict still stands, and the
/// missing comparison is reported — a claim of verification would be a lie.
#[test]
fn no_c_compiler_is_not_a_failure() {
    let p = file(
        "no-clang.lat",
        "#[test]\npub fn adds() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 2u64\n}\n",
    );
    let dir = std::env::temp_dir().join(format!("lat-cross-empty-path-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let out = lat_with_path(
        &["test", p.to_str().unwrap(), "--cross"],
        dir.to_str().unwrap(),
    );
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("cross: skipped: no C compiler on PATH"),
        "{text}"
    );
    assert!(text.contains("ok      adds"), "{text}");
}
