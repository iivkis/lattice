//! `lat test --backend vm|native|both` (D-70).
//!
//! Two executors are the default, and the two single-executor modes are an explicit
//! request rather than a silent degradation. What these tests pin down is that each
//! mode really uses the executor it names — the discriminating program is a genuine
//! VM/native divergence (D-67), so "vm" and "native" cannot both be the same code
//! path — plus the cases where a comparison could not happen: that must be reported,
//! never turned into a silent pass.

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
    let dir = std::env::temp_dir().join(format!("lat-backend-test-{}", std::process::id()));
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

const AGREEING: &str = "#[test]\npub fn adds() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 2u64\n}\n\n#[test]\npub fn units() -> bool\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  true\n}\n";

/// `D-67`'s stale view: the VM copies the bytes and answers `2`, the native build
/// reads a freed block and dies. One test, two honest answers — which is why it is
/// the fixture for "which executor actually ran".
const DIVERGING: &str = "#[test]\npub fn stale_view() -> bool\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  let mut s: own String = String::new();\n  s.push_str(\"ab\");\n  let text = s.as_str();\n  s.free();\n  text.len() == 2u64\n}\n";

#[test]
fn both_executors_run_by_default() {
    let p = file("default.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap()]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("ok      adds (vm == native)"),
        "the default is both executors: {text}"
    );
    assert!(text.contains("backend both"), "{text}");
}

#[test]
fn backend_vm_runs_the_vm_only() {
    let p = file("vm-only.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "vm"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("ok      adds (vm)"), "{text}");
    assert!(
        !text.contains("native"),
        "no native work was asked for: {text}"
    );
}

#[test]
fn backend_native_runs_the_native_side_only() {
    let p = file("native-only.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "native"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("ok      adds (native, exit 0)"), "{text}");
    assert!(
        !text.contains("(vm)"),
        "the VM was not asked to run: {text}"
    );
}

/// The three modes are three different answers about the same program, and each one
/// is the answer its executor actually produced.
#[test]
fn each_backend_is_really_used() {
    let p = file("diverges.lat", DIVERGING);
    let path = p.to_str().unwrap();

    let vm = lat(&["test", path, "--backend", "vm"]);
    let text = stdout(&vm);
    assert_eq!(vm.status.code(), Some(0), "{text}");
    assert!(text.contains("ok      stale_view (vm)"), "{text}");

    let native = lat(&["test", path, "--backend", "native"]);
    let text = stdout(&native);
    assert_eq!(native.status.code(), Some(1), "{text}");
    assert!(text.contains("FAILED  stale_view"), "{text}");

    let both = lat(&["test", path]);
    let text = stdout(&both);
    assert_eq!(both.status.code(), Some(1), "{text}");
    assert!(text.contains("DIVERGED stale_view"), "{text}");
    assert!(
        text.contains("VM saw bool true") && text.contains("native saw"),
        "the diagnosis must say what each executor saw: {text}"
    );
}

/// A divergence is not a failing test: the JSON keeps them apart by code, and says
/// which executors produced the verdicts.
#[test]
fn a_divergence_is_a_diagnostic() {
    let p = file("diverges-json.lat", DIVERGING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "both", "--json"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("\"code\":\"E5005\""), "{text}");
    assert!(text.contains("\"backend\":\"both\""), "{text}");
    assert!(text.contains("diverges"), "{text}");
    assert!(text.contains("\"failed\":1"), "{text}");
}

/// A test that answers `false` in both executors is an ordinary failure, not a
/// divergence — otherwise every red test would also look like a broken executor.
#[test]
fn a_failing_test_is_not_a_divergence() {
    let p = file(
        "fails.lat",
        "#[test]\npub fn wrong() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 3u64\n}\n",
    );
    let out = lat(&["test", p.to_str().unwrap()]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("FAILED  wrong"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

#[test]
fn an_unknown_backend_is_a_usage_error() {
    let p = file("bad-backend.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "wasm"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(2), "{text}");
    assert!(
        text.contains("`--backend wasm`: expected `vm`, `native` or `both`"),
        "{text}"
    );
}

#[test]
fn backend_outside_a_test_source_is_a_usage_error() {
    let out = lat(&["test", "--suite", "all", "--backend", "vm"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(2), "{text}");
    assert!(text.contains("`--backend` needs a source file"), "{text}");
}

/// No C compiler means no second executor. The VM verdict still stands, and the
/// missing comparison is reported — claiming verification would be a lie.
#[test]
fn no_c_compiler_is_not_a_failure() {
    let p = file("no-clang.lat", AGREEING);
    let dir = std::env::temp_dir().join(format!("lat-backend-empty-path-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let out = lat_with_path(&["test", p.to_str().unwrap()], dir.to_str().unwrap());
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("native: skipped: no C compiler on PATH"),
        "{text}"
    );
    assert!(text.contains("ok      adds"), "{text}");
}

/// … but `--backend native` asked for precisely what is missing, so that is a
/// rejection: answering with the VM would be answering a different question.
#[test]
fn native_without_a_compiler_is_a_rejection() {
    let p = file("no-clang-native.lat", AGREEING);
    let dir = std::env::temp_dir().join(format!("lat-backend-empty-path2-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let out = lat_with_path(
        &["test", p.to_str().unwrap(), "--backend", "native"],
        dir.to_str().unwrap(),
    );
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("native execution is not available"), "{text}");
}
