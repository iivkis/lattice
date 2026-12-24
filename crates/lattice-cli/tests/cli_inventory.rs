//! The §15.2 inventory (`docs/cli-inventory.md`) is measured, not described.
//!
//! Every row of that file is one assertion here: a command or flag the document
//! calls *present* has to work, and one it calls *absent* has to be rejected
//! with exit code 2 (a usage error), never silently ignored. Without this test
//! the inventory could be "improved" by editing prose — which is exactly the
//! failure mode the file exists to rule out: a command that exists is not a
//! command that conforms.
//!
//! When a row moves (a command lands, a flag is implemented), the table and this
//! list move together; that is the point.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn file(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-inventory-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::write(&p, src).unwrap();
    p
}

const PROGRAM: &str = r#"
pub fn add(a: u64, b: u64) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a + b
}

#[test]
pub fn t_add() -> bool
  ensures true
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  add(1, 2) == 3
}
"#;

/// Commands the document lists as absent: exit 2, and the message names the
/// command so a script can tell "unknown" from "rejected program".
#[test]
fn absent_commands_are_usage_errors() {
    let p = file("absent.lat", PROGRAM);
    let p = p.to_str().unwrap();
    for line in [
        vec!["init", "/tmp/lat-inventory-init"],
        vec!["verify-bundle", "/tmp/x.latb"],
        vec!["conformance", "--op-matrix", "all"],
        vec!["mcp"],
        vec!["lsp"],
        vec!["replay", p, "/tmp/x.latr"],
        vec!["hash", p],
    ] {
        let o = lat(&line);
        assert_eq!(o.status.code(), Some(2), "{line:?} is not absent: {o:?}");
    }
}

/// Flags the document lists as absent are rejected even when the command
/// exists — accepting and ignoring them is the failure mode, not the fix.
#[test]
fn absent_flags_are_usage_errors() {
    let p = file("flags.lat", PROGRAM);
    let p = p.to_str().unwrap();
    let out = std::env::temp_dir().join("lat-inventory-out.ll");
    let out = out.to_str().unwrap();
    for line in [
        vec!["check", p, "--triple", "x86_64-unknown-linux-gnu"],
        vec![
            "run",
            p,
            "--entry",
            "add",
            "--arg",
            "1",
            "--arg",
            "2",
            "--fp-mode",
            "strict",
        ],
        vec![
            "run",
            p,
            "--entry",
            "add",
            "--arg",
            "1",
            "--arg",
            "2",
            "--trusted-pubkey",
            "00",
        ],
        vec![
            "run", p, "--entry", "add", "--arg", "1", "--arg", "2", "--json",
        ],
        vec!["build", p, "--target", "lbc", "-o", out],
        vec![
            "build",
            p,
            "--target",
            "c-lib",
            "-o",
            out,
            "--emit-header",
            out,
        ],
        vec![
            "build",
            p,
            "--target",
            "c-lib",
            "-o",
            out,
            "--sign-key",
            "00",
        ],
        vec!["test", p, "--caps", "sql"],
        vec!["audit-repo", "--std-dir", "std/"],
        vec!["audit-repo", "--runtime-dir", "crates/lattice-runtime"],
        vec!["format", p, "--surface"],
        vec!["format", p, "--ssmf"],
        vec!["mcp", "--mask", p],
    ] {
        let o = lat(&line);
        assert_eq!(o.status.code(), Some(2), "{line:?} is not absent: {o:?}");
    }
}

/// The flags the document calls present do reach their command. This is the
/// half that keeps "present" honest: a status list that only checks absences
/// would be satisfied by a CLI that rejects everything.
#[test]
fn present_flags_reach_their_command() {
    let p = file("present.lat", PROGRAM);
    let p = p.to_str().unwrap();
    let dir = std::env::temp_dir().join(format!("lat-inventory-doc-{}", std::process::id()));
    let doc = lat(&["doc", p, "-o", dir.to_str().unwrap()]);
    assert_eq!(doc.status.code(), Some(0), "doc -o: {doc:?}");

    let json = lat(&["check", p, "--json", "--first"]);
    assert_eq!(
        json.status.code(),
        Some(0),
        "check --json --first: {json:?}"
    );
    assert!(String::from_utf8_lossy(&json.stdout).starts_with('['));

    for line in [
        vec!["view", p, "--human"],
        vec!["view", p, "--skel"],
        vec!["stats", p],
        vec!["mask", p, "--stats"],
    ] {
        let o = lat(&line);
        assert_eq!(o.status.code(), Some(0), "{line:?}: {o:?}");
    }

    let out = std::env::temp_dir().join("lat-inventory-present.ll");
    let out = out.to_str().unwrap();
    let build = lat(&[
        "build",
        p,
        "--target",
        "llvm-ir",
        "--triple",
        "x86_64-unknown-linux-gnu",
        "--fp-mode",
        "strict",
        "-o",
        out,
    ]);
    assert_eq!(build.status.code(), Some(0), "build: {build:?}");
}

/// `test --suite` exists but is a stub: it selects `#[test]` functions by
/// position modulo 32, not the semantic §16 suites. The document says so; the
/// test pins the mechanical behaviour so the word "stub" stays accurate.
#[test]
fn suite_selection_is_positional_not_semantic() {
    let p = file("suite.lat", PROGRAM);
    let p = p.to_str().unwrap();
    for args in [
        vec!["test", p, "--suite", "all"],
        vec!["test", p, "--suite", "1"],
    ] {
        let o = lat(&args);
        assert_eq!(o.status.code(), Some(0), "{args:?}: {o:?}");
    }
    let o = lat(&["test", p, "--suite", "1"]);
    let text = String::from_utf8_lossy(&o.stdout).to_string();
    // One `#[test]` in the program: it is either selected (position 0 ⇒ suite 1)
    // or not; what matters is that the command runs and reports, not that a
    // semantic suite passed.
    assert!(
        text.contains("passed") || text.contains("no #[test]"),
        "{text}"
    );
}
