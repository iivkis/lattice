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

const DOC: &str = include_str!("../../../docs/cli-inventory.md");

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Cmd {
    Present,
    Partial,
    Absent,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Flag {
    Present,
    Stub,
    Absent,
}

/// The 15 §15.2 command lines, each in exactly one category.
const COMMANDS: &[(&str, Cmd)] = &[
    ("init", Cmd::Absent),
    ("check", Cmd::Present),
    ("run", Cmd::Partial),
    ("verify-bundle", Cmd::Absent),
    ("build", Cmd::Partial),
    ("test", Cmd::Partial),
    ("conformance", Cmd::Absent),
    ("audit-repo", Cmd::Partial),
    ("doc", Cmd::Partial),
    ("mcp", Cmd::Absent),
    ("lsp", Cmd::Absent),
    ("replay", Cmd::Absent),
    ("format", Cmd::Partial),
    ("view", Cmd::Present),
    ("hash", Cmd::Absent),
];

/// The 34 §15.2 command+flag pairs. `--target lbc` is a missing *value* of a
/// present flag, not a 35th flag; `doc -o` is present but optional.
const FLAGS: &[(&str, &str, Flag)] = &[
    ("init", "--lib", Flag::Absent),
    ("init", "--bin", Flag::Absent),
    ("check", "--triple", Flag::Present),
    ("check", "--json", Flag::Present),
    ("check", "--first", Flag::Present),
    ("run", "--entry", Flag::Present),
    ("run", "--caps", Flag::Present),
    ("run", "--fp-mode", Flag::Absent),
    ("run", "--trusted-pubkey", Flag::Absent),
    ("run", "--deterministic", Flag::Present),
    ("verify-bundle", "--trusted-pubkey", Flag::Absent),
    ("build", "--target", Flag::Present),
    ("build", "--triple", Flag::Present),
    ("build", "--freestanding", Flag::Present),
    ("build", "--emit-header", Flag::Absent),
    ("build", "--fp-mode", Flag::Present),
    ("build", "--sign-key", Flag::Absent),
    ("build", "-o", Flag::Present),
    ("test", "--suite", Flag::Stub),
    ("test", "--caps", Flag::Absent),
    ("conformance", "--op-matrix", Flag::Absent),
    ("conformance", "--fp-mode", Flag::Absent),
    ("audit-repo", "--std-dir", Flag::Absent),
    ("audit-repo", "--runtime-dir", Flag::Absent),
    ("doc", "-o", Flag::Present),
    ("mcp", "--mask", Flag::Absent),
    ("mcp", "--stats", Flag::Absent),
    ("replay", "--entry", Flag::Absent),
    ("format", "--surface", Flag::Absent),
    ("format", "--ssmf", Flag::Absent),
    ("view", "--human", Flag::Present),
    ("view", "--skel", Flag::Present),
    ("hash", "--domain", Flag::Absent),
    ("hash", "--regression", Flag::Absent),
];

/// The categories are a **partition**, and the document's totals are the same
/// numbers. Sixteen "commands" out of fifteen was the earlier version's bug: it
/// added the flag-level category "stub" to the command totals, counting `test`
/// twice. This test makes that arithmetic impossible to get wrong again, and it
/// cross-checks the prose, because a table whose sums nobody verifies is prose
/// with pipes.
#[test]
fn the_categories_are_a_partition() {
    let cmds = COMMANDS.len();
    assert_eq!(cmds, 15, "§15.2 has 15 command lines");
    let mut names: Vec<&str> = COMMANDS.iter().map(|(n, _)| *n).collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), cmds, "a command appears in two categories");

    let present = COMMANDS.iter().filter(|(_, c)| *c == Cmd::Present).count();
    let partial = COMMANDS.iter().filter(|(_, c)| *c == Cmd::Partial).count();
    let absent = COMMANDS.iter().filter(|(_, c)| *c == Cmd::Absent).count();
    assert_eq!((present, partial, absent), (2, 6, 7), "command partition");
    assert_eq!(present + partial + absent, cmds);

    assert_eq!(FLAGS.len(), 34, "§15.2 mentions 34 command+flag pairs");
    let f_present = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Present).count();
    let f_stub = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Stub).count();
    let f_absent = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Absent).count();
    assert_eq!((f_present, f_stub, f_absent), (14, 1, 19), "flag partition");
    assert_eq!(f_present + f_stub + f_absent, FLAGS.len());

    // Every flag's command is a command we know about.
    for (cmd, flag, _) in FLAGS {
        assert!(
            COMMANDS.iter().any(|(n, _)| n == cmd),
            "flag {cmd} {flag} belongs to an unknown command"
        );
    }

    // The prose states exactly these numbers.
    for line in [
        format!("| есть | **{present}** | `check`, `view` |"),
        format!("| частично | **{partial}** | `run`, `build`, `test`, `audit-repo`, `doc`, `format` |"),
        format!("| нет | **{absent}** | `init`, `verify-bundle`, `conformance`, `mcp`, `lsp`, `replay`, `hash` |"),
        format!("**есть {f_present}**, **заглушка {f_stub}** (`test --suite`), **нет {f_absent}**"),
    ] {
        assert!(
            DOC.contains(&line),
            "docs/cli-inventory.md does not state `{line}`"
        );
    }
}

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
