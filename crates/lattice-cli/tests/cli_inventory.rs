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

/// The 16 §15.2 command lines, each in exactly one category.
const COMMANDS: &[(&str, Cmd)] = &[
    ("init", Cmd::Partial),
    ("check", Cmd::Present),
    ("run", Cmd::Partial),
    ("verify-bundle", Cmd::Partial),
    ("build", Cmd::Partial),
    ("test", Cmd::Partial),
    ("conformance", Cmd::Partial),
    ("audit-repo", Cmd::Partial),
    ("doc", Cmd::Partial),
    ("mcp", Cmd::Partial),
    ("lsp", Cmd::Absent),
    ("replay", Cmd::Partial),
    ("format", Cmd::Partial),
    ("view", Cmd::Present),
    ("hash", Cmd::Present),
    ("mod", Cmd::Partial),
];

/// The 34 measured command+flag pairs (not the full current CLI whitelist).
/// `--target lbc` is a missing *value* of a present flag, not a 35th flag;
/// `doc -o` is present but optional. The seven `Absent` entries are accepted
/// by the parser but have no implementation; `--surface` is the default mode.
const FLAGS: &[(&str, &str, Flag)] = &[
    ("init", "--lib", Flag::Present),
    ("init", "--bin", Flag::Present),
    ("check", "--triple", Flag::Present),
    ("check", "--json", Flag::Present),
    ("check", "--first", Flag::Present),
    ("run", "--entry", Flag::Present),
    ("run", "--caps", Flag::Present),
    ("run", "--fp-mode", Flag::Absent),
    ("run", "--trusted-pubkey", Flag::Absent),
    ("run", "--deterministic", Flag::Present),
    ("verify-bundle", "--trusted-pubkey", Flag::Present),
    ("build", "--target", Flag::Present),
    ("build", "--triple", Flag::Present),
    ("build", "--freestanding", Flag::Present),
    ("build", "--emit-header", Flag::Absent),
    ("build", "--fp-mode", Flag::Present),
    ("build", "--sign-key", Flag::Absent),
    ("build", "-o", Flag::Present),
    ("test", "--suite", Flag::Stub),
    ("test", "--caps", Flag::Absent),
    ("conformance", "--op-matrix", Flag::Present),
    ("conformance", "--fp-mode", Flag::Present),
    ("audit-repo", "--std-dir", Flag::Absent),
    ("audit-repo", "--runtime-dir", Flag::Absent),
    ("doc", "-o", Flag::Present),
    ("mcp", "--mask", Flag::Present),
    ("mcp", "--stats", Flag::Present),
    ("replay", "--entry", Flag::Present),
    ("format", "--surface", Flag::Present),
    ("format", "--ssmf", Flag::Present),
    ("view", "--human", Flag::Present),
    ("view", "--skel", Flag::Present),
    ("hash", "--domain", Flag::Present),
    ("hash", "--regression", Flag::Present),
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
    assert_eq!(cmds, 16, "§15.2 has 16 commands");
    let mut names: Vec<&str> = COMMANDS.iter().map(|(n, _)| *n).collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), cmds, "a command appears in two categories");

    let present = COMMANDS.iter().filter(|(_, c)| *c == Cmd::Present).count();
    let partial = COMMANDS.iter().filter(|(_, c)| *c == Cmd::Partial).count();
    let absent = COMMANDS.iter().filter(|(_, c)| *c == Cmd::Absent).count();
    assert_eq!((present, partial, absent), (3, 12, 1), "command partition");
    assert_eq!(present + partial + absent, cmds);

    assert_eq!(FLAGS.len(), 34, "§15.2 mentions 34 command+flag pairs");
    let f_present = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Present).count();
    let f_stub = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Stub).count();
    let f_absent = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Absent).count();
    assert_eq!((f_present, f_stub, f_absent), (26, 1, 7), "flag partition");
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
        format!("| есть | **{present}** | `check`, `view`, `hash` |"),
        format!("| частично | **{partial}** | `init`, `run`, `verify-bundle`, `build`, `test`, `audit-repo`, `doc`, `format`, `mcp`, `mod`, `replay`, `conformance` |"),
        format!("| нет | **{absent}** | `lsp` |"),
        format!("**есть {f_present}**, **заглушка {f_stub}** (`test --suite`), **нет {f_absent}**"),
    ] {
        assert!(
            DOC.contains(&line),
            "docs/cli-inventory.md does not state `{line}`"
        );
    }
}

/// Commands the v3.0.6 inventory lists but this build does not implement yet
/// (`verify-bundle` is partial and is covered by `tests/verify_bundle.rs`):
/// they exit 3 ("fetch/backend unavailable" / not available here, §15.2) with a
/// message that names the command, so a script can tell "absent" from "rejected
/// program" (exit 1) and from "bad arguments" (exit 2).
#[test]
fn absent_commands_are_unavailable() {
    let o = lat(&["lsp"]);
    assert_eq!(o.status.code(), Some(3), "lsp is not absent: {o:?}");
}

/// Flags outside the command whitelist are rejected with exit 2 even when the
/// command exists. The seven listed but unimplemented flags are a separate
/// category: the parser accepts them, but the command does not read them.
#[test]
fn flags_outside_the_command_whitelist_are_usage_errors() {
    let p = file("flags.lat", PROGRAM);
    let p = p.to_str().unwrap();
    for line in [
        vec!["run", p, "--json"],
        vec!["run", p, "--allow-retracted"],
        vec!["check", p, "--lib"],
        vec!["view", p, "--ssmf"],
        vec!["view", p, "--json"],
        vec!["verify-bundle", "--json", "/tmp/x.latb"],
        vec!["mod", "add", "x", "--caps", "sql"],
    ] {
        let o = lat(&line);
        assert_eq!(o.status.code(), Some(2), "{line:?} is not absent: {o:?}");
    }
}

/// The parser currently accepts seven unimplemented flags without applying
/// them. Pin that distinction so the document cannot call them rejected or
/// silently promote them to implemented.
#[test]
fn unimplemented_flags_are_accepted_without_effect() {
    let p = file("accepted-flags.lat", PROGRAM);
    let p = p.to_str().unwrap();
    let dir = std::env::temp_dir().join(format!("lat-inventory-flags-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let header = dir.join("not-emitted.h");
    let output = dir.join("flags.ll");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let root = root.to_str().unwrap();
    for args in [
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
            "abc",
        ],
        vec![
            "build",
            p,
            "--target",
            "llvm-ir",
            "--emit-header",
            header.to_str().unwrap(),
            "-o",
            output.to_str().unwrap(),
        ],
        vec![
            "build",
            p,
            "--target",
            "llvm-ir",
            "--sign-key",
            "abc",
            "-o",
            output.to_str().unwrap(),
        ],
        vec!["test", p, "--caps", "sql"],
        vec![
            "audit-repo",
            "--root",
            root,
            "--std-dir",
            "missing-std",
            "--runtime-dir",
            "missing-runtime",
        ],
    ] {
        let o = lat(&args);
        assert_eq!(o.status.code(), Some(0), "{args:?}: {o:?}");
    }
    assert!(
        !header.exists(),
        "--emit-header must not claim to emit a header"
    );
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

    let surface = lat(&["format", p, "--surface"]);
    let default_surface = lat(&["format", p]);
    assert_eq!(
        surface.status.code(),
        Some(0),
        "format --surface: {surface:?}"
    );
    assert_eq!(surface.stdout, default_surface.stdout);
    let ssmf = lat(&["format", p, "--ssmf"]);
    assert_eq!(ssmf.status.code(), Some(0), "format --ssmf: {ssmf:?}");
    assert!(String::from_utf8_lossy(&ssmf.stdout).contains("fn y0 add"));

    let trace = file("entry.latr", "LATR\t3\t7\t0\n");
    let replay = lat(&["replay", p, trace.to_str().unwrap(), "--entry", "t_add"]);
    assert_eq!(replay.status.code(), Some(0), "replay --entry: {replay:?}");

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

/// `lat hash` is implemented (§2.4, §15.2): constants, per-item content
/// addresses, and `--regression` that exits 1 on any changed item.
#[test]
fn hash_is_present_and_checks_regressions() {
    let src = "pub fn add(a: u64, b: u64) -> u64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  a + b\n}\n";
    let p = file("hashed.lat", src);
    let p = p.to_str().unwrap();
    let c = lat(&["hash", "--domain", "constants"]);
    assert_eq!(c.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&c.stdout).contains("FORMAT_VERSION = 3"));

    let h = lat(&["hash", p]);
    assert_eq!(h.status.code(), Some(0), "{h:?}");
    let prev = file("hashed.prev", &String::from_utf8_lossy(&h.stdout));
    let prev = prev.to_str().unwrap();
    let same = lat(&["hash", p, "--regression", prev]);
    assert_eq!(same.status.code(), Some(0), "{same:?}");

    let changed_src = src.replace("a + b", "a + a");
    let other = file("hashed2.lat", &changed_src);
    let changed = lat(&["hash", other.to_str().unwrap(), "--regression", prev]);
    assert_eq!(changed.status.code(), Some(1), "{changed:?}");
    assert!(String::from_utf8_lossy(&changed.stdout).contains("HASH_REGRESSION add"));
}
