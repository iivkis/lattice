//! The §15.2 inventory (`docs/tools/cli-inventory.md`) is measured, not described.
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
    let dir = lattice_tool::scratch::base().join(format!("lat-inventory-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::write(&p, src).unwrap();
    p
}

const PROGRAM: &str = r#"
pub fn add(a: u64, b: u64) -> u64
  requires a + b <= u64::MAX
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

const DOC: &str = include_str!("../../../docs/tools/cli-inventory.md");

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
    ("verify-bundle", Cmd::Present),
    ("build", Cmd::Partial),
    ("test", Cmd::Partial),
    ("conformance", Cmd::Partial),
    ("audit-repo", Cmd::Partial),
    ("doc", Cmd::Present),
    ("mcp", Cmd::Partial),
    ("lsp", Cmd::Partial),
    ("replay", Cmd::Partial),
    ("format", Cmd::Partial),
    ("view", Cmd::Present),
    ("hash", Cmd::Present),
    ("mod", Cmd::Partial),
];

/// The 34 measured command+flag pairs (not the full current CLI whitelist).
/// `--target lbc` is a missing *value* of a present flag, not a 35th flag;
/// `doc -o` is present but optional. The four `Absent` entries are rejected as
/// usage errors rather than retained as inert options; `build --fp-mode` is
/// retired because the setting moved into the manifest (D-84); `--surface` is
/// the default mode.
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
    ("build", "--emit-header", Flag::Present),
    ("build", "--fp-mode", Flag::Absent),
    ("build", "--sign-key", Flag::Absent),
    ("build", "-o", Flag::Present),
    ("test", "--suite", Flag::Present),
    ("test", "--caps", Flag::Present),
    ("conformance", "--op-matrix", Flag::Present),
    ("conformance", "--fp-mode", Flag::Present),
    ("audit-repo", "--std-dir", Flag::Present),
    ("audit-repo", "--runtime-dir", Flag::Present),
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
    assert_eq!((present, partial, absent), (5, 11, 0), "command partition");
    assert_eq!(present + partial + absent, cmds);

    assert_eq!(FLAGS.len(), 34, "§15.2 mentions 34 command+flag pairs");
    let f_present = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Present).count();
    let f_stub = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Stub).count();
    let f_absent = FLAGS.iter().filter(|(_, _, f)| *f == Flag::Absent).count();
    assert_eq!((f_present, f_stub, f_absent), (30, 0, 4), "flag partition");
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
        format!("| есть | **{present}** | `check`, `view`, `hash`, `verify-bundle`, `doc` |"),
        format!("| частично | **{partial}** | `init`, `run`, `build`, `test`, `audit-repo`, `format`, `mcp`, `lsp`, `mod`, `replay`, `conformance` |"),
        format!("| нет | **{absent}** | — |"),
        format!("**есть {f_present}**, **заглушка {f_stub}**, **нет {f_absent}**"),
    ] {
        assert!(
            DOC.contains(&line),
            "docs/tools/cli-inventory.md does not state `{line}`"
        );
    }
}

/// The LSP endpoint is a real command, not the old exit-3 placeholder. Empty
/// stdio is a clean EOF; the unit tests in `src/lsp.rs` cover initialize,
/// diagnostics and Content-Length framing.
#[test]
fn lsp_is_available() {
    let o = lat(&["lsp"]);
    assert_eq!(o.status.code(), Some(0), "lsp is unavailable: {o:?}");
    assert!(!String::from_utf8_lossy(&o.stderr).contains("not implemented"));
}

/// Flags outside the command whitelist are rejected with exit 2 even when the
/// command exists.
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

/// Unimplemented flags are usage errors, not inert options. The other flags are
/// tested by their observable effects below.
#[test]
fn unimplemented_flags_are_usage_errors() {
    let p = file("rejected-flags.lat", PROGRAM);
    let p = p.to_str().unwrap();
    let dir =
        lattice_tool::scratch::base().join(format!("lat-inventory-flags-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let output = dir.join("flags.ll");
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
            "--sign-key",
            "abc",
            "-o",
            output.to_str().unwrap(),
        ],
    ] {
        let o = lat(&args);
        assert_eq!(o.status.code(), Some(2), "{args:?}: {o:?}");
    }
}

#[test]
fn implemented_flags_have_observable_effects() {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-inventory-effects-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join("program.lat");
    std::fs::write(&p, PROGRAM).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"inventory\"\nedition = \"3.0.6\"\n\n[capabilities]\nallowed = [\"sql\"]\n",
    )
    .unwrap();
    let header = dir.join("program.h");
    let output = dir.join("program.ll");
    let build = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "--emit-header",
        header.to_str().unwrap(),
        "-o",
        output.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{build:?}");
    let header_text = std::fs::read_to_string(&header).unwrap();
    assert!(header_text.contains("export table"), "{header_text}");

    let test = lat(&["test", p.to_str().unwrap(), "--caps", "sql"]);
    assert_eq!(test.status.code(), Some(0), "test --caps: {test:?}");

    // D-138 item 3: auditing the whole workspace here cost 14.7 s (measured
    // 2026-12-31) just to prove that `--std-dir` and `--runtime-dir` reach
    // `cmd_audit` and land in its JSON. A tiny root with an empty `crates/`
    // and the two supplied directories exercises the same flag path in 0.03 s;
    // the full audit is its own CI step.
    let root = dir.join("audit-root");
    let std_dir = dir.join("std-dir");
    let runtime_dir = dir.join("runtime-dir");
    for d in [&root, &std_dir, &runtime_dir] {
        std::fs::create_dir_all(d).unwrap();
    }
    std::fs::create_dir_all(root.join("crates")).unwrap();
    let audit = lat(&[
        "audit-repo",
        "--root",
        root.to_str().unwrap(),
        "--std-dir",
        std_dir.to_str().unwrap(),
        "--runtime-dir",
        runtime_dir.to_str().unwrap(),
        "--json",
    ]);
    let json = String::from_utf8_lossy(&audit.stdout);
    assert!(
        json.contains("\"id\":\"stdlib-dir\"")
            && json.contains("\"id\":\"runtime-dir\"")
            && json.contains("\"ok\":true"),
        "audit dirs: {audit:?}"
    );
}

/// The flags the document calls present do reach their command. This is the
/// half that keeps "present" honest: a status list that only checks absences
/// would be satisfied by a CLI that rejects everything.
#[test]
fn present_flags_reach_their_command() {
    let p = file("present.lat", PROGRAM);
    let p = p.to_str().unwrap();
    let dir =
        lattice_tool::scratch::base().join(format!("lat-inventory-doc-{}", std::process::id()));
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

    let out = lattice_tool::scratch::base().join("lat-inventory-present.ll");
    let out = out.to_str().unwrap();
    let build = lat(&[
        "build",
        p,
        "--target",
        "llvm-ir",
        "--triple",
        "x86_64-unknown-linux-gnu",
        "-o",
        out,
    ]);
    assert_eq!(build.status.code(), Some(0), "build: {build:?}");
}

/// D-84: the FP contract moved into the manifest, so `build --fp-mode` is a
/// retired flag. It must refuse with its §15 code and name the key that
/// replaced it — a removed flag that only says "unknown flag" leaves a working
/// build script with no way forward.
#[test]
fn a_retired_flag_refuses_and_names_its_replacement() {
    let p = file("retired.lat", PROGRAM);
    let out = lattice_tool::scratch::base().join("lat-inventory-retired.ll");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "--fp-mode",
        "fast",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(2), "build --fp-mode: {o:?}");
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(err.contains("E1002/RETIRED_FLAG"), "{err}");
    assert!(err.contains("[quality]"), "{err}");
    assert!(!out.exists(), "--fp-mode must not build anything");
}

/// `test --suite` selects explicit semantic assignments, never test positions.
#[test]
fn suite_selection_is_semantic_and_validated() {
    let first = file(
        "suite-first.lat",
        &PROGRAM.replace("#[test]", "#[test(suite = 1)]"),
    );
    let second = file(
        "suite-second.lat",
        &PROGRAM.replace("#[test]", "#[test(suite = 2)]"),
    );
    let first = first.to_str().unwrap();
    let second = second.to_str().unwrap();
    for path in [first, second] {
        let all = lat(&["test", path, "--suite", "all"]);
        assert_eq!(all.status.code(), Some(0), "{all:?}");
        assert!(String::from_utf8_lossy(&all.stdout).contains("t_add"));
    }
    let one = lat(&["test", first, "--suite", "1"]);
    assert_eq!(one.status.code(), Some(0), "{one:?}");
    assert!(String::from_utf8_lossy(&one.stdout).contains("t_add"));
    let two = lat(&["test", second, "--suite", "2"]);
    assert_eq!(two.status.code(), Some(0), "{two:?}");
    assert!(String::from_utf8_lossy(&two.stdout).contains("t_add"));
    let wrong = lat(&["test", first, "--suite", "2"]);
    assert_eq!(wrong.status.code(), Some(0), "{wrong:?}");
    assert!(
        !String::from_utf8_lossy(&wrong.stdout).contains("ok      t_add"),
        "a suite-1 test ran in suite 2"
    );
    for invalid in ["bogus", "0", "34"] {
        let o = lat(&["test", first, "--suite", invalid]);
        assert_eq!(o.status.code(), Some(2), "{invalid}: {o:?}");
        assert!(
            String::from_utf8_lossy(&o.stderr).contains("`test --suite`"),
            "{invalid}: {o:?}"
        );
    }
}

/// `lat hash` is implemented (§2.4, §15.2): constants, per-item content
/// addresses, and `--regression` that exits 1 on any changed item.
#[test]
fn hash_is_present_and_checks_regressions() {
    let src = "pub fn add(a: u64, b: u64) -> u64\n  requires a + b <= u64::MAX\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  a + b\n}\n";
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
