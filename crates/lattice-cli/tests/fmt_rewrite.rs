//! `lat format --derived` / `--contracts`: the semantic modes of `lat fmt`
//! (`docs/design/TYPES.md` §3 C–E, `DEVIATIONS.md` D-118).
//!
//! The claim these tests pin is not "the text changed" — it is that the text
//! changed **and the program did not**: the SSMF of the rewritten file is
//! byte-identical to the SSMF of the original, `lat check` is clean on both, and
//! the program prints the same answer. A formatter that can turn a correct
//! program into a different one is not a formatter.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

const PROGRAM: &str = r#"/// Doubling, written as a contract: `derived;` is the body the contract defines.
pub fn doubled(x: u64) -> ret: u64
  requires x <= 1000u64
  ensures ret == x + x
  eff() cost(time <= 1, work <= 1, mem = 0)
{
  x + x
}

/// A function whose clauses are written as the literal `true`: `--contracts`
/// drops them, because the absence already means `true`.
pub fn id_u64(v: u64) -> u64
  requires true
  ensures true
  eff() cost(time <= 1, work <= 1, mem = 0)
{
  v
}

/// A contract that only *constrains* the result: it is not a body, so the body
/// stays written.
pub fn at_least(x: u64) -> ret: u64
  requires true && x <= 1000u64
  ensures ret >= x
  eff() cost(time <= 1, work <= 1, mem = 0)
{
  x
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 8)
{
  let a = doubled(21u64);
  let b = id_u64(1u64);
  let c = at_least(0u64);
  (a + b + c) as i64
}
"#;

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-fmt-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

/// A directory of its own: a manifest in it applies to the files in it
/// (`lat` reads `lat.toml` next to the program), so two tests may not share one.
fn dir(name: &str) -> PathBuf {
    let d = lattice_tool::scratch::base().join(format!("lat-fmt-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// The same file, in a package whose `[quality] profile = "standard"`.
///
/// `E7014` is POLICY, and `standard` enables only `E7001`–`E7003`/`E7005`, so the
/// file that is *not yet* in normal form still has a Core — which is the thing
/// the rewrite has to preserve. Under `strict` the file is rejected and there is
/// no Core to compare with.
fn policy_off(d: &Path, name: &str, src: &str) -> PathBuf {
    std::fs::write(
        d.join("lat.toml"),
        "[package]\nname = \"fmt\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\n\
         [quality]\nprofile = \"standard\"\n",
    )
    .unwrap();
    let p = d.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

/// The same program in a directory with no manifest: the defaults, i.e. `strict`.
fn policy_on(name: &str, src: &str) -> PathBuf {
    let d = dir(name);
    let p = d.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn ssmf(p: &Path) -> String {
    let o = lat(&["view", "--core", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn run(p: &Path) -> String {
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    String::from_utf8_lossy(&o.stdout).to_string()
}

/// The rewrite writes the body as the contract defines it, and the program is
/// the same program: same SSMF, same diagnostics, same answer.
#[test]
fn the_derived_body_and_the_written_one_are_the_same_program() {
    let p = scratch("same_program", PROGRAM);
    let before_core = ssmf(&p);
    let before_out = run(&p);
    // `--check` says what it would do and touches nothing.
    let check = lat(&[
        "format",
        "--derived",
        "--contracts",
        "--check",
        p.to_str().unwrap(),
    ]);
    assert_eq!(check.status.code(), Some(1), "{}", text(&check));
    assert_eq!(std::fs::read_to_string(&p).unwrap(), PROGRAM);
    assert!(
        text(&check).contains("derived `doubled`"),
        "{}",
        text(&check)
    );
    // `--write` applies it.
    let w = lat(&[
        "format",
        "--derived",
        "--contracts",
        "--write",
        p.to_str().unwrap(),
    ]);
    assert_eq!(w.status.code(), Some(0), "{}", text(&w));
    let after = std::fs::read_to_string(&p).unwrap();
    assert!(after.contains("\nderived;\n"), "{after}");
    assert!(
        after.contains("pub fn id_u64(v: u64) -> u64\n  eff()"),
        "{after}"
    );
    assert!(!after.contains("requires true"), "{after}");
    assert!(!after.contains("ensures true"), "{after}");
    // The trivial conjunct inside a kept clause is dropped too, and the
    // SSMF equality asserted below pins that this changes nothing.
    assert!(after.contains("requires x <= 1000u64\n"), "{after}");
    assert!(!after.contains("true &&"), "{after}");
    // The constraining contract kept its body.
    assert!(
        after.contains("ensures ret >= x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}"),
        "{after}"
    );
    // The program did not change.
    assert_eq!(ssmf(&p), before_core, "the SSMF changed: {after}");
    // Under `strict` — the defaults, no manifest — the rewritten file is a
    // program again: the gate that rejected the spelling accepts the name.
    let strict = policy_on("types_strict", &after);
    let check_after = lat(&["check", strict.to_str().unwrap()]);
    assert_eq!(check_after.status.code(), Some(0), "{}", text(&check_after));
    assert_eq!(run(&p), before_out);
}

/// Running it twice is running it once: the second pass has nothing to say.
#[test]
fn the_rewrite_is_idempotent() {
    let p = scratch("idempotent", PROGRAM);
    let first = lat(&[
        "format",
        "--derived",
        "--contracts",
        "--write",
        p.to_str().unwrap(),
    ]);
    assert_eq!(first.status.code(), Some(0), "{}", text(&first));
    let once = std::fs::read_to_string(&p).unwrap();
    let second = lat(&[
        "format",
        "--derived",
        "--contracts",
        "--check",
        p.to_str().unwrap(),
    ]);
    assert_eq!(second.status.code(), Some(0), "{}", text(&second));
    assert_eq!(std::fs::read_to_string(&p).unwrap(), once);
}

/// A file that does not parse is not rewritten — a formatter may not edit what
/// it cannot read, and it says so instead of silently doing nothing.
#[test]
fn a_file_that_does_not_parse_is_refused_not_edited() {
    let broken = "pub fn broken( -> u64 { 1 }\n";
    let p = scratch("broken", broken);
    let w = lat(&[
        "format",
        "--derived",
        "--contracts",
        "--write",
        p.to_str().unwrap(),
    ]);
    assert_eq!(w.status.code(), Some(0), "{}", text(&w));
    assert_eq!(std::fs::read_to_string(&p).unwrap(), broken);
    let c = lat(&[
        "format",
        "--derived",
        "--contracts",
        "--check",
        p.to_str().unwrap(),
    ]);
    let out = text(&c);
    assert!(out.contains("not rewritten"), "{out}");
}

/// The plain formatter is untouched by the semantic modes: without the flags,
/// `lat format` is still the token-stream canonicaliser.
#[test]
fn the_default_mode_is_still_the_whitespace_canonicaliser() {
    let messy = "pub fn main( cap : &Cap[stdio] )->i64 eff(stdio) cost(time <= 2, work <= 2, mem = 0){ 0 }\n";
    let p = scratch("plain", messy);
    let f = lat(&["format", p.to_str().unwrap()]);
    assert_eq!(f.status.code(), Some(0), "{}", text(&f));
    let once = String::from_utf8_lossy(&f.stdout).to_string();
    assert_ne!(once, messy);
    assert!(!once.contains("requires true"), "{once}");
}

/// The type normal form, accepted: two fields spelled the same composite type
/// become one name, and the program is the same program — same SSMF, `lat check`
/// clean, same answer (`docs/design/TYPES.md` §3 C item 2).
#[test]
fn a_repeated_type_becomes_one_name_and_the_program_is_unchanged() {
    const TYPES: &str = r#"/// Two fields that spell the same composite type.
pub struct Pair {
  a: Result[(), FmtErr],
  b: Result[(), FmtErr],
}

pub enum FmtErr { OutOfMemory, InvalidValue }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 2, work <= 2, mem <= 8)
{
  0
}
"#;
    let d = dir("types");
    let p = policy_off(&d, "types", TYPES);
    let before_core = ssmf(&p);
    let check = lat(&["format", "--types", "--check", p.to_str().unwrap()]);
    assert_eq!(check.status.code(), Some(1), "{}", text(&check));
    assert_eq!(std::fs::read_to_string(&p).unwrap(), TYPES);
    assert!(
        text(&check).contains("alias `ResultFmtErr`"),
        "{}",
        text(&check)
    );
    let w = lat(&["format", "--types", "--write", p.to_str().unwrap()]);
    assert_eq!(w.status.code(), Some(0), "{}", text(&w));
    let after = std::fs::read_to_string(&p).unwrap();
    assert!(
        after.starts_with("pub type ResultFmtErr = Result[(), FmtErr];\n"),
        "{after}"
    );
    assert!(
        after.contains("  a: ResultFmtErr,\n  b: ResultFmtErr,\n"),
        "{after}"
    );
    assert_eq!(ssmf(&p), before_core, "the SSMF changed: {after}");
    // Under `strict` — the defaults, no manifest — the rewritten file is a
    // program again: the gate that rejected the spelling accepts the name.
    let strict = policy_on("types_strict", &after);
    let check_after = lat(&["check", strict.to_str().unwrap()]);
    assert_eq!(check_after.status.code(), Some(0), "{}", text(&check_after));
    // Idempotent: the second pass has nothing to do.
    let again = lat(&["format", "--types", "--check", p.to_str().unwrap()]);
    assert_eq!(again.status.code(), Some(0), "{}", text(&again));
    assert_eq!(std::fs::read_to_string(&p).unwrap(), after);
}

/// Naming an **enum** type is the case the checker used to refuse: a `match` by
/// the old name could not see the variants. With the alias expanded before the
/// type table (`lattice-expand::alias`), the named program and the spelled one
/// are one program — otherwise the formatter would have no right to write it
/// (`docs/design/TYPES.md` §3 C item 2).
#[test]
fn a_named_enum_type_still_matches_and_is_the_same_program() {
    const MATCHED: &str = r#"/// Two functions returning the same composite type, and a `match` on it.
pub fn maybe(x: u64) -> Option[u64]
  eff() cost(time <= 1, work <= 1, mem = 0)
{
  Some(x)
}

pub fn nothing(x: u64) -> Option[u64]
  eff() cost(time <= 1, work <= 1, mem = 0)
{
  None
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  match maybe(1u64) {
    Some(v) => v as i64,
    None => 0,
  }
}
"#;
    let d = dir("types_enum");
    let p = policy_off(&d, "types_enum", MATCHED);
    let before_core = ssmf(&p);
    let before_out = run(&p);
    let w = lat(&["format", "--types", "--write", p.to_str().unwrap()]);
    assert_eq!(w.status.code(), Some(0), "{}", text(&w));
    let after = std::fs::read_to_string(&p).unwrap();
    assert!(
        after.starts_with("pub type OptionU64 = Option[u64];\n"),
        "{after}"
    );
    assert!(after.contains("-> OptionU64\n"), "{after}");
    assert_eq!(ssmf(&p), before_core, "the SSMF changed: {after}");
    assert_eq!(run(&p), before_out);
    let strict = policy_on("types_enum_strict", &after);
    let check = lat(&["check", strict.to_str().unwrap()]);
    assert_eq!(check.status.code(), Some(0), "{}", text(&check));
    let again = lat(&["format", "--types", "--check", p.to_str().unwrap()]);
    assert_eq!(again.status.code(), Some(0), "{}", text(&again));
}

/// `--sizes` writes plain numbers with a scale suffix (`1000` → `1K`,
/// `1048576` → `1MiB`) and nothing else changes: same SSMF, same answer, and
/// a second run has nothing to say (`docs/design/COST-AUTO.md` §5).
#[test]
fn the_sizes_mode_writes_suffixes_and_keeps_the_program() {
    const SRC: &str = "pub fn main(cap: &Cap[stdio]) -> i64\n  eff(stdio) cost(time <= 64, work <= 64, mem <= 8)\n{\n  let a = 1000 + 1048576;\n  a as i64\n}\n";
    let p = scratch("sizes", SRC);
    let before_core = ssmf(&p);
    let before_out = run(&p);
    // Not canonical under `--sizes` yet.
    let check = lat(&["format", "--sizes", "--check", p.to_str().unwrap()]);
    assert_eq!(check.status.code(), Some(1), "{}", text(&check));
    let w = lat(&["format", "--sizes", "--write", p.to_str().unwrap()]);
    assert_eq!(w.status.code(), Some(0), "{}", text(&w));
    let after = std::fs::read_to_string(&p).unwrap();
    assert!(after.contains("1K + 1MiB"), "{after}");
    assert_eq!(ssmf(&p), before_core, "the SSMF changed: {after}");
    assert_eq!(run(&p), before_out);
    // Idempotent: the suffixed spelling is the canonical one.
    let again = lat(&["format", "--sizes", "--check", p.to_str().unwrap()]);
    assert_eq!(again.status.code(), Some(0), "{}", text(&again));
}
