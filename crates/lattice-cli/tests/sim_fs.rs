//! `std::sim::fs::Mem` — the filesystem a test writes down
//! (`docs/TESTABILITY.md` §2a, D-120).
//!
//! The question this provider exists to answer is a plain one: *what does this
//! program do when the file says 50?* Until now the honest answer was "write a
//! file on the machine that runs the test", which makes the answer depend on the
//! filesystem, the working directory and the order the tests ran in. `Mem` is a
//! table the test passes in: a provider type chosen statically by
//! `provides(fs = std::sim::fs::Mem)`, with no `&Cap[fs]` of its own, so it cannot
//! reach the real world even if it wanted to (§4.4).
//!
//! These tests pin the three things that could quietly rot: the answer itself,
//! the "no such file" arm, and the seventh rule that keeps a providing root from
//! reaching the effect around the provider trait.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn program(tag: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-simfs-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join("p.lat");
    std::fs::write(&p, src).unwrap();
    p
}

fn check(p: &Path) -> Output {
    lat(&["check", p.to_str().unwrap()])
}

/// A whole program: the imports a caller writes, then a root that names
/// `std::sim::fs::Mem` (`mem(...)` builds the table; the type is named only in
/// the clause, which is a type position).
fn page_size(clause: &str, eff: &str, body: &str) -> String {
    format!(
        "use std::sim::fs::Fs;
use std::sim::fs::file;
use std::sim::fs::mem;

pub fn main() -> u8
  {clause}
  eff({eff}) cost(time <= 64, work <= 64, mem = 0)
{{
  {body}
}}
"
    )
}

const TABLE: &str = "let m = mem(
    file(\"a.txt\", 50u64),
    file(\"b.txt\", 7u64),
    dir_or_file(),
    file(\"big.txt\", 4096u64)
  );";

/// The table with a directory in the third slot (`dir` is imported by name only
/// where a test needs it, so the common case stays three imports).
fn with_dir(src: &str) -> String {
    src.replace(
        "use std::sim::fs::mem;\n",
        "use std::sim::fs::dir;\nuse std::sim::fs::mem;\n",
    )
    .replace("dir_or_file()", "dir(\"logs\")")
}

#[test]
fn a_test_says_the_file_is_fifty_bytes_and_the_program_answers_fifty() {
    // The motivating question, end to end: the size is an input of the test, not
    // a property of the machine, and the answer is the same on every executor.
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "fs",
        &format!(
            "{TABLE}
  match m.stat(\"a.txt\") {{
    Result::Ok(s) => if s.size == 50u64 {{ 0u8 }} else {{ 1u8 }},
    _ => 2u8,
  }}"
        ),
    );
    let p = program("fifty", &with_dir(&src));
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
}

#[test]
fn the_same_program_answers_the_same_bytes_twice() {
    // Determinism is the point of a provider: two runs, one answer, and the
    // answer is written in the test rather than observed once on a machine.
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "fs",
        &format!(
            "{TABLE}
  match m.stat(\"big.txt\") {{
    Result::Ok(s) => if s.size == 4096u64 {{ 7u8 }} else {{ 1u8 }},
    _ => 2u8,
  }}"
        ),
    );
    let p = program("deterministic", &with_dir(&src));
    let first = lat(&["run", p.to_str().unwrap()]);
    let second = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(first.status.code(), Some(0), "{}", text(&first));
    let answer = String::from_utf8_lossy(&first.stdout).trim().to_string();
    // `7` is this program's way of saying "4096, as the test wrote it"; two runs
    // answer it, and neither answer is a property of the machine.
    assert_eq!(answer, "7", "{}", text(&first));
    assert_eq!(
        String::from_utf8_lossy(&second.stdout).trim(),
        answer,
        "{}",
        text(&second)
    );
}

#[test]
fn a_name_that_is_not_in_the_table_is_not_found() {
    // "The file is missing" is a test you can write, and it costs nothing: the
    // table has four entries and this name is not one of them.
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "fs",
        &format!(
            "{TABLE}
  match m.stat(\"nope.txt\") {{
    Result::Ok(_s) => 1u8,
    Result::Err(e) => match e {{
      std::sim::fs::FsErr::NotFound => 0u8,
      _ => 3u8,
    }},
    _ => 2u8,
  }}"
        ),
    );
    let p = program("missing", &with_dir(&src));
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
}

#[test]
fn a_directory_is_a_directory() {
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "fs",
        &format!(
            "{TABLE}
  match m.stat(\"logs\") {{
    Result::Ok(s) => if s.is_dir {{ 0u8 }} else {{ 1u8 }},
    _ => 2u8,
  }}"
        ),
    );
    let p = program("dir", &with_dir(&src));
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
}

#[test]
fn the_seventh_rule_still_binds_a_root_that_provides() {
    // The lift is not a licence: a call whose target declares `eff(fs)` and is
    // *not* a method of the provider trait is `PROVIDER_LEAK`, or the clause
    // would simply hand the root the real filesystem (§2a).
    let src = "use std::sim::fs::Fs;
use std::sim::fs::file;
use std::sim::fs::mem;

fn touch() -> u64
  eff(fs) cost(time <= 1, work <= 1, mem = 0)
{ 1u64 }

pub fn main() -> u8
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 64, work <= 64, mem = 0)
{
  let m = mem(file(\"a\", 1u64), file(\"b\", 2u64), file(\"c\", 3u64), file(\"d\", 4u64));
  touch();
  match m.stat(\"a\") {
Result::Ok(_s) => 0u8,
_ => 1u8,
  }
}
";
    let out = text(&check(&program("leak", src)));
    assert!(out.contains("E3005/PROVIDER_LEAK"), "{out}");
}

#[test]
fn a_provided_kind_the_root_does_not_want_is_a_dead_clause() {
    // `provides(fs = …)` with `eff()` of its own: the clause names a kind the
    // root never declared, so it buys nothing and says so.
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "",
        "let m = mem(file(\"a\", 1u64), file(\"b\", 2u64), file(\"c\", 3u64), file(\"d\", 4u64));
  match m.stat(\"a\") {
    Result::Ok(_s) => 0u8,
    _ => 1u8,
  }",
    );
    let out = text(&check(&program("unused", &src)));
    assert!(out.contains("E3005/PROVIDES_UNUSED"), "{out}");
}

#[test]
fn the_library_declares_the_kind_and_the_trait() {
    // The association is a declaration, not a spelling: nothing derives `fs`
    // from `Fs`, and nothing derives the provider type from the method name.
    let sim = std::fs::read_to_string("../../stdlib/std/sim.lat").expect("read std::sim");
    assert!(
        sim.contains("#[provider(fs)]"),
        "the fs trait carries the kind"
    );
    assert!(sim.contains("pub trait Fs"), "the trait is named");
    assert!(
        sim.contains("pub fn mem(") && sim.contains("pub struct Mem"),
        "the provider type and the constructor a program can name"
    );
}
