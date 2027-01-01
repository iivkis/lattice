//! `std::sim::fs::Mem` — the filesystem a test writes down
//! (`docs/TESTABILITY.md` §2a, D-119).
//!
//! The question this provider exists to answer is a plain one: *what does this
//! program do when the file says 50?* Until now the honest answer was "write a
//! file on the machine that runs the test", which makes the answer depend on the
//! filesystem, the working directory and the order the tests ran in. `Mem` is a
//! table the test passes in: a provider type chosen statically by
//! `provides(fs = std::sim::fs::Mem)`, with no `&Cap[fs]` of its own, so it cannot
//! reach the real world even if it wanted to (§4.4). A file's content is an
//! `own Vec[u8]`, so its length *is* its size and a test can read the bytes it
//! declared.
//!
//! These tests pin what could quietly rot: the answer, the bytes, the three
//! failure arms, and the seventh rule that keeps a providing root from reaching
//! the effect around the provider trait.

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
/// `std::sim::fs::Mem`. The table is built once and given back with `drop_mem`,
/// because `Mem` owns its columns — a one-shot value, not a bag of copies.
fn page_size(clause: &str, eff: &str, body: &str, table: &str) -> String {
    format!(
        "use std::sim::fs::Fs;
use std::sim::fs::drop_mem;
use std::sim::fs::file_of;
use std::sim::fs::mem4;

pub fn main() -> u8
  {clause}
  eff({eff}) cost(time <= 64, work <= 64, mem <= 32)
{{
  let m = {table};
  let answer = {body};
  drop_mem(m);
  if answer {{ 0u8 }} else {{ 1u8 }}
}}
"
    )
}

/// Four slots: 50 bytes of `0x2a`, 7 of `0x00`, a directory, and 4096 of `0xff`.
const TABLE: &str = "mem4(
    file_of(\"a.txt\", 0x2au8, 50u64),
    file_of(\"b.txt\", 0u8, 7u64),
    dir(\"logs\"),
    file_of(\"big.txt\", 0xffu8, 4096u64)
  )";

/// The same table with the `dir` import (only the directory test needs it).
fn with_dir(src: &str) -> String {
    src.replace(
        "use std::sim::fs::file_of;\n",
        "use std::sim::fs::dir;\nuse std::sim::fs::file_of;\n",
    )
}

#[test]
fn a_test_says_the_file_is_fifty_bytes_and_the_program_answers_fifty() {
    // The motivating question, end to end: the size is an input of the test, not
    // a property of the machine, and the answer is the same on every executor.
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "fs",
        "match m.stat(\"a.txt\") {
    Result::Ok(s) => s.size == 50u64,
    _ => false,
  }",
        TABLE,
    );
    let p = program("fifty", &with_dir(&src));
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
}

#[test]
fn the_bytes_are_the_bytes_the_test_wrote() {
    // Content, not just size: the fiftieth byte of a file of `0x2a`, the first
    // byte of a file of `0xff`, and `Eof` one past the last one.
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "fs",
        "match m.read_at(\"a.txt\", 49u64) {
    Result::Ok(0x2au8) => match m.read_at(\"big.txt\", 0u64) {
      Result::Ok(0xffu8) => match m.read_at(\"a.txt\", 50u64) {
        Result::Err(std::sim::fs::FsErr::Eof) => true,
        _ => false,
      },
      _ => false,
    },
    _ => false,
  }",
        TABLE,
    );
    let p = program("bytes", &with_dir(&src));
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
}

#[test]
fn reading_a_directory_says_so_instead_of_inventing_bytes() {
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "fs",
        "match m.read_at(\"logs\", 0u64) {
    Result::Err(std::sim::fs::FsErr::IsDir) => true,
    _ => false,
  }",
        TABLE,
    );
    let p = program("isdir", &with_dir(&src));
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
        "match m.stat(\"big.txt\") {
    Result::Ok(s) => s.size == 4096u64,
    _ => false,
  }",
        TABLE,
    );
    let p = program("deterministic", &with_dir(&src));
    let first = lat(&["run", p.to_str().unwrap()]);
    let second = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(first.status.code(), Some(0), "{}", text(&first));
    assert_eq!(
        String::from_utf8_lossy(&first.stdout),
        String::from_utf8_lossy(&second.stdout),
        "{}",
        text(&second)
    );
}

#[test]
fn a_name_that_is_not_in_the_table_is_not_found() {
    // "The file is missing" is a test you can write, and it costs nothing: the
    // table has four slots and this name is not one of them.
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "fs",
        "match m.stat(\"nope.txt\") {
    Result::Err(std::sim::fs::FsErr::NotFound) => match m.read_at(\"nope.txt\", 0u64) {
      Result::Err(std::sim::fs::FsErr::NotFound) => true,
      _ => false,
    },
    _ => false,
  }",
        TABLE,
    );
    let p = program("missing", &with_dir(&src));
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
}

#[test]
fn a_root_cannot_conjure_an_effect_it_has_no_value_for() {
    // Under elaboration (§2) there is no token to lift and nothing to scan:
    // `touch` declares `eff(fs)` with no `&Cap[fs]` in scope — no value of
    // the kind reaches it, provider-instantiated or not — so the refusal
    // is the ordinary `CAP_MISSING` on `touch` itself, at its declaration.
    let src = "use std::sim::fs::Fs;
use std::sim::fs::drop_mem;
use std::sim::fs::file;
use std::sim::fs::mem4;

fn touch() -> u64
  eff(fs) cost(time <= 1, work <= 1, mem = 0)
{ 1u64 }

pub fn main() -> u8
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 64, work <= 64, mem <= 32)
{
  let m = mem4(file(\"a\", 1u64), file(\"b\", 2u64), file(\"c\", 3u64), file(\"d\", 4u64));
  touch();
  let ok = match m.stat(\"a\") {
    Result::Ok(_s) => true,
    _ => false,
  };
  drop_mem(m);
  if ok { 0u8 } else { 1u8 }
}
";
    let out = text(&check(&program("leak", src)));
    assert!(out.contains("E3005/CAP_MISSING"), "{out}");
    assert!(out.contains("no `&Cap` in scope"), "{out}");
}

#[test]
fn a_provided_kind_the_root_does_not_want_is_a_dead_clause() {
    // `provides(fs = …)` with `eff()` of its own: the clause names a kind the
    // root never declared, so it buys nothing and says so.
    let src = page_size(
        "provides(fs = std::sim::fs::Mem)",
        "",
        "match m.stat(\"a.txt\") {
    Result::Ok(_s) => true,
    _ => false,
  }",
        TABLE,
    );
    let out = text(&check(&program("unused", &with_dir(&src))));
    assert!(out.contains("E3005/PROVIDES_UNUSED"), "{out}");
}

#[test]
fn a_copy_field_of_an_entry_reads_without_spending_the_entry() {
    // D-120: `is_dir` is a plain `bool`, so reading it is a copy, not a move of
    // the entry — before the fix the read spent `e` and every later use was
    // `E3001/DOUBLE_CONSUME`, which is why this provider's own code had to look
    // at the flag through a borrowed method receiver. A `Copy` element read
    // out of a column (`m.dirs.get(0)`) reads the same way through the aggregate.
    let src = "use std::sim::fs::drop_mem;
use std::sim::fs::file;
use std::sim::fs::mem4;

pub fn main() -> i64
  eff() cost(time <= 64, work <= 64, mem <= 32)
{
  let e = file(\"a.txt\", 50u64);
  let d = e.is_dir;
  let n = e.bytes.len();
  e.free();
  let m = mem4(
    file(\"x\", 1u64),
    file(\"y\", 2u64),
    file(\"z\", 3u64),
    file(\"w\", 4u64)
  );
  let slot_dir = match m.dirs.get(0u64) {
    Option::Some(b) => b,
    Option::None => true,
  };
  drop_mem(m);
  if d { 1 } else { if n == 50u64 && !slot_dir { 0 } else { 2 } }
}
";
    let p = program("copy-field", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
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
    assert!(
        sim.contains("pub fn mem4(") && sim.contains("pub struct TmpDir"),
        "the four-entry shortcut and the scratch-name table are named too"
    );
    assert!(
        sim.contains("fn add_entry(") && sim.contains("fn fresh_name("),
        "the row supply and the name supply are methods on the tables"
    );
    assert!(
        sim.contains("fn read_at(") && sim.contains("pub bytes: own Vec[u8]"),
        "content lives in the entry, and one method reads it"
    );
}

#[test]
fn a_user_mem_does_not_shadow_the_standard_one() {
    // D-119, the bare-name mine: a user `Mem` declared in a module and
    // `std::sim::fs::Mem` share a spelling. Before qualified type keys the
    // two flattened into one table entry — the standard `Mem`'s fields
    // vanished inside its own impls (`Mem.a` unknown) and the derived
    // `Free` owns overlapped. Both types must work in one program, each
    // answering for its own fields.
    let src = "mod inner {
  #[derive(Free)]
  pub struct Mem { pub x: u64 }
}

use std::sim::fs::Fs;
use std::sim::fs::drop_mem;
use std::sim::fs::file_of;
use std::sim::fs::mem4;

fn user_size(m: own inner::Mem) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let r = m.x;
  m.free();
  r
}

pub fn main() -> u8
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 64, work <= 64, mem <= 32)
{
  let m = mem4(file_of(\"a.txt\", 0x2au8, 50u64), file_of(\"b.txt\", 0u8, 7u64), file_of(\"c.txt\", 0u8, 1u64), file_of(\"d.txt\", 0xffu8, 4096u64));
  let ok = match m.stat(\"a.txt\") {
    Result::Ok(s) => s.size == 50u64,
    _ => false,
  };
  drop_mem(m);
  let u = user_size(inner::Mem { x: 7u64 });
  if ok && u == 7u64 { 0u8 } else { 1u8 }
}
";
    let p = program("shadow", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}

#[test]
fn the_standard_mem_is_not_a_user_mem() {
    // The converse direction: the standard table is not a user `Mem`
    // either. Passing `mem(…)` where `own inner::Mem` is declared is a
    // plain type mismatch between two different types — before D-119 it
    // surfaced as an overlap error about a flattened third type.
    let src = "mod inner {
  #[derive(Free)]
  pub struct Mem { pub x: u64 }
}

use std::sim::fs::file_of;
use std::sim::fs::mem4;

fn take_user(m: own inner::Mem) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let r = m.x;
  m.free();
  r
}

pub fn main() -> i64
  eff() cost(time <= 16, work <= 16, mem <= 16)
{
  let m = mem4(file_of(\"a\", 1u8, 1u64), file_of(\"b\", 2u8, 2u64), file_of(\"c\", 3u8, 3u64), file_of(\"d\", 4u8, 4u64));
  take_user(m);
  0
}
";
    let out = text(&check(&program("wrongmem", src)));
    assert!(out.contains("E2001/TYPE_MISMATCH"), "{out}");
    assert!(!out.contains("OVERLAP"), "{out}");
}

#[test]
fn two_modules_may_each_have_a_mem() {
    // Same spelling, same fields, different modules: two types. Each
    // derives its own `Free` without overlapping the other, and a value of
    // one is not a value of the other.
    let head = "mod a {
  #[derive(Free)]
  pub struct Mem { pub x: u64 }
}
mod b {
  #[derive(Free)]
  pub struct Mem { pub x: u64 }
}

fn take_b(m: own b::Mem) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let r = m.x;
  m.free();
  r
}

pub fn main() -> i64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
";
    let ok = format!(
        "{head}  let r = take_b(b::Mem {{ x: 3u64 }});\n  if r == 3u64 {{ 0 }} else {{ 1 }}\n}}\n"
    );
    let p = program("twomems", &ok);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));

    let bad = format!("{head}  take_b(a::Mem {{ x: 3u64 }});\n  0\n}}\n");
    let out = text(&check(&program("twomemsbad", &bad)));
    assert!(out.contains("E2001/TYPE_MISMATCH"), "{out}");
    assert!(!out.contains("OVERLAP"), "{out}");
}

#[test]
fn names_beyond_the_four_slots() {
    // The table grew rows: six entries (and the directory among them),
    // built with `mem()` + `add_entry` — the way a table of a size the
    // test does not fix in advance is built — and the fifth and sixth
    // answer like the first four: stat, bytes, IsDir, while a seventh
    // name is still NotFound.
    let src = "use std::sim::fs::Fs;
use std::sim::fs::dir;
use std::sim::fs::drop_mem;
use std::sim::fs::file_of;
use std::sim::fs::mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 8192, work <= 8192, mem <= 4096)
{
  let mut m = mem();
  m.add_entry(file_of(\"a.txt\", 0x2au8, 50u64));
  m.add_entry(file_of(\"b.txt\", 0u8, 7u64));
  m.add_entry(dir(\"logs\"));
  m.add_entry(file_of(\"d.txt\", 3u8, 1u64));
  m.add_entry(file_of(\"e.txt\", 0x61u8, 3u64));
  m.add_entry(file_of(\"f.txt\", 0x62u8, 2u64));
  let s_e = match m.stat(\"e.txt\") {
    Result::Ok(s) => s.size == 3u64 && !s.is_dir,
    _ => false,
  };
  let b_f = match m.read_at(\"f.txt\", 1u64) {
    Result::Ok(b) => b == 0x62u8,
    _ => false,
  };
  let isdir = match m.read_at(\"logs\", 0u64) {
    Result::Err(std::sim::fs::FsErr::IsDir) => true,
    _ => false,
  };
  let gone = match m.stat(\"g.txt\") {
    Result::Err(std::sim::fs::FsErr::NotFound) => true,
    _ => false,
  };
  let ok = s_e && b_f && isdir && gone;
  drop_mem(m);
  if ok { 42i64 } else { -1i64 }
}
";
    let p = program("beyond-four", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "42", "{}", text(&run));
}
