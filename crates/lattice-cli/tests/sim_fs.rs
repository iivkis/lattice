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
/// because `Mem` owns four vectors — a one-shot value, not a bag of copies.
fn page_size(clause: &str, eff: &str, body: &str, table: &str) -> String {
    format!(
        "use std::sim::fs::Fs;
use std::sim::fs::drop_mem;
use std::sim::fs::file_of;
use std::sim::fs::mem;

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
const TABLE: &str = "mem(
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
fn the_seventh_rule_still_binds_a_root_that_provides() {
    // The lift is not a licence: a call whose target declares `eff(fs)` and is
    // *not* a method of the provider trait is `PROVIDER_LEAK`, or the clause
    // would simply hand the root the real filesystem (§2a).
    let src = "use std::sim::fs::Fs;
use std::sim::fs::drop_mem;
use std::sim::fs::file;
use std::sim::fs::mem;

fn touch() -> u64
  eff(fs) cost(time <= 1, work <= 1, mem = 0)
{ 1u64 }

pub fn main() -> u8
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 64, work <= 64, mem <= 32)
{
  let m = mem(file(\"a\", 1u64), file(\"b\", 2u64), file(\"c\", 3u64), file(\"d\", 4u64));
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
    assert!(out.contains("E3005/PROVIDER_LEAK"), "{out}");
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
    // at the flag through a borrowed method receiver. The nested form
    // (`m.a.is_dir`) reads the same way through two owning aggregates.
    let src = "use std::sim::fs::drop_mem;
use std::sim::fs::file;
use std::sim::fs::mem;

pub fn main() -> i64
  eff() cost(time <= 64, work <= 64, mem <= 32)
{
  let e = file(\"a.txt\", 50u64);
  let d = e.is_dir;
  let n = e.bytes.len();
  e.free();
  let m = mem(
    file(\"x\", 1u64),
    file(\"y\", 2u64),
    file(\"z\", 3u64),
    file(\"w\", 4u64)
  );
  let slot_dir = m.a.is_dir;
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
use std::sim::fs::mem;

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
  let m = mem(file_of(\"a.txt\", 0x2au8, 50u64), file_of(\"b.txt\", 0u8, 7u64), file_of(\"c.txt\", 0u8, 1u64), file_of(\"d.txt\", 0xffu8, 4096u64));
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
use std::sim::fs::mem;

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
  let m = mem(file_of(\"a\", 1u8, 1u64), file_of(\"b\", 2u8, 2u64), file_of(\"c\", 3u8, 3u64), file_of(\"d\", 4u8, 4u64));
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
fn write_replaces_the_bytes_and_the_size_follows() {
    // `write` is the other half of the table: the bytes a test wrote are not
    // only the bytes the program reads, they are the bytes it can replace —
    // a program under test that creates its own output file needs somewhere
    // for the output to go that the test can then read back.
    let src = r#"use std::sim::fs::Fs;
use std::sim::fs::drop_mem;
use std::sim::fs::file;
use std::sim::fs::mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut m = mem(
    file("a.txt", 3u64),
    file("b.txt", 0u64),
    file("c.txt", 0u64),
    file("d.txt", 0u64)
  );
  let mut data: own Vec[u8] = Vec::new();
  data.push(1u8);
  data.push(2u8);
  let written = match m.write("a.txt", &data) {
    Result::Ok(n) => n,
    Result::Err(_) => 0u64,
  };
  let size = match m.stat("a.txt") {
    Result::Ok(s) => s.size,
    Result::Err(_) => 0u64,
  };
  let byte = match m.read_at("a.txt", 1u64) {
    Result::Ok(x) => x,
    Result::Err(_) => 99u8,
  };
  data.free();
  drop_mem(m);
  if written == 2u64 && size == 2u64 && byte == 2u8 { 0 } else { 1 }
}
"#;
    let p = program("write-replaces", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}

#[test]
fn write_to_a_fresh_name_claims_a_free_slot_and_a_full_table_says_so() {
    // A slot named `""` is unoccupied: the first write to a fresh name claims
    // it (and the name sticks — a later `stat` finds the file), a write to a
    // directory is `IsDir`, and with no free slot left the answer is
    // `NotFound` rather than a silent overwrite of somebody else's file.
    let src = r#"use std::sim::fs::Fs;
use std::sim::fs::dir;
use std::sim::fs::drop_mem;
use std::sim::fs::file;
use std::sim::fs::mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut m = mem(
    file("a.txt", 3u64),
    dir("logs"),
    file("", 0u64),
    file("", 0u64)
  );
  let mut data: own Vec[u8] = Vec::new();
  data.push(1u8);
  data.push(2u8);
  let claimed = match m.write("new.txt", &data) {
    Result::Ok(n) => n,
    Result::Err(_) => 0u64,
  };
  let newsize = match m.stat("new.txt") {
    Result::Ok(s) => s.size,
    Result::Err(_) => 0u64,
  };
  let isdir = match m.write("logs", &data) {
    Result::Ok(_) => false,
    Result::Err(std::sim::fs::FsErr::IsDir) => true,
    _ => false,
  };
  match m.write("x1.txt", &data) {
    Result::Ok(_) => {},
    Result::Err(_) => {},
  }
  let full = match m.write("x2.txt", &data) {
    Result::Ok(_) => false,
    Result::Err(std::sim::fs::FsErr::NotFound) => true,
    _ => false,
  };
  data.free();
  drop_mem(m);
  if claimed == 2u64 && newsize == 2u64 && isdir && full { 0 } else { 1 }
}
"#;
    let p = program("write-claims", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}

#[test]
fn tmp_dir_starts_empty_and_fills_as_it_runs() {
    // `Mem` is the table a test declares; `TmpDir` is the one it builds. A
    // write through the wrapper must reach the table underneath — the name
    // as well as the bytes — or every later `stat` would answer for a file
    // that is not there.
    let src = r#"use std::sim::fs::Fs;
use std::sim::fs::tmp_dir;

pub fn main() -> i64
  provides(fs = std::sim::fs::TmpDir)
  eff(fs) cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut t = tmp_dir();
  let mut data: own Vec[u8] = Vec::new();
  data.push(7u8);
  data.push(8u8);
  let absent = match t.stat("a.txt") {
    Result::Ok(_) => false,
    Result::Err(std::sim::fs::FsErr::NotFound) => true,
    _ => false,
  };
  let written = match t.write("a.txt", &data) {
    Result::Ok(n) => n,
    Result::Err(_) => 0u64,
  };
  let size = match t.stat("a.txt") {
    Result::Ok(s) => s.size,
    Result::Err(_) => 0u64,
  };
  let byte = match t.read_at("a.txt", 1u64) {
    Result::Ok(x) => x,
    Result::Err(_) => 99u8,
  };
  match t.write("b.txt", &data) {
    Result::Ok(_) => {},
    Result::Err(_) => {},
  }
  match t.write("c.txt", &data) {
    Result::Ok(_) => {},
    Result::Err(_) => {},
  }
  match t.write("d.txt", &data) {
    Result::Ok(_) => {},
    Result::Err(_) => {},
  }
  let full = match t.write("e.txt", &data) {
    Result::Ok(_) => false,
    Result::Err(std::sim::fs::FsErr::NotFound) => true,
    _ => false,
  };
  data.free();
  t.free();
  if absent && written == 2u64 && size == 2u64 && byte == 8u8 && full { 0 } else { 1 }
}
"#;
    let p = program("tmpdir", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}

#[test]
fn a_virtual_clock_moves_only_when_it_is_told() {
    // No auto-advance: two reads answer the same number until `advance` is
    // called, because a reading nobody chose would be an input the test
    // never wrote down (`docs/TESTABILITY.md` §6).
    let src = r#"use std::sim::clock::Clock;
use std::sim::clock::virtual;

pub fn main() -> i64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  let mut v = virtual(100u64);
  let a = v.now_nanos();
  let b = v.now_nanos();
  let c = v.advance(50u64);
  let d = v.now_nanos();
  if a == 100u64 && b == 100u64 && c == 150u64 && d == 150u64 { 0 } else { 1 }
}
"#;
    let p = program("virtual", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}

#[test]
fn trace_seals_to_a_latr_with_one_line_per_call() {
    // Every call a provider answers is one `.latr` record, in the order it
    // was asked: after `seal` the log is the runtime's format — a header
    // (`LATR`, version, seed, count), then a line per call, 7 tabs and a
    // newline each. Sealing twice changes nothing.
    let src = r#"use std::sim::fs::Fs;
use std::sim::fs::trace;

pub fn main() -> i64
  provides(fs = std::sim::fs::Trace)
  eff(fs) cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut t = trace(42u64);
  let mut data: own Vec[u8] = Vec::new();
  data.push(7u8);
  data.push(8u8);
  let w = match t.write("a.txt", &data) {
    Result::Ok(n) => n,
    Result::Err(_) => 0u64,
  };
  let sz = match t.stat("a.txt") {
    Result::Ok(s) => s.size,
    Result::Err(_) => 0u64,
  };
  let b = match t.read_at("a.txt", 1u64) {
    Result::Ok(x) => x,
    Result::Err(_) => 99u8,
  };
  let n = t.seal();
  let n2 = t.seal();
  let mut tabs = 0u64;
  let mut nls = 0u64;
  let mut i = 0u64;
  while i < t.log.len() as u64 {
    match t.log.get(i as usize) {
      Option::Some(x) => {
        if x == 9u8 { tabs = tabs + 1u64; }
        if x == 10u8 { nls = nls + 1u64; }
      },
      _ => {},
    }
    i = i + 1u64;
  }
  let head = match t.log.get(0) { Option::Some(x) => x == 76u8, _ => false };
  data.free();
  t.free();
  if w == 2u64 && sz == 2u64 && b == 8u8 && n == 3u64 && n2 == 3u64 && tabs == 24u64 && nls == 4u64 && head { 0 } else { 1 }
}
"#;
    let p = program("trace", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}

#[test]
fn a_file_with_exact_bytes_reads_them_back_at_their_offsets() {
    // The list form (`file_with`, Block 5): a test that parses a format
    // needs distinct bytes at known offsets — a magic number, a length
    // field — not one repeated pattern byte. This is the shape fuzzing
    // seed corpora take (minimal valid frames), and the pattern form
    // cannot spell it.
    let src = r#"use std::sim::fs::Fs;
use std::sim::fs::file;
use std::sim::fs::file_with;
use std::sim::fs::mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut v: own Vec[u8] = Vec::new();
  v.push(80u8);
  v.push(75u8);
  v.push(3u8);
  v.push(4u8);
  v.push(20u8);
  v.push(0u8);
  let e = file_with("f.bin", v);
  let mut m = mem(e, file("a", 1u64), file("b", 1u64), file("c", 1u64));
  let b0 = match m.read_at("f.bin", 0u64) { Result::Ok(x) => x, Result::Err(_) => 99u8 };
  let b1 = match m.read_at("f.bin", 1u64) { Result::Ok(x) => x, Result::Err(_) => 99u8 };
  let b4 = match m.read_at("f.bin", 4u64) { Result::Ok(x) => x, Result::Err(_) => 99u8 };
  let b5 = match m.read_at("f.bin", 5u64) { Result::Ok(x) => x, Result::Err(_) => 99u8 };
  let past = match m.read_at("f.bin", 6u64) { Result::Ok(_) => false, Result::Err(_) => true };
  let size = match m.stat("f.bin") { Result::Ok(s) => s.size, Result::Err(_) => 99u64 };
  m.free();
  if b0 == 80u8 && b1 == 75u8 && b4 == 20u8 && b5 == 0u8 && past && size == 6u64 { 0 } else { 1 }
}
"#;
    let p = program("file-with", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}

#[test]
fn a_file_with_content_can_be_replaced_by_write() {
    // The list form and the write path compose: a seeded file is a starting
    // point a test then mutates, and the replacement is again an exact byte
    // list whose length is the new size.
    let src = r#"use std::sim::fs::Fs;
use std::sim::fs::file;
use std::sim::fs::file_with;
use std::sim::fs::mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut seed: own Vec[u8] = Vec::new();
  seed.push(1u8);
  seed.push(2u8);
  seed.push(3u8);
  let e = file_with("f.bin", seed);
  let mut m = mem(e, file("a", 1u64), file("b", 1u64), file("c", 1u64));
  let mut data: own Vec[u8] = Vec::new();
  data.push(9u8);
  data.push(8u8);
  data.push(7u8);
  data.push(6u8);
  let written = match m.write("f.bin", &data) {
    Result::Ok(n) => n,
    Result::Err(_) => 99u64,
  };
  let b0 = match m.read_at("f.bin", 0u64) { Result::Ok(x) => x, Result::Err(_) => 99u8 };
  let b3 = match m.read_at("f.bin", 3u64) { Result::Ok(x) => x, Result::Err(_) => 99u8 };
  let size = match m.stat("f.bin") { Result::Ok(s) => s.size, Result::Err(_) => 99u64 };
  data.free();
  m.free();
  if written == 4u64 && b0 == 9u8 && b3 == 6u8 && size == 4u64 { 0 } else { 1 }
}
"#;
    let p = program("file-with-write", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}

#[test]
fn an_empty_file_with_answers_size_zero_and_eof() {
    // The list form's edge: empty content is a file of size zero — present
    // (stat answers) but with no byte at offset 0 (`Eof`, not `NotFound`:
    // the slot exists, the byte does not).
    let src = r#"use std::sim::fs::Fs;
use std::sim::fs::file;
use std::sim::fs::file_with;
use std::sim::fs::mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let v: own Vec[u8] = Vec::new();
  let e = file_with("e.bin", v);
  let mut m = mem(e, file("a", 1u64), file("b", 1u64), file("c", 1u64));
  let size = match m.stat("e.bin") { Result::Ok(s) => s.size, Result::Err(_) => 99u64 };
  let eof = match m.read_at("e.bin", 0u64) {
    Result::Ok(_) => false,
    Result::Err(std::sim::fs::FsErr::Eof) => true,
    Result::Err(_) => false,
  };
  m.free();
  if size == 0u64 && eof { 0 } else { 1 }
}
"#;
    let p = program("file-with-empty", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(text(&run).trim(), "0", "{}", text(&run));
}
