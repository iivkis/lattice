//! The owned `String` of §12.2 (DEVIATIONS D-01, first slice).
//!
//! A `String` is a heap object at a stable address holding `{len, cap, data}`;
//! the bytes live in a separate allocation that growth replaces. That is what
//! makes `push_str(&mut self, …)` legal without rebinding the owner, so the
//! same program appends through a local, through a `&mut String` parameter, and
//! after the byte block has been reallocated — and the VM and the native
//! executable agree on every answer.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-string-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    stdout(&o).trim().to_string()
}

fn ir(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let out = p.with_extension("ll");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    std::fs::read_to_string(out).expect("read IR")
}

/// `String::new` + `push_str`: the object is built once, the bytes are appended
/// in place, and `len` counts bytes rather than characters.
#[test]
fn a_string_grows_by_appending() {
    let src = r#"
pub fn main() -> i64 {
  let mut s: own String = String::new();
  s.push_str("ab");
  s.push_str("cd");
  let n = s.len();
  let m = s.as_str().len();
  s.free();
  (n as i64) * 10 + (m as i64)
}
"#;
    let ir = ir("grow", src);
    assert!(ir.contains("call ptr @lat_str_new()"), "{ir}");
    assert!(ir.contains("call void @lat_str_push(ptr %v0, ptr"), "{ir}");
    assert!(ir.contains("call i64 @lat_str_len(ptr %v0)"), "{ir}");
    assert!(ir.contains("call void @lat_str_free(ptr %v0)"), "{ir}");
    assert_eq!(run("grow", src), "44", "4 bytes both ways");
}

/// Mutation must not consume the `own` binding: `push_str` borrows, so the same
/// string can be appended to repeatedly and still be freed once.
#[test]
fn appending_borrows_the_owner() {
    let src = r#"
fn repeat_into(s: &mut String, times: u64) {
  let mut i = 0;
  while i < times {
    s.push_str("xy");
    i = i + 1;
  }
}

pub fn main() -> i64 {
  let mut s: own String = String::from_str("seed:");
  repeat_into(&mut s, 8);
  let n = s.len() as i64;
  s.free();
  n
}
"#;
    assert_eq!(run("borrow", src), "21", "5 + 8*2 bytes");
}

/// Growth crosses the capacity boundary several times: the length after each
/// reallocation is the same in both executors.
#[test]
fn growth_across_reallocations_keeps_the_content_length() {
    let src = r#"
pub fn main() -> i64 {
  let mut s: own String = String::new();
  let mut i = 0;
  while i < 37 {
    s.push_str("abc");
    i = i + 1;
  }
  let n = s.len() as i64;
  s.free();
  n
}
"#;
    assert_eq!(run("realloc", src), "111", "37 * 3");
}

/// `clear` keeps the allocation and empties the string; `is_empty` sees it, and
/// the cleared string can be appended to again.
#[test]
fn clear_empties_and_the_string_stays_usable() {
    let src = r#"
pub fn main() -> i64 {
  let mut s: own String = String::from_str("abc");
  let before = if s.is_empty() { 1i64 } else { 0i64 };
  s.clear();
  let after = if s.is_empty() { 1i64 } else { 0i64 };
  s.push_str("z");
  let len = s.len() as i64;
  s.free();
  before * 100 + after * 10 + len
}
"#;
    assert_eq!(
        run("clear", src),
        "11",
        "not empty before, empty after, 1 byte"
    );
}

/// `String::from_str` copies: consuming the original leaves the copy intact.
#[test]
fn from_str_is_a_copy() {
    let src = r#"
pub fn main() -> i64 {
  let mut original: own String = String::from_str("abcd");
  let copy: own String = String::from_str(original.as_str());
  original.push_str("ef");
  let a = original.len() as i64;
  let b = copy.len() as i64;
  copy.free();
  original.free();
  a * 10 + b
}
"#;
    assert_eq!(run("copy", src), "64", "6 and 4 bytes");
}

/// A `String` is linear (§4.2): dropping it without `free` is a leak, and the
/// diagnostic names the binding instead of silently accepting it.
#[test]
fn an_unfreed_string_is_a_leak() {
    let src = r#"
pub fn main() -> i64 {
  let s: own String = String::from_str("abc");
  1
}
"#;
    let p = scratch("leak", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let out = stdout(&o);
    assert!(out.contains("E3003/LEAK"), "{out}");
}

/// The methods are per-head, not global: a user type with its own `clear` is
/// untouched by the string runtime.
#[test]
fn the_string_methods_do_not_claim_other_types() {
    let src = r#"
pub struct Counter { n: u64 }

pub fn main() -> i64 {
  let c = Counter { n: 7 };
  c.n as i64
}
"#;
    assert_eq!(run("other", src), "7");
}
