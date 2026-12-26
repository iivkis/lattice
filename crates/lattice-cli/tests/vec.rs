//! The owned `Vec[T]` of §12.2 (DEVIATIONS D-01.2).
//!
//! A `Vec` is a heap object at a stable address holding `{len, cap, data,
//! elem_size}`; the element block is a separate allocation that growth replaces.
//! That is what makes `push(&mut self, v: own T)` work without rebinding the
//! owner, so a `&mut Vec[T]` parameter appends to the caller's vector. This slice
//! holds `Copy` elements: element drop glue does not exist yet, and a leak is
//! worse than a refusal.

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
    let dir = std::env::temp_dir().join(format!("lat-vec-{}", std::process::id()));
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

fn check(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    stdout(&o)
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

/// `Vec::new` + `push`: one object, elements appended in place, `len` counts them.
#[test]
fn a_vector_grows_by_appending() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(10u64);
  v.push(32u64);
  let n = v.len() as i64;
  v.clear();
  let m = v.len() as i64;
  v.free();
  n * 10 + m
}
"#;
    let ir = ir("grow", src);
    assert!(ir.contains("call ptr @lat_vec_new()"), "{ir}");
    // A scalar element is spilled to a stack slot: `push` copies bytes.
    assert!(ir.contains("alloca i8, i64 8, align 8"), "{ir}");
    assert!(ir.contains("call void @lat_vec_push(ptr %v0, ptr"), "{ir}");
    assert!(ir.contains("call i64 @lat_vec_len(ptr %v0)"), "{ir}");
    assert!(ir.contains("call void @lat_vec_free(ptr %v0)"), "{ir}");
    assert_eq!(run("grow", src), "20", "2 elements, then cleared");
}

/// Appending through a `&mut Vec[T]` parameter must not consume the binding and
/// must add to the caller's vector.
#[test]
fn appending_through_a_mut_parameter() {
    let src = r#"
fn fill(v: &mut Vec[u64], n: u64) {
  let mut i = 0;
  while i < n {
    v.push(i);
    i = i + 1;
  }
}

pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  fill(&mut v, 25);
  let n = v.len() as i64;
  v.free();
  n
}
"#;
    assert_eq!(run("borrow", src), "25");
}

/// Growth crosses the capacity boundary (8 elements) several times; the length
/// after each reallocation is the same in both executors.
#[test]
fn growth_across_reallocations() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  let mut i = 0;
  while i < 37 {
    v.push(i * 2);
    i = i + 1;
  }
  let n = v.len() as i64;
  v.free();
  n
}
"#;
    assert_eq!(run("realloc", src), "37");
}

/// An aggregate element is copied as bytes natively and kept as a value in the
/// VM: a `Copy` struct is a legal element in both.
#[test]
fn copy_aggregate_elements() {
    let src = r#"
pub struct Pair { a: u64, b: u64 }

pub fn main() -> i64 {
  let mut v: own Vec[Pair] = Vec::new();
  v.push(Pair { a: 1, b: 2 });
  v.push(Pair { a: 3, b: 4 });
  let n = v.len() as i64;
  v.free();
  n
}
"#;
    let ir = ir("aggregate", src);
    assert!(ir.contains("call void @lat_vec_push(ptr %v0, ptr"), "{ir}");
    assert_eq!(run("aggregate", src), "2");
}

/// `clear` empties the vector and keeps it usable for a refill.
#[test]
fn clear_then_refill() {
    let src = r#"
fn fill(v: &mut Vec[u64], n: u64) {
  let mut i = 0;
  while i < n {
    v.push(i);
    i = i + 1;
  }
}

pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  fill(&mut v, 5);
  let before = if v.is_empty() { 0i64 } else { 1i64 };
  v.clear();
  let after = if v.is_empty() { 1i64 } else { 0i64 };
  fill(&mut v, 3);
  let len = v.len() as i64;
  v.free();
  before * 100 + after * 10 + len
}
"#;
    assert_eq!(
        run("clear", src),
        "113",
        "not empty, empty, then 3 elements"
    );
}

/// A `Vec` is linear: dropping it without `free` is a leak.
#[test]
fn an_unfreed_vector_is_a_leak() {
    let src = r#"
pub fn main() -> i64 {
  let v: own Vec[u64] = Vec::new();
  1
}
"#;
    let out = check("leak", src);
    assert!(out.contains("E3003/LEAK"), "{out}");
}

/// A non-`Copy` element needs drop glue this slice does not have: it is refused
/// with a diagnostic that names the gap, rather than leaking the elements.
#[test]
fn a_non_copy_element_is_refused() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[String] = Vec::new();
  v.free();
  0
}
"#;
    let out = check("drop_glue", src);
    assert!(out.contains("E5005/VEC_ELEMENT"), "{out}");
    assert!(out.contains("D-01.2"), "{out}");
}

/// `Vec::new` with no element type to infer from is reported, not guessed.
#[test]
fn an_untyped_vec_new_is_reported() {
    let src = r#"
pub fn main() -> i64 {
  let v = Vec::new();
  v.free();
  0
}
"#;
    let out = check("untyped", src);
    assert!(out.contains("VEC_ELEMENT"), "{out}");
}
