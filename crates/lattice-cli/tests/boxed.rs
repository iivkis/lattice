//! `Box[T]` of §12.2 (DEVIATIONS D-01.3).
//!
//! A `Box` is one heap element. The object is the vector object with a single
//! element, so the container reuses `__lat_vec_*` — including the element kind,
//! which is what releases an owned `T` on `free`. Nothing in the runtime knows
//! `Box` exists, which is why both executors agree without a new runtime family.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-box-{}", std::process::id()));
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

fn check(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    stdout(&o)
}

fn native(name: &str, src: &str) -> i64 {
    let p = scratch(name, src);
    let exe = p.with_extension("native");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
    ]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}{}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    Command::new(exe)
        .status()
        .expect("run native program")
        .code()
        .unwrap() as i64
}

/// `Box::new` stores the value and `take(own self)` moves it back out and
/// releases the object: the value is the same, and nothing is left behind.
#[test]
fn a_box_holds_one_value() {
    let src = r#"
pub fn main() -> i64 {
  let b: own Box[u64] = Box::new(5u64);
  let n: u64 = b.take();
  n as i64
}
"#;
    assert_eq!(run("take", src), "5");
    assert_eq!(native("take", src), 5);
}

/// `get(&self) -> &T` hands out the element itself: a `&Pair` parameter reads
/// the fields out of the box, and only the last use of the view is allowed
/// before `free`.
#[test]
fn get_borrows_the_element() {
    let src = r#"
pub struct Pair { a: u64, b: u64 }

fn sum(p: &Pair) -> u64 { p.a + p.b }

pub fn main() -> i64 {
  let boxed: own Box[Pair] = Box::new(Pair { a: 2, b: 3 });
  let n = sum(boxed.get());
  boxed.free();
  n as i64
}
"#;
    assert_eq!(run("borrow", src), "5");
    // The whole shape in the native backend too: `at_last` answers the element's
    // address for a borrowed aggregate, and it used to answer the first eight
    // bytes of the `Pair` read as a pointer — a segfault, with the VM right
    // (DEVIATIONS D-01.3).
    assert_eq!(native("borrow", src), 5, "native agrees on the borrow");
}

/// A borrow of the element is `&T`, and the answer is the element's address:
/// the stride comes from the pointee, not from the declared `Ptr`. A `Pair` is 16
/// bytes, so a stride of 8 would point into the middle of the element — this pins
/// the address itself, not just an answer that happens to be readable.
#[test]
fn a_borrowed_aggregate_is_addressed_at_its_own_size() {
    let src = r#"
pub struct Pair { a: u64, b: u64 }

fn second(p: &Pair) -> u64 { p.b }

pub fn main() -> i64 {
  let boxed: own Box[Pair] = Box::new(Pair { a: 40, b: 2 });
  let n = second(boxed.get());
  boxed.free();
  n as i64
}
"#;
    assert_eq!(run("borrow-last", src), "2");
    assert_eq!(
        native("borrow-last", src),
        2,
        "the field at offset 8, natively"
    );
    let text = ir("borrow-ir", src);
    assert!(
        text.contains("mul i64 %v") && text.contains(", 16"),
        "the stride is the element's own size: {text}"
    );
}

/// A view outlives its owner only until the owner is freed: using it afterwards
/// is `E3002/VIEW_EXPIRY`, not a dangling read.
#[test]
fn a_view_of_a_freed_box_is_refused() {
    let src = r#"
pub fn main() -> i64 {
  let b: own Box[u64] = Box::new(5u64);
  let n = b.get();
  b.free();
  n as i64
}
"#;
    let out = check("expiry", src);
    assert!(out.contains("E3002/VIEW_EXPIRY"), "{out}");
}

/// `Box[String]` owns its element, so `free` releases the string through the
/// element kind — the same path a `Vec[String]` takes (D-01.2).
#[test]
fn an_owning_element_is_released() {
    let src = r#"
pub fn main() -> i64 {
  let b: own Box[own String] = Box::new(String::new());
  let inside = match b.get() {
    x => x.len() as i64,
  };
  let copy = b.get();
  let n = copy.len() as i64;
  b.free();
  inside + n
}
"#;
    assert_eq!(run("owning", src), "0", "an empty string is zero bytes");
    let taken = r#"
pub fn main() -> i64 {
  let mut text = String::new();
  text.push_str("abcd");
  let b: own Box[own String] = Box::new(text);
  let inner = b.take();
  let n = inner.len() as i64;
  inner.free();
  n
}
"#;
    assert_eq!(run("owning_take", taken), "4");
    assert_eq!(native("owning_take", taken), 4);
}

/// `Box` is linear: a forgotten `free`/`take` is a leak.
#[test]
fn a_forgotten_box_is_a_leak() {
    let src = r#"
pub fn main() -> i64 {
  let b: own Box[u64] = Box::new(1u64);
  let n = 1;
  n
}
"#;
    let out = check("leak", src);
    assert!(out.contains("E3003/LEAK"), "{out}");
}
