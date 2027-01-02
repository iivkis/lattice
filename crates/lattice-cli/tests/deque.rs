//! `VecDeque[T]` of §12.2 (DEVIATIONS D-01.3).
//!
//! A deque is the vector object and the vector runtime: the front of the
//! sequence is element 0, so `push_front` is an insertion at the head of the
//! element block (one `memmove` up, `__lat_vec_insert`) and `pop_front` is
//! `remove(0)` in the `Option` shape `Vec::pop` already has. Nothing about
//! elements changes, so the element rules — what a `clear`/`free` may release
//! and what `get` may copy — are the vector's rules, checked in one place.
//!
//! The tests pin the order (both ends, across a reallocation), the `Option`
//! answers, owning elements and the refusals.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-deque-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn run(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lattice_tool::driver::with_driver(BIN, |d| d.run(&["run", p.to_str().unwrap()], &[], None).into_output());
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}{}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    stdout(&o).trim().to_string()
}

fn check(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lattice_tool::driver::with_driver(BIN, |d| d.run(&["check", p.to_str().unwrap()], &[], None).into_output());
    format!("{}{}", stdout(&o), String::from_utf8_lossy(&o.stderr))
}

fn native(name: &str, src: &str) -> i64 {
    let p = scratch(name, src);
    let exe = p.with_extension("native");
    let o = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &[
                "build",
                p.to_str().unwrap(),
                "--target",
                "llvm",
                "-o",
                exe.to_str().unwrap(),
            ],
            &[],
            None,
        )
        .into_output()
    });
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

/// Both ends, and the order that comes back: front is 5, then 7, and the back
/// of the queue is 9.
#[test]
fn a_deque_pushes_and_pops_at_both_ends() {
    let src = r#"
fn step(acc: i64, x: u64) -> i64 { acc * 10 + x as i64 }

pub fn main() -> i64 {
  let mut q: own VecDeque[u64] = VecDeque::new();
  q.push_front(7u64);
  q.push_front(5u64);
  q.push_back(9u64);
  let mut acc = q.len() as i64;
  let first = match q.pop_front() { Some(x) => x, None => 0u64 };
  acc = step(acc, first);
  let peek = match q.get(0) { Some(x) => x, None => 0u64 };
  acc = step(acc, peek);
  let back = match q.pop_back() { Some(x) => x, None => 0u64 };
  acc = step(acc, back);
  let rest = match q.pop_front() { Some(x) => x, None => 0u64 };
  acc = step(acc, rest);
  let empty = match q.pop_front() { Some(x) => x, None => 1u64 };
  acc = step(acc, empty);
  let n = q.len() as i64;
  q.clear();
  let after = q.len() as i64;
  q.free();
  acc + n * 10 + after
}
"#;
    // 3 5 7 9 7 1 → 357971, plus 0*10 + 0.
    assert_eq!(run("ends", src), "357971");
    // A process exit status carries the low byte of the value.
    assert_eq!(native("ends", src), 357971 % 256);
}

/// Twenty front pushes cross the first block: the order survives the
/// reallocation, and the sum is the same on both sides.
#[test]
fn order_survives_a_grown_block() {
    let src = r#"
pub fn main() -> i64 {
  let mut q: own VecDeque[u64] = VecDeque::new();
  let mut i = 0u64;
  while i < 20u64 {
    q.push_front(i);
    i = i + 1u64;
  }
  let n = q.len() as i64;
  let mut sum = 0u64;
  let mut seen = 0u64;
  while !q.is_empty() {
    let head = match q.pop_front() { Some(x) => x, None => 0u64 };
    sum = sum + head;
    if seen == 0u64 && head == 19u64 {
      seen = 1u64;
    }
    if seen == 1u64 && head == 0u64 {
      seen = 2u64;
    }
  }
  q.free();
  n + sum as i64 + seen as i64
}
"#;
    // len 20 + sum 190 + order 2 = 212.
    assert_eq!(run("grown", src), "212");
    assert_eq!(native("grown", src), 212);
}

/// An owning element is released by `pop_front`'s move or by `free`'s drain
/// (`__lat_drop_deque`), and the block stays usable after `clear`.
#[test]
fn owning_elements_are_released() {
    let src = r#"
#[derive(Free)]
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut q: own VecDeque[own Bag] = VecDeque::new();
  let mut a = Bag { name: String::new() };
  a.name.push_str("hello");
  q.push_front(a);
  let mut b = Bag { name: String::new() };
  b.name.push_str("xy");
  q.push_back(b);
  let n = q.len() as i64;
  let front = match q.pop_front() { Some(x) => x, None => Bag { name: String::new() } };
  let m = front.name.len() as i64;
  front.free();
  q.clear();
  let after = q.len() as i64;
  q.free();
  n * 10 + m + after
}
"#;
    assert_eq!(run("owning", src), "25");
    assert_eq!(native("owning", src), 25);
}

/// `push_front` of a value read out of the deque: the source of the copy may
/// live in the block that is about to move, so the runtime copies it out first.
#[test]
fn pushing_a_value_read_from_the_deque_is_safe() {
    let src = r#"
pub struct Pair { a: u64, b: u64 }

pub fn main() -> i64 {
  let mut q: own VecDeque[Pair] = VecDeque::new();
  q.push_front(Pair { a: 3, b: 4 });
  let copy = match q.get(0) { Some(x) => x, None => Pair { a: 0, b: 0 } };
  q.push_front(copy);
  let n = q.len() as i64;
  let head = match q.pop_front() { Some(x) => x, None => Pair { a: 0, b: 0 } };
  let sum = (head.a + head.b) as i64;
  let tail = match q.pop_front() { Some(x) => x, None => Pair { a: 0, b: 0 } };
  let tsum = (tail.a + tail.b) as i64;
  q.free();
  n * 10 + sum + tsum
}
"#;
    // 2 * 10 + 7 + 7 = 34.
    assert_eq!(run("alias", src), "34");
    assert_eq!(native("alias", src), 34);
}

/// A deque that is never freed is a leak, element glue or not.
#[test]
fn an_unfreed_deque_is_a_leak() {
    let src = r#"
#[derive(Free)]
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut q: own VecDeque[own Bag] = VecDeque::new();
  q.push_front(Bag { name: String::new() });
  q.len() as i64
}
"#;
    let out = check("leak", src);
    assert!(out.contains("E3003/LEAK"), "{out}");
}

/// An element with no `Free` is refused at the declaration, with the deque's
/// own subcode: nothing in the runtime could release it.
#[test]
fn an_element_without_free_is_refused() {
    let src = r#"
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut q: own VecDeque[own Bag] = VecDeque::new();
  q.push_front(Bag { name: String::new() });
  q.clear();
  q.free();
  0
}
"#;
    let out = check("no_free", src);
    assert!(out.contains("E5005/DEQUE_ELEMENT"), "{out}");
    assert!(out.contains("#[derive(Free)]"), "{out}");
}

/// `get` copies, so it is refused for an element that owns a resource — the
/// same rule `Vec` has, and the same reason.
#[test]
fn get_copies_only_a_copy_element() {
    let src = r#"
pub fn main() -> i64 {
  let mut q: own VecDeque[own String] = VecDeque::new();
  q.push_front(String::new());
  let x = match q.get(0) { Some(v) => v, None => String::new() };
  x.free();
  q.free();
  0
}
"#;
    let out = check("get_owning", src);
    assert!(out.contains("E5005/DEQUE_ELEMENT"), "{out}");
    assert!(out.contains("pop_front"), "{out}");
}

/// A vector-only method is a name error, not a type error about a match: §12.2
/// gives a deque `push_front`/`pop_front` and nothing else to remove with.
#[test]
fn a_vector_only_method_is_an_unknown_name() {
    let src = r#"
pub fn main() -> i64 {
  let mut q: own VecDeque[u64] = VecDeque::new();
  q.push_front(1u64);
  let x = match q.remove(0) { Some(v) => v, None => 0u64 };
  q.free();
  x as i64
}
"#;
    let out = check("remove", src);
    assert!(out.contains("E1004/UNKNOWN_NAME"), "{out}");
    assert!(out.contains("VecDeque::remove"), "{out}");
}
