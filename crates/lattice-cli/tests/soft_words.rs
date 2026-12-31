//! Contextual words (SPEC §2.2, 3.0.4/3.0.5): `next`/`done` are fold
//! terminators only inside a `fold` body, and `bool`/`char`/`str` are prelude
//! type names — all five are usable as value identifiers. Before this, all
//! five were hard keywords and `it.next()` (the `Iterator` method of §12.2)
//! did not parse at all.

use std::path::PathBuf;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-soft-words-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run_vm(name: &str, src: &str) -> String {
    let path = scratch(name, src);
    let o = Command::new(BIN)
        .args(["run", "--entry", "main"])
        .arg(&path)
        .output()
        .expect("lat run");
    assert!(
        o.status.success(),
        "{} failed: {}",
        name,
        String::from_utf8_lossy(&o.stderr)
    );
    String::from_utf8_lossy(&o.stdout).trim().to_string()
}

/// The five soft words as ordinary bindings, and `next` as an assignment
/// target: none of these statements is a fold terminator.
#[test]
fn soft_words_are_value_identifiers() {
    let out = run_vm(
        "idents",
        r#"pub fn main() -> u64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  let str = 40u64;
  let char = 1u64;
  let bool = 1u64;
  let mut next = 0u64;
  next = next + 1u64;
  str + char + bool + next
}
"#,
    );
    assert_eq!(out, "43");
}

/// `it.next()` parses and runs: the method name `next` after a dot is an
/// identifier (SPEC §12.2 `Iterator::next`).
#[test]
fn next_is_a_method_name() {
    let out = run_vm(
        "iter",
        r#"pub trait Iterator {
  type Item;
  fn next(&mut self) -> Option[Self::Item] eff() cost(time <= 4, work <= 4, mem = 0);
}

pub struct Range {
  lo: u64,
  hi: u64
}

impl Iterator for Range {
  type Item = u64;

  fn next(&mut self) -> Option[u64] eff() cost(time <= 4, work <= 4, mem = 0) {
    if self.lo < self.hi {
      let v = self.lo;
      self.lo = self.lo + 1u64;
      Some(v)
    } else { None }
  }
}

pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let mut it = Range { lo: 0u64, hi: 3u64 };
  let mut acc = 0u64;
  let mut done_flag = false;
  while !done_flag {
    match it.next() {
      Some(v) => { acc = acc + v; }
      None => { done_flag = true; }
    }
  }
  acc + 39u64
}
"#,
    );
    assert_eq!(out, "42");
}

/// Inside a `fold` body `next`/`done` keep their terminator meaning
/// (softening the words must not break the fold grammar).
#[test]
fn fold_terminators_still_parse_inside_fold() {
    let out = run_vm(
        "fold",
        r#"pub fn sum_to(n: u64) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  fold (i = 0u64, acc = 0u64) meas(n - i, LINEAR) inv(i <= n) init by lia {
    if i < n { next i = i + 1u64, acc = acc + i; } else { done acc; }
  }
}

pub fn main() -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  sum_to(9u64) + 6u64
}
"#,
    );
    assert_eq!(out, "42");
}
