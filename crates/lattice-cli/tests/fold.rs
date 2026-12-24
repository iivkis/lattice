//! The `fold` measure obligations (SPEC §7, `E4002`).
//!
//! A `fold` owes four things, and all four are checked here through the binary:
//! the invariant holds at entry, the measure is non-negative there, the
//! invariant survives the `next` assignment, and the measure decreases with the
//! declared decay. Every case below is a small program whose *only* reason to
//! be accepted or rejected is one of those obligations, so a regression in the
//! lowering shows up as a changed verdict here.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

/// Write `src` to a scratch file and hand back its path.
fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-fold-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn check(name: &str, src: &str) -> Output {
    let p = scratch(name, src);
    lat(&["check", p.to_str().unwrap()])
}

/// A counting loop with the invariant and measure that make it provable.
const COUNTING: &str = r#"
pub fn count(n: u32) -> u32
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
    if i < n { next i = i + 1; } else { done i; }
  }
}
"#;

#[test]
fn a_counting_fold_is_proved() {
    let o = check("counting", COUNTING);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
}

#[test]
fn a_halving_fold_is_proved() {
    // `meas(…, HALF)` on the interval width is what a binary search owes; the
    // `let mid` binding is seen through, otherwise `mid < hi` is unprovable.
    let src = r#"
pub fn binary_search(a: Arr[u32, n], key: u32, n: usize) -> usize
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  fold (lo = 0, hi = n) meas(hi - lo, HALF) inv(lo <= hi && hi <= n) init by lia {
    if lo < hi {
      let m = lo + (hi - lo) / 2;
      if a[m] < key { next lo = m + 1, hi = hi; }
      else { next lo = lo, hi = m; }
    } else { done n; }
  }
}
"#;
    let o = check("halving", src);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
}

#[test]
fn an_invariant_that_fails_at_entry_is_rejected() {
    let src = r#"
pub fn count(n: u32) -> u32
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (i = 0) meas(n - i, LINEAR) inv(i <= n - 1) init by lia {
    if i < n { next i = i + 1; } else { done i; }
  }
}
"#;
    let o = check("bad_entry", src);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let out = stdout(&o);
    assert!(out.contains("loop invariant holds at entry"), "{out}");
}

#[test]
fn an_invariant_that_is_not_preserved_is_rejected() {
    // `i` jumps by two: the invariant `i <= n` is no longer inductive.
    let src = r#"
pub fn count(n: u32) -> u32
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
    if i < n { next i = i + 2; } else { done i; }
  }
}
"#;
    let o = check("not_preserved", src);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let out = stdout(&o);
    assert!(out.contains("fold invariant is preserved"), "{out}");
    // The counterexample must respect the path hypotheses (`i < n`) and the
    // unsigned slot range, i.e. be `i=0, n=1` rather than an impossible state.
    assert!(out.contains("i=0"), "{out}");
}

#[test]
fn a_measure_that_does_not_decrease_is_rejected() {
    // `HALF` demands `2*m' <= m`; adding one each step cannot satisfy it, so
    // the linear decay is not a fallback the declaration can hide behind.
    let src = r#"
pub fn count(n: u32) -> u32
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (i = 0) meas(n - i, HALF) inv(i <= n) init by lia {
    if i < n { next i = i + 1; } else { done i; }
  }
}
"#;
    let o = check("no_decrease", src);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let out = stdout(&o);
    assert!(out.contains("fold measure decreases"), "{out}");
}

#[test]
fn the_measure_obligations_are_named_in_the_json_diagnostics() {
    let src = r#"
pub fn count(n: u32) -> u32
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
    if i < n { next i = i + 2; } else { done i; }
  }
}
"#;
    let p = scratch("json", src);
    let o = lat(&["check", p.to_str().unwrap(), "--json"]);
    let json = stdout(&o);
    assert!(json.contains("fold invariant is preserved"), "{json}");
    assert!(json.contains("E2002"), "{json}");
}
