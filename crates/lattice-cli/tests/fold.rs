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
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

/// Write `src` to a scratch file and hand back its path.
fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-fold-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Integration fixtures: `#[test]` roots here print to the real stdout so
    // the executors' bytes can be compared — under the default `strict`
    // profile that sys instantiation at a test root is refused
    // (`E3005/UNPROVIDED`, TESTABILITY §2 rule 6), so the scratch project
    // declares `standard`, the announced choice (as in `tests/buffers.rs`).
    static MANIFEST: std::sync::Once = std::sync::Once::new();
    MANIFEST.call_once(|| {
        std::fs::write(
            dir.join("lat.toml"),
            "[package]\nname = \"fold\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
    });
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn check(name: &str, src: &str) -> Output {
    let p = scratch(name, src);
    lat(&["check", p.to_str().unwrap()])
}

fn run(name: &str, src: &str) -> Output {
    let p = scratch(name, src);
    lat(&["run", p.to_str().unwrap(), "--entry", "f"])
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

#[test]
fn conditional_fold_updates_are_proved_on_their_own_path() {
    let good = r#"
pub fn f() -> ret: u64
  ensures ret == 1
  eff() cost(time <= 20, work <= 20, mem = 0)
{
  fold (i = 0) meas(1 - i, LINEAR) inv(i <= 1) init by lia {
    if i < 1 {
      i = 1;
      next i = i;
    } else { done i; }
  }
}
"#;
    let o = check("conditional-fold-good", good);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));

    let bad = good.replace("i = 1;", "i = 2;");
    let o = check("conditional-fold-bad", &bad);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("fold invariant is preserved"),
        "{}",
        stdout(&o)
    );
}

#[test]
fn implicit_fold_back_edges_carry_state_and_check_the_measure() {
    let good = r#"
pub fn f() -> u64
  eff() cost(time <= 20, work <= 20, mem = 0)
{
  fold (i = 0) meas(1 - i, LINEAR) inv(i <= 1) init by lia {
    if i < 1 { i = i + 1; } else { done i; }
  }
}
"#;
    let o = check("implicit-fold-good", good);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let o = run("implicit-fold-good-run", good);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "1");

    let bad = r#"
pub fn f() -> u64
  eff() cost(time <= 20, work <= 20, mem = 0)
{
  fold (i = 0) meas(1 - i, LINEAR) inv(i <= 1) init by lia {
    i = i;
  };
  0
}
"#;
    let o = check("implicit-fold-bad", bad);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("fold measure decreases"),
        "{}",
        stdout(&o)
    );
}

#[test]
fn fold_local_shadowing_an_outer_parameter_fails_closed() {
    let src = r#"
pub fn f(key: u64) -> u64
  requires key == 5
  ensures true
  eff() cost(time <= 20, work <= 20, mem = 0)
{
  fold (i: u64 = 0) meas(1 - i, LINEAR) inv(i <= 1 && key == 5) init by lia {
    if i < 1 {
      let key = 0;
      next i = i + 1;
    } else { done i; }
  }
}
"#;
    let o = check("fold-outer-parameter-shadow", src);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("fold local shadows an outer parameter"),
        "{}",
        stdout(&o)
    );
}

#[test]
fn fold_clauses_keep_the_outer_binding_when_a_local_is_shadowed() {
    let good = r#"
pub fn f() -> u64
  eff() cost(time <= 20, work <= 20, mem = 0)
{
  let n = 1;
  fold (i = 0) meas(1 - i, LINEAR) inv(i <= n) init by lia {
    let n = 0;
    if i < 1 { next i = i + 1; } else { done i; }
  }
}
"#;
    let o = check("fold-outer-local-shadow-good", good);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));

    // The declared invariant still means the outer `n = 0`.  Using the
    // body's `n = 1` would incorrectly accept this non-inductive loop.
    let bad = good
        .replace("let n = 1;", "let n = 0;")
        .replace("let n = 0;\n    if", "let n = 1;\n    if");
    let o = check("fold-outer-local-shadow-bad", &bad);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("fold invariant is preserved"),
        "{}",
        stdout(&o)
    );

    let nested = good.replace("    let n = 0;", "    { let n = 0; }");
    let o = check("fold-nested-outer-local-shadow-good", &nested);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let nested_bad = nested
        .replace("let n = 1;", "let n = 0;")
        .replace("{ let n = 0; }", "{ let n = 1; }");
    let o = check("fold-nested-outer-local-shadow-bad", &nested_bad);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("fold invariant is preserved"),
        "{}",
        stdout(&o)
    );
}

#[test]
fn next_is_simultaneous_and_uses_declared_state_order() {
    let src = r#"
pub fn f() -> u64
  eff() cost(time <= 20, work <= 20, mem = 0)
{
  fold (x = 1, y = 2, i = 0) meas(1 - i, LINEAR) inv(i <= 1 && x + y == 3) init by lia {
    if i < 1 {
      next i = i + 1, x = y, y = x;
    } else { done x; }
  }
}
"#;
    let o = run("next-swap", src);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "2", "{}", stdout(&o));
}

#[test]
fn fold_join_updates_do_not_leak_between_arms() {
    let good = r#"
pub fn f(c: bool) -> i64
  eff() cost(time <= 20, work <= 20, mem = 0)
{
  fold (i: i64 = 0, x: i64 = 0) meas(1 - i, LINEAR) inv(i <= 1 && x >= 0) init by lia {
    if i < 1 {
      if c { x = 1; } else { x = 2; }
      next i = i + 1, x = x;
    } else { done x; }
  }
}
"#;
    let o = check("fold-join-good", good);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));

    let bad = good.replace("x = 2;", "x = -1;");
    let o = check("fold-join-bad", &bad);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("fold invariant is preserved"),
        "{}",
        stdout(&o)
    );
}

/// An outer binding the body assigns is loop state the program did not name in
/// the head (D-116).
///
/// The defect this pins was silent, not a missing diagnostic: the lowering
/// recorded the assignment for the proof, then dropped it at the back edge and
/// at the exit, so the code after the loop read the *pre-loop* value. `total`
/// is 4 after four iterations and `last` is 4, so the answer is 8 — the broken
/// lowering answered 4.
#[test]
fn an_outer_binding_assigned_in_a_fold_body_is_carried() {
    let src = r#"
pub fn f() -> u64
  eff() cost(time <= 256, work <= 256, mem = 0)
{
  let mut total = 0u64;
  let last = fold (i = 0u64) meas(4u64 - i, LINEAR) inv(i <= 4u64) init by lia {
    if i < 4u64 { total = total + 1u64; next i = i + 1u64; }
    else { done i; }
  };
  total + last
}
"#;
    let o = run("fold-carried", src);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "8", "{}", stdout(&o));
}

/// The carried value is the *body's*, not only the exit's: `seen` saturates at
/// 2 inside the body, so a body that kept reading its entry value could never
/// pass the first iteration and the answer would be 6, not 26.
#[test]
fn a_carried_binding_is_visible_to_the_next_iteration() {
    let src = r#"
pub fn f() -> u64
  eff() cost(time <= 256, work <= 256, mem = 0)
{
  let mut seen = 0u64;
  let last = fold (i = 0u64) meas(6u64 - i, LINEAR) inv(i <= 6u64) init by lia {
    if i < 6u64 {
      if seen < 2u64 { seen = seen + 1u64; }
      next i = i + 1u64;
    } else { done i; }
  };
  seen * 10u64 + last
}
"#;
    let o = run("fold-carried-next", src);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "26", "{}", stdout(&o));
}

/// …and the native leg answers the same, through `--backend both`.
#[test]
fn a_carried_binding_agrees_between_the_executors() {
    let src = r#"
#[test]
fn carried_agrees(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 256, work <= 256, mem <= 8)
{
  let mut total = 0u64;
  let last = fold (i = 0u64) meas(4u64 - i, LINEAR) inv(i <= 4u64) init by lia {
    if i < 4u64 { total = total + 1u64; next i = i + 1u64; }
    else { done i; }
  };
  println!("{}", total + last);
  total + last == 8u64
}
"#;
    let p = scratch("fold-carried-both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let t = stdout(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("vm == native"), "{t}");
    assert!(!t.contains("DIVERGED"), "{t}");
}
