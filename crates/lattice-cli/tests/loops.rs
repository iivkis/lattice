//! `for` and `while` (SPEC §3.3).
//!
//! Two things are under test here. First the *contract* of a loop: the state
//! tuple, an invariant that must hold at entry and survive every assignment, and
//! an index that the body may not assign. Second that the loop *runs*.
//!
//! Both halves are now exercised: region capture is threaded by
//! `lattice_expand::sew` (see `DEVIATIONS.md` D-15 and `tests/regions.rs`), so a
//! loop that reads an outer value runs and must produce the value the arithmetic
//! says. Nothing here asserts a wrong answer.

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
    let dir = std::env::temp_dir().join(format!("lat-loops-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run(name: &str, src: &str, entry: &str, args: &[&str]) -> String {
    let p = scratch(name, src);
    let mut argv = vec!["run", p.to_str().unwrap(), "--entry", entry];
    for a in args {
        argv.push("--arg");
        argv.push(a);
    }
    let o = lat(&argv);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    stdout(&o).trim().to_string()
}

fn check(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    (o.status.code().unwrap_or(-1), stdout(&o))
}

/// `for i in 0..n with (acc = 0)`: the guard `i < n` is what makes the read
/// `a[i]` provable, and it is available to the body's indexing obligations.
#[test]
fn a_for_loop_guard_makes_an_index_provable() {
    let src = r#"
pub fn total(a: Arr[u32, n], n: usize) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) {
    if i < n { acc = acc + a[i]; }
  };
  s
}
"#;
    let (code, out) = check("for_guard", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn a_for_loop_invariant_is_checked_at_each_assignment() {
    // `acc <= 0` holds at entry and is destroyed by `acc = acc + 1`, so the step
    // obligation is what rejects this — the assignment is where the path
    // conditions (the guard) live.
    let src = r#"
pub fn total(n: u64) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) inv(acc <= 0) { acc = acc + 1; };
  s
}
"#;
    let (code, out) = check("for_inv_step", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("for invariant is preserved"), "{out}");
}

#[test]
fn a_for_loop_state_keeps_its_type_bounds() {
    // The accumulator and induction variable are unsigned loop parameters.
    // Their ranges are needed to prove both the checked increment and the
    // inductive invariant; without them the solver can choose negative values.
    let src = r#"
pub fn count(n: u64) -> u64
  requires n <= 8
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) inv(acc == i) {
    acc = acc + 1;
  };
  s
}
"#;
    let (code, out) = check("for_state_ranges", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn a_for_loop_index_is_not_assignable() {
    let src = r#"
pub fn total(n: u64) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) { i = i + 2; acc = acc + 1; };
  s
}
"#;
    let (code, out) = check("for_index", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E3002"), "{out}");
    assert!(out.contains("not assignable"), "{out}");
}

/// §3.3 evaluates `lo`/`hi` once, so a loop whose bounds are expressions over
/// the state it also mutates must not re-evaluate them.
#[test]
fn a_for_loop_bound_is_evaluated_once() {
    let src = r#"
pub fn upto(n: u64) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let (_, s) = for i in 0..n with (n0 = n, acc = 0) inv(n0 == n) { acc = acc + 1; };
  s
}
"#;
    let (code, out) = check("for_bound", src);
    assert_eq!(code, 0, "{out}");
}

/// `while (c) with (state) meas(m, LINEAR)` keeps the same contract.
#[test]
fn a_while_loop_invariant_is_checked_at_each_assignment() {
    let src = r#"
pub fn count(n: u64) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  let r = while (k > 0) with (k = n, i = 0) meas(k, LINEAR) inv(i == 0) {
    i = i + 1;
    k = k - 1;
  };
  i
}
"#;
    let (code, out) = check("while_inv", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("while invariant is preserved"), "{out}");
}

/// A `while` whose measure decreases is accepted. `count` also pins two defects
/// that used to make this fail: the state update recorded inside the body block
/// must survive the block's scope closing (otherwise the measure after the step
/// is the measure before it, and the loop is rejected as non-decreasing), and the
/// step is checked as a whole, so `i = i + 1; k = k - 1;` preserves `i + k == n`
/// even though the first assignment on its own does not.
#[test]
fn a_while_loop_with_a_decreasing_measure_is_accepted() {
    let src = r#"
pub fn count(n: u64) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  let r = while (k > 0) with (k = n, i = 0) meas(k, LINEAR) inv(i + k == n) {
    i = i + 1;
    k = k - 1;
  };
  i
}
"#;
    let (code, out) = check("while_count", src);
    assert_eq!(code, 0, "{out}");
}

/// A measure that grows is not a measure.
#[test]
fn a_while_measure_that_grows_is_rejected() {
    let src = r#"
pub fn spin(n: u64) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  while (k > 0) with (k = n) meas(k, LINEAR) inv(k >= 0) { k = k + 1; }
}
"#;
    let (code, out) = check("while_spin", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("while measure decreases"), "{out}");
}

/// A `fold` executes end to end: the exit value is typed by `done`, and the back
/// edge carries the state slots.
#[test]
fn a_fold_returns_its_done_value() {
    let src = r#"
pub fn pow10(n: u32) -> u64
  requires n <= 19
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (acc = 1, i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
    if i < n { next acc = acc * 10, i = i + 1; }
    else { done acc; }
  }
}
"#;
    assert_eq!(run("pow10", src, "pow10", &["3"]), "1000");
}

/// An `else if` chain installs its own terminator in the else region; the outer
/// `if` must not overwrite it with the join edge.
#[test]
fn an_else_if_chain_inside_a_fold_runs() {
    let src = r#"
pub fn gcd(x: u64, y: u64) -> u64
  requires x >= 1
  requires y >= 1
  eff() cost(time <= 8 * (x + y), work <= 8 * (x + y), mem = 0)
{
  fold (a = x, b = y) meas(a + b, LINEAR) inv(a >= 1 && b >= 1) init by lia {
    if a > b { next a = a - b, b = b; }
    else if b > a { next a = a, b = b - a; }
    else { done a; }
  }
}
"#;
    assert_eq!(run("gcd", src, "gcd", &["12", "18"]), "6");
    assert_eq!(run("gcd", src, "gcd", &["17", "5"]), "1");
}

/// `if`/`else` in value position: the join takes the selected arm's value.
#[test]
fn an_if_expression_returns_the_selected_arm() {
    let src = r#"
pub fn f(x: u64) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  if x > 3 { x + 1 } else { x }
}
"#;
    assert_eq!(run("if_expr", src, "f", &["5"]), "6");
}

/// §3.3 WhileExpr: `while (Expr)` and `while Expr` are the same production.
/// The §14.11 example `while true { … }` must parse as written.
#[test]
fn bare_and_parenthesised_while_conditions_are_identical() {
    let body = "  let mut i: u64 = 0;\n  while {COND} with (i = 0) meas (n - i, i) inv (i <= n) {\n    i = i + 1;\n  }\n  i\n";
    for cond in ["i < n", "(i < n)", "(i < n) && (n > 0)"] {
        let src = format!(
            "pub fn s(n: u64) -> u64\n  eff() cost(time <= 64, work <= 64, mem = 0)\n{{\n{}}}\n",
            body.replace("{COND}", cond)
        );
        let p = scratch(&format!("while-{}", cond.len()), &src);
        let o = lat(&["check", p.to_str().unwrap()]);
        assert_eq!(o.status.code(), Some(0), "`while {cond}`: {}", stdout(&o));
    }
}

/// §2: `r"…"` and `r#"…"#` are verbatim `&'static str` literals.
#[test]
fn raw_strings_are_accepted_verbatim() {
    let src = "pub fn s() -> u64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  let x = r#\"a\"b\\n\"#;\n  1\n}\n";
    let p = scratch("raw-string", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
}
