//! Expression-level macro invocations (§3.1 (c), §3.4; D-25): an
//! invocation in expression position expands through the same
//! `MacroTable` as item invocations — tokens are substituted, re-parsed
//! with the expression grammar and lowered in place, with the usual
//! depth/token budgets and textual hygiene.
//!
//! Pinned on all three executors (VM run, native exit code, and
//! `lat test --backend all`):
//!
//! * `$e:expr` arguments in the shapes real code passes: a name, a
//!   literal, `a + 1u64`, and a call `c.twice_n()` — a trailing expr
//!   fragment captures to the end of the input.
//! * A macro expanding to another macro invocation (nested depth), a
//!   macro used inside a closure body and inside an `impl` method, and
//!   a macro expanding to a block statement used as a statement.
//! * Hygiene: the template's `let x` is local to the expansion; the
//!   caller's `x` is neither captured nor disturbed.
//!
//! And the refusals: an unknown macro is `UNKNOWN_MACRO` (not
//! `UNEXPANDED`), a self-recursive macro stops at the depth budget
//! with `MACRO_DEPTH`, and a body that is not one expression is
//! `MACRO_NOT_EXPR`.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-macro-expr-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// VM prints the returned value; native returns it as the exit code;
/// `lat test --backend all` runs the `#[test]` twin on vm+jit+native.
fn all_legs(name: &str, src: &str) {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "VM run failed: {}", text(&o));
    assert_eq!(
        String::from_utf8_lossy(&o.stdout).trim(),
        "42",
        "VM printed where the program returns 42"
    );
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
        "native build failed: {}",
        text(&o)
    );
    let out = Command::new(&exe).output().expect("run native program");
    assert_eq!(out.status.code(), Some(42), "native disagrees with the VM");
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "all"]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "backend-all test failed: {}",
        text(&o)
    );
    assert!(
        text(&o).contains("passed, 0 failed"),
        "backend-all summary: {}",
        text(&o)
    );
}

fn rejected(name: &str, src: &str, subcode: &str) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_ne!(o.status.code(), Some(0), "check unexpectedly accepted");
    assert!(
        text(&o).contains(subcode),
        "expected {subcode} in: {}",
        text(&o)
    );
}

const ALL: &str = r#"macro twice {
  ($e:expr) => { $e + $e };
  () => { 0 };
}
macro inc {
  ($e:expr) => { $e + 1u64 };
}
macro twice_inc {
  ($e:expr) => { inc!($e) + inc!($e) };
}
macro with_x {
  () => { { let x: u64 = 40u64; x + 2u64 } };
}
macro touch {
  () => { { let t: u64 = 40u64; } };
}
struct Counter { n: u64 }
impl Counter {
    fn twice_n(&self) -> u64 {
        twice!(self.n)
    }
}
fn main() -> i32 {
    touch!();
    let x: u64 = 1u64;
    let c = Counter { n: 21u64 };
    let f = |v: u64| -> u64 { inc!(v) };
    let v: u64 = twice!(40u64);
    if twice!(x + 20u64) == 42u64
        && v == 80u64
        && twice!() == 0
        && twice!(c.twice_n()) == 84u64
        && twice_inc!(20u64) == 42u64
        && with_x!() == 42u64
        && f(41u64) == 42u64
        && x == 1u64
    {
        42i32
    } else {
        7i32
    }
}

#[test]
fn expansions_agree() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
  let x: u64 = 1u64;
  twice_inc!(20u64) == 42u64 && with_x!() == 42u64 && x == 1u64 && twice!(x + 20u64) == 42u64
}
"#;

#[test]
fn expression_macros_expand_on_all_executors() {
    all_legs("all", ALL);
}

#[test]
fn unknown_macro_is_unknown_not_unexpanded() {
    rejected(
        "unknown",
        "fn main() -> i32 {\n    nope!(1u64)\n}\n",
        "UNKNOWN_MACRO",
    );
}

#[test]
fn recursive_macro_stops_at_depth_budget() {
    rejected(
        "recursive",
        "macro loopm {\n  () => { loopm!() };\n}\nfn main() -> i32 {\n    loopm!()\n}\n",
        "MACRO_DEPTH",
    );
}

#[test]
fn non_expression_body_is_macro_not_expr() {
    rejected(
        "bad_body",
        "macro bad {\n  () => { 1u64 2u64 };\n}\nfn main() -> i32 {\n    let v: u64 = bad!();\n    0i32\n}\n",
        "MACRO_NOT_EXPR",
    );
}
