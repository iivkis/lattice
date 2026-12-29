//! `docs/AI.md` stage B, measured: a declared `time`/`work` bound that does not
//! grow with a parameter the body loops over is refused
//! (`E4007/COST_UNBOUNDED`, `DEVIATIONS.md` D-109).
//!
//! What the check decides, and what it does not, is the point of this file. A
//! cost clause is a *growth* claim, so the one thing that is false without a cost
//! model is a flat bound over an input-sized loop; everything that needs the
//! model — the unit of `time` (D-01), the constant term, a call's cost inside its
//! caller — is still accepted, and the "accepted" cases below are there so a
//! later stage cannot make the boundary move silently in either direction.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn check(name: &str, src: &str) -> Output {
    let dir: PathBuf =
        lattice_tool::scratch::base().join(format!("lat-cost-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    run_check(&p)
}

fn run_check(p: &Path) -> Output {
    Command::new(BIN)
        .args(["check", p.to_str().unwrap()])
        .output()
        .expect("run lat check")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// Every refusal in `out`, as `E4007/COST_UNBOUNDED` lines.
fn refusals(out: &str) -> Vec<&str> {
    out.lines()
        .filter(|l| l.contains("E4007/COST_UNBOUNDED"))
        .collect()
}

fn r_count(out: &str) -> usize {
    refusals(out).len()
}

const WHILE_OVER_N: &str =
    "pub fn sum(n: u64) -> u64 eff() cost(time <= 1, work <= 1, mem = 0) {\n\
                            \x20 let mut i = 0u64;\n\
                            \x20 let mut acc = 0u64;\n\
                            \x20 while i < n {\n\
                            \x20   acc = acc + i;\n\
                            \x20   i = i + 1u64;\n\
                            \x20 }\n\
                            \x20 acc\n\
                            }\n";

#[test]
fn a_while_over_a_parameter_refuses_a_flat_bound() {
    let o = check("while-flat", WHILE_OVER_N);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    let r = refusals(&t);
    // `time` and `work` are growth claims; `mem = 0` is not a claim about growth
    // and is not refused by this rule.
    assert_eq!(r.len(), 2, "time and work, nothing else:\n{t}");
    assert!(t.contains("`time` of `sum` must grow with `n`"), "{t}");
    assert!(t.contains("`work` of `sum` must grow with `n`"), "{t}");
    assert!(t.contains("CE: n = 1000"), "the CE names a witness:\n{t}");
}

const FOR_OVER_N: &str = "pub fn total(n: u64) -> u64\n\
                          \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
                          {\n\
                          \x20 let s = for i in 0..n with (acc = 0) {\n\
                          \x20   if i < n { acc = acc + 1; }\n\
                          \x20 };\n\
                          \x20 s\n\
                          }\n";

#[test]
fn a_for_over_a_parameter_refuses_a_flat_bound() {
    let o = check("for-flat", FOR_OVER_N);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert_eq!(r_count(&t), 2, "{t}");
    assert!(t.contains("`time` of `total` must grow with `n`"), "{t}");
}

const FOLD_OVER_N: &str = "pub fn sum_to(n: u64) -> u64\n\
                           \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
                           {\n\
                           \x20 fold (i = 0, acc = 0)\n\
                           \x20   meas(n - i, LINEAR) inv(i <= n) init by lia\n\
                           \x20 {\n\
                           \x20   if i < n { next i = i + 1, acc = acc + 1; } else { done acc; }\n\
                           \x20 }\n\
                           }\n";

#[test]
fn a_fold_over_a_parameter_refuses_a_flat_bound() {
    let o = check("fold-flat", FOLD_OVER_N);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert_eq!(r_count(&t), 2, "{t}");
    assert!(t.contains("`time` of `sum_to` must grow with `n`"), "{t}");
}

const RECURSION: &str = "pub fn count(n: u64) -> u64\n\
                         \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
                         {\n\
                         \x20 if n == 0u64 { 0u64 } else { 1u64 + count(n - 1u64) }\n\
                         }\n";

#[test]
fn a_recursive_call_over_a_parameter_refuses_a_flat_bound() {
    let o = check("recursion-flat", RECURSION);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert_eq!(r_count(&t), 2, "{t}");
    assert!(t.contains("`time` of `count` must grow with `n`"), "{t}");
}

/// The definition of the check, in one case: the bound names the parameter, so
/// the growth claim is not refuted here even though nothing measures the body.
#[test]
fn a_bound_that_grows_with_the_parameter_is_accepted() {
    let src = WHILE_OVER_N.replace(
        "cost(time <= 1, work <= 1, mem = 0)",
        "cost(time <= n, work <= n, mem = 0)",
    );
    let o = check("while-growing", &src);
    assert!(o.status.success(), "{}", text(&o));
}

/// A loop whose trip count is a constant is not parameter growth: the flat bound
/// may still be wrong by a constant factor, but that is the cost model's job
/// (D-01), not this rule's.
#[test]
fn a_constant_loop_is_not_refused() {
    let src = "pub fn four() -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {\n\
               \x20 let mut i = 0u64;\n\
               \x20 while i < 4u64 { i = i + 1u64; }\n\
               \x20 i\n\
               }\n";
    let o = check("constant-loop", src);
    assert!(o.status.success(), "{}", text(&o));
}

/// `mem` is a peak, not a growth curve: a flat byte budget over a loop is a
/// legitimate claim and this rule leaves it alone.
#[test]
fn a_flat_mem_budget_over_a_parameter_loop_is_accepted() {
    let src = WHILE_OVER_N.replace(
        "cost(time <= 1, work <= 1, mem = 0)",
        "cost(time <= n, work <= n, mem <= 65536)",
    );
    let o = check("mem-flat", &src);
    assert!(o.status.success(), "{}", text(&o));
}

/// §4.6: a `stream fn` step carries a *budget* the executor enforces
/// (`STEP_BUDGET`), not an asymptotic claim, so a flat number over a loop is the
/// documented shape (§14.9) and stays legal.
#[test]
fn a_stream_step_budget_is_not_an_asymptotic_claim() {
    let src = "pub stream fn step(n: u64) -> u64\n\
               \x20 state()\n\
               \x20 inv true\n\
               \x20 eff() cost(time <= 500000, work <= 500000, mem <= 131072)\n\
               {\n\
               \x20 let mut i = 0u64;\n\
               \x20 while i < n { i = i + 1u64; }\n\
               \x20 i\n\
               }\n";
    let o = check("stream-budget", src);
    assert!(o.status.success(), "{}", text(&o));
}

/// §2.1's matmul shape: a product in the bound parses and checks, and the body
/// here has no loop, so nothing is refused. The *instantiation* half of stage B
/// (`mm` checked at concrete `m`/`k`/`n`) is not implemented — D-109.
#[test]
fn a_matmul_shaped_bound_still_checks() {
    let src = "pub fn mm[m: Nat, k: Nat, n: Nat](a: &Arr[Arr[u64, k], m], b: &Arr[Arr[u64, n], k]) -> own Vec[u64]\n\
               \x20 eff() cost(time <= m * k * n, work <= m * k * n, mem <= m * n)\n\
               {\n\
               \x20 let size = a.len();\n\
               \x20 if size == 0u64 { Vec::new() } else { Vec::new() }\n\
               }\n";
    let o = check("matmul-shape", src);
    assert!(o.status.success(), "{}", text(&o));
}

/// A `while` whose measure is the parameter while the *condition* is a constant:
/// the measure is the trip count, so the loop is still input-sized.
#[test]
fn a_declared_measure_decides_the_trip_count() {
    let src = "pub fn drain(n: u64) -> u64\n\
               \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
               {\n\
               \x20 let mut i = 0u64;\n\
               \x20 while i < 1000000u64 meas(n - i, i) {\n\
               \x20   i = i + 1u64;\n\
               \x20 }\n\
               \x20 i\n\
               }\n";
    let o = check("measure-flat", src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E4007/COST_UNBOUNDED"), "{t}");
}

/// The documented escape: a `requires` clause mentioning the parameter leaves the
/// question to the solver, even when the clause bounds nothing (D-109).
#[test]
fn a_contracted_parameter_is_left_to_the_solver() {
    let src = WHILE_OVER_N.replace("eff()", "requires n >= 0\n  eff()");
    let o = check("contracted", &src);
    assert!(o.status.success(), "documented in D-109: {}", text(&o));
}

/// The header of a step function is not the only place a budget is written: a
/// capability trait's axiom cost is a constant triple for any argument.
#[test]
fn a_capability_axiom_cost_is_not_a_body_bound() {
    let src = "trait Store eff() cost(time <= 300000, work <= 300000, mem <= 65536) {\n\
               \x20 fn get(&self, n: u64) -> u64;\n\
               }\n";
    let o = check("trait-axiom", src);
    assert!(o.status.success(), "{}", text(&o));
}
