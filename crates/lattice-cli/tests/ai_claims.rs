//! The three pillars of `docs/design/AI.md`, held to the tree.
//!
//! The document makes claims about what this compiler does *today*: a cost
//! clause that does not grow with its loop is refused and one that does grow is
//! still unproved, a quantified property holds over the arithmetic fragment and
//! is refused over an array read, and a matmul-shaped signature with a product
//! in its cost parses. A document that says "checked"
//! while the checker stays silent reads like an answer, so each claim has a case
//! here. When one of these starts failing, the right move is to fix
//! `docs/design/AI.md` §2 — that is the whole point: the framing is measurable.
//!
//! Measured 2026-12-29 against commit `893be66`; §2.1 re-measured after stage B
//! (D-109), when the first of its two rows became a refusal.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn check(name: &str, src: &str) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-ai-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    Command::new(BIN)
        .args(["check", p.to_str().unwrap()])
        .output()
        .expect("run lat")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// §2.1: the budget of an architecture can be *written*. Size parameters and a
/// product inside the bound parse and check.
const MATMUL_SHAPE: &str = "pub fn mm[m: Nat, k: Nat, n: Nat](a: &Arr[Arr[u64, k], m], b: &Arr[Arr[u64, n], k]) -> own Vec[u64]\n\
                            \x20 eff() cost(time <= m * k * n, work <= m * k * n, mem <= m * n)\n\
                            {\n\
                            \x20 let size = a.len();\n\
                            \x20 if size == 0u64 { Vec::new() } else { Vec::new() }\n\
                            }\n";

#[test]
fn a_budget_can_be_stated() {
    let out = check("matmul-shape", MATMUL_SHAPE);
    assert!(
        out.status.success(),
        "docs/design/AI.md §2.1 says a matmul-shaped signature with `time <= m * k * n` \
         checks clean; it no longer does — fix the document or the refusal: {}",
        text(&out)
    );
}

/// §2.1, first half of stage B: a bound that does not grow with the parameter a
/// loop runs over is now **refused** (`E4007/COST_UNBOUNDED`, D-109). This is the
/// row the document used to record as accepted.
const UNBOUNDED_BUDGET: &str =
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
fn a_bound_that_ignores_its_loop_is_refused() {
    let out = check("unbounded-budget", UNBOUNDED_BUDGET);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let t = text(&out);
    assert!(t.contains("E4007/COST_UNBOUNDED"), "{t}");
    assert!(t.contains("`time` of `sum` must grow with `n`"), "{t}");
}

/// §2.1 as settled by D-01 (2026-12-30): the unit is the §4.7 weighted Core
/// operation, and a constant declared bound below the cheapest execution —
/// calls substituted with the callee's *inferred minimum* — is refused
/// (`COST_UNDERDECLARED`). What remains unproved is the symbolic half: `sum`'s
/// `<= n` is still accepted on mention, and `main <= 10` passes even though
/// `sum(3)` really costs more than that — substitution is by minimum, never
/// by the callee's declared or actual cost.
const GROWING_BUDGET: &str =
    "pub fn sum(n: u64) -> u64 eff() cost(time <= n, work <= n, mem = 0) {\n\
     \x20 let mut i = 0u64;\n\
     \x20 let mut acc = 0u64;\n\
     \x20 while i < n {\n\
     \x20   acc = acc + i;\n\
     \x20   i = i + 1u64;\n\
     \x20 }\n\
     \x20 acc\n\
     }\n\
     pub fn main() -> u64 eff() cost(time <= MAIN_BUDGET, work <= 10, mem = 0) {\n\
     \x20 let x = sum(3u64);\n\
     \x20 x\n\
     }\n";

#[test]
fn a_call_below_the_callees_inferred_minimum_is_refused() {
    // One call to `sum` costs at least 1 + 2 (the call step plus `sum`'s
    // cheapest execution: loop entry and one guard) — `<= 2` is false for
    // every argument, even though `sum`'s own symbolic bound is unproved.
    let src = GROWING_BUDGET.replace("MAIN_BUDGET", "2");
    let out = check("growing-budget-tight", &src);
    let t = text(&out);
    assert_eq!(out.status.code(), Some(1), "{t}");
    assert!(t.contains("E4007/COST_UNDERDECLARED"), "{t}");
    assert!(t.contains("`time` of `main` must be at least 3"), "{t}");
}

#[test]
fn a_symbolic_bound_is_still_not_proved() {
    // Above the inferred minimum the constant passes on the minimum alone;
    // `sum`'s `<= n` is still accepted on mention (AI.md §2.1, D-109).
    let src = GROWING_BUDGET.replace("MAIN_BUDGET", "10");
    let out = check("growing-budget", &src);
    assert!(
        out.status.success(),
        "the symbolic half of §2.1 is unproved by design (D-109): {}",
        text(&out)
    );
}

/// §2.2: the quantifier fragment that works — arithmetic.
const QUANTIFIED_ARITHMETIC: &str = "pub fn f(x: u64) -> u64\n\
                                     \x20 ensures forall(q: u64) => q + 0 == q\n\
                                     \x20 eff() cost(time <= 2, work <= 2, mem = 0)\n\
                                     {\n\
                                     \x20 x + 1u64\n\
                                     }\n";

#[test]
fn a_quantified_arithmetic_property_is_proved() {
    let out = check("forall-arithmetic", QUANTIFIED_ARITHMETIC);
    assert!(
        out.status.success(),
        "docs/design/AI.md §2.2 says the arithmetic quantifier fragment is proved: {}",
        text(&out)
    );
}

/// §2.2: the same shape over an array *read* is refused, and the refusal shows
/// why — `p[k]` under the quantifier is a fresh unconstrained variable
/// (`#read(p,#qc0)`), so permutation invariance cannot be established today.
/// It is a refusal, not a silent `true`, which is what the document claims.
const QUANTIFIED_ARRAY: &str = "pub fn sum4(p: &Arr[u64, 4]) -> u64\n\
                                \x20 ensures forall(k: u64) => k < 4 -> ret >= p[k]\n\
                                \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
                                {\n\
                                \x20 let s = p[0] + p[1];\n\
                                \x20 let t = p[2] + p[3];\n\
                                \x20 s + t\n\
                                }\n";

#[test]
fn a_quantified_array_property_is_refused_not_accepted() {
    let out = check("forall-array", QUANTIFIED_ARRAY);
    let t = text(&out);
    assert!(
        !out.status.success(),
        "a quantified property over `Arr` was accepted: {t}"
    );
    assert!(
        t.contains("E2002/UNPROVABLE"),
        "expected the obligation to be refused as unprovable: {t}"
    );
    assert!(
        t.contains("#read"),
        "the document explains the refusal by a fresh read variable; the \
         diagnostic no longer shows one: {t}"
    );
}
