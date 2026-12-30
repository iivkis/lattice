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

/// §2.1, second half: the bound is still **not proved**. A bound that mentions
/// the parameter passes on that mention alone — the body is not measured, and a
/// call's declared cost is not substituted into the caller. When body cost is
/// derived, this test fails and the section must lose the sentence.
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
     pub fn main() -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {\n\
     \x20 let x = sum(3u64);\n\
     \x20 x\n\
     }\n";

#[test]
fn a_growing_bound_is_not_proved_yet() {
    let out = check("growing-budget", GROWING_BUDGET);
    assert!(
        out.status.success(),
        "docs/design/AI.md §2.1 records that a `cost` which mentions the parameter is \
         accepted without proof, and that a call's cost is not substituted. If \
         that changed, the document is out of date (and the news is good): {}",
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
