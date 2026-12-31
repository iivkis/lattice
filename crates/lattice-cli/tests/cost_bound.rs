//! `docs/design/AI.md` stage B, measured: a declared `time`/`work` bound that does not
//! grow with a parameter the body loops over is refused
//! (`E4007/COST_UNBOUNDED`, `DEVIATIONS.md` D-109).
//!
//! What the check decides, and what it does not, is the point of this file. A
//! cost clause is a *growth* claim, so the one thing that is false without a cost
//! model is a flat bound over an input-sized loop. Since 2026-12-30 the unit is
//! settled (D-01: weighted Core operations, §4.7 — not erased LIR instructions),
//! and the constant fragment is refused too: a constant declared bound below
//! the cheapest execution of the lowered body, calls substituted with inferred
//! minima, is `E4007/COST_UNDERDECLARED`. What remains accepted unmeasured —
//! symbolic bounds (`mm` on dimension instances), loop bodies the cheapest path
//! skips, `mem` peaks — is pinned below so a later stage cannot make the
//! boundary move silently in either direction.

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

fn view(name: &str, src: &str) -> String {
    let dir: PathBuf =
        lattice_tool::scratch::base().join(format!("lat-cost-view-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    let o = Command::new(BIN)
        .args(["view", path.to_str().unwrap()])
        .output()
        .expect("run lat view");
    text(&o)
}

/// The `fn <name>(…)` line of `lat view`, for cost assertions.
fn view_line(out: &str, name: &str) -> String {
    out.lines()
        .find(|l| l.starts_with(&format!("fn {name}(")))
        .unwrap_or_else(|| panic!("no view line for {name}: {out}"))
        .to_string()
}

/// The integer in `dim <= N` on a view line (bounds here are constants).
fn view_const(line: &str, dim: &str) -> i64 {
    let at = line
        .find(&format!("{dim} <= "))
        .unwrap_or_else(|| panic!("no `{dim}` bound on view line: {line}"));
    let rest = &line[at + dim.len() + 4..];
    rest.split(|c: char| !c.is_ascii_digit())
        .next()
        .unwrap()
        .parse()
        .unwrap()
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
/// *growth* question to the solver, even when the clause bounds nothing
/// (D-109). The bound here is generous, so the constant-minimum rule
/// (`COST_UNDERDECLARED`) stays silent too; the next test pins that the escape
/// was only ever about growth.
#[test]
fn a_contracted_parameter_is_left_to_the_solver() {
    let src = WHILE_OVER_N
        .replace("eff()", "requires n >= 0\n  eff()")
        .replace(
            "cost(time <= 1, work <= 1, mem = 0)",
            "cost(time <= 100, work <= 100, mem = 0)",
        );
    let o = check("contracted", &src);
    assert!(o.status.success(), "documented in D-109: {}", text(&o));
}

/// The escape is about growth, not about constants: with `requires n >= 0` the
/// flat bound draws no `COST_UNBOUNDED`, but the cheapest execution (loop
/// entry plus one guard evaluation) already exceeds `<= 1`, and that refusal
/// does not consult contracts at all (D-01, 2026-12-30).
#[test]
fn a_contracted_parameter_does_not_silence_the_minimum() {
    let src = WHILE_OVER_N.replace("eff()", "requires n >= 0\n  eff()");
    let o = check("contracted-min", &src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(!t.contains("COST_UNBOUNDED"), "{t}");
    assert!(t.contains("E4007/COST_UNDERDECLARED"), "{t}");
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

/// §4.7 conformance of declared costs: a trait method's bound is the contract
/// boundary, so an impl's declared bound may narrow it but never widen it
/// (`E4007/COST_EXCEEDS_TRAIT`). The probe shapes are the trait/impl pairs
/// `lat check` accepted before this existed.
fn trait_program(impl_cost: &str) -> String {
    format!(
        "pub trait T {{\n  fn m(&self, n: u64) -> u64\n    eff() cost(time <= 10, work <= 10, mem = 0);\n}}\n\npub struct P {{ pub x: u64 }}\n\nimpl T for P {{\n  fn m(&self, n: u64) -> u64\n    {impl_cost}\n  {{\n    self.x\n  }}\n}}\n\npub fn main() -> i64\n  eff() cost(time <= 1000, work <= 1000, mem <= 1000)\n{{\n  P {{ x: 3u64 }}.m(1u64) as i64\n}}\n"
    )
}

#[test]
fn an_impl_bound_wider_than_the_trait_bound_is_refused() {
    let o = check(
        "impl-wider",
        &trait_program("eff() cost(time <= 20, work <= 10, mem = 0)"),
    );
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("`time`"), "{out}");
}

#[test]
fn an_eq_trait_bound_refuses_a_wider_le_impl_bound() {
    // `mem = 0` in the trait; the impl's `mem <= 4` admits allocations the
    // trait never promised. `=` reads as its upper bound in the comparison.
    let o = check(
        "impl-wider-mem",
        &trait_program("eff() cost(time <= 10, work <= 10, mem <= 4)"),
    );
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("`mem`"), "{out}");
}

#[test]
fn an_impl_bound_equal_to_or_narrower_than_the_trait_is_accepted() {
    for (tag, cost) in [
        ("impl-equal", "eff() cost(time <= 10, work <= 10, mem = 0)"),
        (
            "impl-narrower",
            "eff() cost(time <= 5, work <= 10, mem = 0)",
        ),
        (
            "impl-eq-under-le",
            "eff() cost(time = 10, work <= 10, mem = 0)",
        ),
    ] {
        let o = check(tag, &trait_program(cost));
        assert!(o.status.success(), "{tag}: {}", text(&o));
    }
    // And the accepted program still runs to its answer.
    let src = trait_program("eff() cost(time <= 10, work <= 10, mem = 0)");
    let dir: PathBuf =
        lattice_tool::scratch::base().join(format!("lat-cost-run-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join("p.lat");
    std::fs::write(&p, &src).unwrap();
    let run = Command::new(BIN)
        .args(["run", p.to_str().unwrap()])
        .output()
        .expect("run lat");
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "3");
}

#[test]
fn an_impl_without_a_cost_is_accepted_in_the_open_profile() {
    // Omission is the corpus-wide norm (every derived impl omits), so the
    // open profile leaves it alone — the strict sibling below is where the
    // declaration is demanded.
    let o = check("impl-no-cost-open", &trait_program("eff()"));
    assert!(o.status.success(), "{}", text(&o));
}

/// A one-file project whose manifest carries the given `[quality]` lines:
/// `lat check` locates the manifest upward from the file (SPEC §1.2).
fn project(tag: &str, quality_toml: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-cost-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        format!("[package]\nname = \"t\"\nedition = \"3.0.6\"\n\n[quality]\n{quality_toml}\n"),
    )
    .unwrap();
    let p = dir.join("p.lat");
    std::fs::write(&p, src).unwrap();
    p
}

#[test]
fn strict_requires_the_impl_to_declare_what_the_trait_declares() {
    // COST-AUTO §4: strict wants the dimension *resolved* — declared or
    // synthesised. A body the synthesiser cannot price (a loop with no
    // readable measure) is therefore still IMPL_COST_MISSING.
    let src = trait_program("eff()").replace(
        "    self.x\n  }\n}",
        "    let mut i = 0u64;\n    while i < n { i = i + 1u64; }\n    i\n  }\n}",
    );
    let p = project("strict-impl-missing", "providers = \"strict\"", &src);
    let out = text(&run_check(&p));
    assert!(out.contains("E4007/IMPL_COST_MISSING"), "{out}");
    assert!(out.contains("`time`"), "{out}");
}

#[test]
fn strict_accepts_an_impl_whose_bound_synthesises() {
    // The trivially-priced body (`self.x`) synthesises a constant bound, so
    // under strict the dimension resolves without a declaration.
    let p = project(
        "strict-impl-synthesised",
        "providers = \"strict\"",
        &trait_program("eff()"),
    );
    let o = run_check(&p);
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn strict_accepts_a_derived_impl_that_declares_no_cost() {
    // The exemption is not a loophole for hand-written code: a derived impl's
    // bounds are synthesised by the generator and checked per §12.2, so
    // demanding a written declaration from it would demand text the
    // programmer never wrote.
    let src = "#[derive(Clone)]\npub struct S { pub x: u64 }\npub fn main() -> i64\n  eff() cost(time <= 64, work <= 64, mem = 0)\n{\n  let s = S { x: 7u64 };\n  let t = s.clone();\n  if t.x == 7u64 { 0 } else { 1 }\n}\n";
    let p = project("strict-derived", "providers = \"strict\"", src);
    let o = run_check(&p);
    assert!(o.status.success(), "{}", text(&o));
}

#[test]
fn a_symbolic_impl_bound_wider_than_the_trait_is_refused() {
    // Linear symbolic bounds are compared coefficient-wise over independent
    // atoms (Block 4): `20 * n` under a trait's `10 * n` is a widening the
    // literal-only pass of Block 3 could not see.
    let src = "pub trait T {\n  fn m(&self, n: u64) -> u64\n    eff() cost(time <= 10 * n, work <= 10, mem = 0);\n}\n\npub struct P { pub x: u64 }\n\nimpl T for P {\n  fn m(&self, n: u64) -> u64\n    eff() cost(time <= 20 * n, work <= 10, mem = 0)\n  {\n    self.x\n  }\n}\n\npub fn main() -> i64\n  eff() cost(time <= 1000, work <= 1000, mem <= 1000)\n{\n  P { x: 3u64 }.m(1u64) as i64\n}\n";
    let o = check("impl-symbolic-wider", src);
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("outgrows"), "{out}");
}

#[test]
fn a_symbolic_impl_bound_that_fits_is_accepted() {
    // `8 * (n + 1)` inside the trait's `8 * (n + 2)`: constant and
    // coefficient both fit. The identical text fits trivially.
    for (tag, impl_cost) in [
        (
            "impl-symbolic-fits",
            "eff() cost(time <= 8 * (n + 1), work <= 10, mem = 0)",
        ),
        (
            "impl-symbolic-equal",
            "eff() cost(time <= 8 * (n + 2), work <= 10, mem = 0)",
        ),
    ] {
        let src = format!(
            "pub trait T {{\n  fn m(&self, n: u64) -> u64\n    eff() cost(time <= 8 * (n + 2), work <= 10, mem = 0);\n}}\n\npub struct P {{ pub x: u64 }}\n\nimpl T for P {{\n  fn m(&self, n: u64) -> u64\n    {impl_cost}\n  {{\n    self.x\n  }}\n}}\n\npub fn main() -> i64\n  eff() cost(time <= 1000, work <= 1000, mem <= 1000)\n{{\n  P {{ x: 3u64 }}.m(1u64) as i64\n}}\n"
        );
        let o = check(tag, &src);
        assert!(o.status.success(), "{tag}: {}", text(&o));
    }
}

#[test]
fn a_literal_impl_bound_can_exceed_a_symbolic_trait_at_zero() {
    // The trait promises `time <= 10 * n` — zero at `n = 0`. A literal
    // impl claim of 20 admits more than that at zero inputs, so the
    // constant margin alone witnesses the widening.
    let src = "pub trait T {\n  fn m(&self, n: u64) -> u64\n    eff() cost(time <= 10 * n, work <= 10, mem = 0);\n}\n\npub struct P { pub x: u64 }\n\nimpl T for P {\n  fn m(&self, n: u64) -> u64\n    eff() cost(time <= 20, work <= 10, mem = 0)\n  {\n    self.x\n  }\n}\n\npub fn main() -> i64\n  eff() cost(time <= 1000, work <= 1000, mem <= 1000)\n{\n  P { x: 3u64 }.m(1u64) as i64\n}\n";
    let o = check("impl-literal-under-symbolic", src);
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("zero inputs"), "{out}");
}

#[test]
fn parameters_match_by_position_not_by_name() {
    // The impl spells the parameter `count`, the trait `n`. Atoms are keyed
    // by position, so `20 * count` is still measured against `10 * n` —
    // and `10 * count` still fits `10 * n`.
    let mk = |impl_cost: &str| {
        format!(
            "pub trait T {{\n  fn m(&self, n: u64) -> u64\n    eff() cost(time <= 10 * n, work <= 10, mem = 0);\n}}\n\npub struct P {{ pub x: u64 }}\n\nimpl T for P {{\n  fn m(&self, count: u64) -> u64\n    {impl_cost}\n  {{\n    self.x\n  }}\n}}\n\npub fn main() -> i64\n  eff() cost(time <= 1000, work <= 1000, mem <= 1000)\n{{\n  P {{ x: 3u64 }}.m(1u64) as i64\n}}\n"
        )
    };
    let wider = check(
        "impl-renamed-wider",
        &mk("eff() cost(time <= 20 * count, work <= 10, mem = 0)"),
    );
    let out = text(&wider);
    assert!(!wider.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    let fits = check(
        "impl-renamed-fits",
        &mk("eff() cost(time <= 10 * count, work <= 10, mem = 0)"),
    );
    assert!(fits.status.success(), "{}", text(&fits));
}

/// §4.7, Block 7 (DEVIATIONS D-119): the comparison expands products to
/// polynomials and decides the linear case under both sides' `requires`
/// clauses. A refusal still needs a witness — a verified countermodel the
/// requires admit, or a ray — never a coefficient guess.
fn trait_program_req(
    params: &str,
    trait_req: Option<&str>,
    trait_cost: &str,
    impl_req: Option<&str>,
    impl_cost: &str,
) -> String {
    let tr = trait_req.map_or(String::new(), |r| format!("    requires {r}\n"));
    let ir = impl_req.map_or(String::new(), |r| format!("    requires {r}\n"));
    format!(
        "pub trait T {{\n  fn m({params}) -> u64\n{tr}    eff() cost(time <= {trait_cost}, work <= 10, mem = 0);\n}}\n\npub struct P {{ pub x: u64 }}\n\nimpl T for P {{\n  fn m({params}) -> u64\n{ir}    eff() cost(time <= {impl_cost}, work <= 10, mem = 0)\n  {{\n    self.x\n  }}\n}}\n"
    )
}

const AB: &str = "&self, a: u64, b: u64";
const N1: &str = "&self, n: u64";

#[test]
fn a_requires_clause_saves_a_correlated_linear_bound() {
    // `2a` against `a + b` refuses coefficient-wise (Block 4's named false
    // refuse); under `a <= b` it fits on every admitted input.
    let o = check(
        "req-saves",
        &trait_program_req(AB, None, "a + b", Some("a <= b"), "2 * a"),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn the_trait_side_requires_clause_saves_it_too() {
    let o = check(
        "req-trait-side",
        &trait_program_req(AB, Some("a <= b"), "a + b", None, "2 * a"),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn a_requires_excluding_zero_inputs_kills_the_constant_witness() {
    // `5n + 100` against `10n` has a constant margin at zero — and `n >= 100`
    // excludes zero; there `5n + 100 <= 10n` holds.
    let o = check(
        "req-kills-zero",
        &trait_program_req(N1, None, "10 * n", Some("n >= 100"), "5 * n + 100"),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn a_requires_that_admits_an_exceeding_input_refuses_with_the_countermodel() {
    // Same pair under `n >= 1`: `n = 1` is admitted and exceeds (105 > 10),
    // so the refusal names the verified point, not a margin at inputs the
    // requires exclude.
    let o = check(
        "req-countermodel",
        &trait_program_req(N1, None, "10 * n", Some("n >= 1"), "5 * n + 100"),
    );
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("requires admitted"), "{out}");
    assert!(out.contains("n = 1"), "{out}");
}

#[test]
fn a_too_weak_requires_refuses_with_a_countermodel() {
    // `a <= 100 * b` does not cover `2a <= a + b`: at `a = 2, b = 1` the
    // impl bound admits one unit the trait never promised.
    let o = check(
        "req-too-weak",
        &trait_program_req(AB, None, "a + b", Some("a <= 100 * b"), "2 * a"),
    );
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("exceeds the trait bound by"), "{out}");
}

#[test]
fn equal_quadratic_bounds_agree_after_expansion() {
    // Block 4 atomised the product whole and refused this equal pair.
    let o = check(
        "quad-equal",
        &trait_program_req(N1, None, "(n + 1) * (n + 1)", None, "n * n + 2 * n + 1"),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn a_wider_quadratic_bound_is_refused_along_the_ray() {
    let o = check(
        "quad-wider",
        &trait_program_req(N1, None, "n * n + 10", None, "2 * n * n"),
    );
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("n unbounded"), "{out}");
    assert!(out.contains("outgrows"), "{out}");
}

#[test]
fn a_correlated_quadratic_fit_is_not_refused() {
    // `2n <= n*n + 1` for every `n >= 0`; a coefficient-wise reading of the
    // monomials would refuse the `n` term outright.
    let o = check(
        "quad-correlated-fit",
        &trait_program_req(N1, None, "n * n + 1", None, "2 * n"),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn a_quadratic_widening_under_a_bounding_requires_is_accepted() {
    // `2 * n * n` widens `n * n + 10` in general, but `n <= 3` bounds the
    // ray the refusal would ride on (at `n = 3`: 18 <= 19).
    let o = check(
        "quad-bounded",
        &trait_program_req(N1, None, "n * n + 10", Some("n <= 3"), "2 * n * n"),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn a_mixed_quadratic_widening_is_refused_along_the_diagonal() {
    // `(a + b)^2` against `a^2 + b^2 + 1`: no axis ray exceeds (the `2ab`
    // term vanishes on both), the diagonal does.
    let o = check(
        "quad-diagonal",
        &trait_program_req(AB, None, "a * a + b * b + 1", None, "(a + b) * (a + b)"),
    );
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("unbounded together"), "{out}");
}

#[test]
fn a_tied_atom_is_not_sent_to_infinity() {
    // `5 * (n % 2)` never exceeds `10`: the `%` atom is tied to `n` and
    // bounded by it, so no ray or countermodel may treat it as free
    // (Block 4 refused this pair on the atom's coefficient).
    let o = check(
        "tied-atom",
        &trait_program_req(N1, None, "10", None, "5 * (n % 2)"),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn an_opaque_requires_no_longer_refuses_a_bound_it_saves() {
    // Block 11 flips Block 7's pin: the disjunctive requires is opaque to
    // the lineariser, but the comparison no longer falls back to a
    // hypothesis-free ray. `a <= b || a == 0` admits no exceeding input —
    // every candidate point is either excluded by the clauses or fits —
    // so the pair passes instead of the false refusal Block 4 made here.
    let o = check(
        "req-opaque-saves",
        &trait_program_req(AB, None, "a + b", Some("a <= b || a == 0u64"), "2 * a"),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn an_opaque_requires_that_admits_the_witness_still_refuses() {
    // Same shape, other disjunct: `a >= 100` admits axis points where `2a`
    // exceeds `a + b`, and the verified point (a = 512, b = 0 on the
    // ladder) refuses with the countermodel message, never a ray guess.
    let o = check(
        "req-opaque-refuses",
        &trait_program_req(AB, Some("a <= b || a >= 100u64"), "a + b", None, "2 * a"),
    );
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("requires admitted"), "{out}");
    assert!(out.contains("a = 512"), "{out}");
}

#[test]
fn a_readable_conjunct_beside_an_opaque_one_still_saves_the_bound() {
    // Conjunct-wise reading (Block 11): the disjunctive conjunct cannot
    // linearise and drops out of the hypotheses, but `a <= 100` alone
    // entails `2a <= 200` — acceptance rides on the readable subset.
    // (A nonlinear comparison never reaches this pass at all: the
    // contract fragment refuses it with `E2002/UNPROVABLE` first.)
    let o = check(
        "req-mixed-saves",
        &trait_program_req(
            AB,
            None,
            "200",
            Some("(a <= 100u64) && (a == b || a == 0u64)"),
            "2 * a",
        ),
    );
    let out = text(&o);
    assert!(o.status.success(), "{out}");
}

#[test]
fn an_opaquely_admitted_zero_input_refuses_at_zero() {
    // The disjunction admits `n = 0`, where the constant margin exceeds:
    // the refusal is the verified zero point, not a hypothesis-free ray.
    let o = check(
        "req-opaque-zero",
        &trait_program_req(
            N1,
            Some("n == 0u64 || n >= 5u64"),
            "10 * n",
            None,
            "5 * n + 100",
        ),
    );
    let out = text(&o);
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("E4007/COST_EXCEEDS_TRAIT"), "{out}");
    assert!(out.contains("zero inputs"), "{out}");
    assert!(out.contains("requires admitted"), "{out}");
}

/// §4.7 unit (D-01, 2026-12-30): twenty additions are twenty weighted Core
/// operations on every path, so `<= 2` is false for every argument — no loop,
/// no growth claim needed. This is the straight-line half of stage B.
#[test]
fn a_straight_line_body_below_the_declared_constant_is_refused() {
    let mut body = String::from("x");
    for _ in 0..20 {
        body.push_str(" + 1u64");
    }
    let src = format!(
        "pub fn spin(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {{ {body} }}\n"
    );
    let o = check("straight-lie", &src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E4007/COST_UNDERDECLARED"), "{t}");
    assert!(t.contains("`time` of `spin` must be at least 20"), "{t}");
    assert!(t.contains("`work` of `spin` must be at least 20"), "{t}");
}

/// Call substitution by inferred minimum (not by the callee's declaration):
/// `light` declares less than one call to `heavy` certainly costs, so the
/// refusal names `light` even though `heavy`'s own bookkeeping is honest.
#[test]
fn a_call_below_the_callees_minimum_is_refused() {
    let mut body = String::from("x");
    for _ in 0..30 {
        body.push_str(" + 1u64");
    }
    let src = format!(
        "pub fn heavy(x: u64) -> u64 eff() cost(time <= 100, work <= 100, mem = 0) {{ {body} }}\n\
         pub fn light(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {{ heavy(x) + 1u64 }}\n"
    );
    let o = check("call-lie", &src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E4007/COST_UNDERDECLARED"), "{t}");
    assert!(t.contains("`time` of `light` must be at least"), "{t}");
    assert!(!t.contains("`time` of `heavy`"), "{t}");
}

/// The other direction must not move either: a constant bound at or above the
/// inferred minimum is accepted, and a symbolic bound is still not measured
/// here (the instance half of stage B is D-109's remainder).
#[test]
fn an_honest_constant_bound_passes() {
    let src =
        "pub fn two(x: u64) -> u64 eff() cost(time <= 10, work <= 10, mem = 0) { x + 1u64 }\n";
    let o = check("honest-constant", src);
    assert!(o.status.success(), "{}", text(&o));
}

// ---------------------------------------------------------------------------
// COST-AUTO Phase B: synthesis. An omitted dimension (or `<= auto`) is
// derived by worst-path synthesis over the lowered body and materialised
// into the Core cost; `= auto` is refused; a boundary that stays ⊤ is
// E4008; derived impl bounds are judged against their traits.
// ---------------------------------------------------------------------------

const SUM_LOOP: &str = "pub fn sum(n: u64) -> u64\n\
                        \x20 requires n <= 1000\n\
                        \x20 {eff}\n\
                        {\n\
                        \x20 let mut i = 0u64;\n\
                        \x20 let mut acc = 0u64;\n\
                        \x20 while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {\n\
                        \x20   acc = acc + i;\n\
                        \x20   i = i + 1u64;\n\
                        \x20 }\n\
                        \x20 acc\n\
                        }\n";

#[test]
fn an_omitted_cost_is_synthesised_from_the_measure() {
    let src = SUM_LOOP.replace("{eff}", "eff()");
    let o = check("synth-omitted", &src);
    assert!(o.status.success(), "{}", text(&o));
    let line = view_line(&view("synth-omitted", &src), "sum");
    assert!(&line.contains("cost(time <="), "{line}");
    assert!(
        view_const(&line, "time") > 1000,
        "the loop is priced: {line}"
    );
    assert_eq!(
        view_const(&line, "mem"),
        0,
        "no allocation, no bytes: {line}"
    );
}

#[test]
fn le_auto_is_synthesised_and_never_survives_into_core() {
    let src = SUM_LOOP.replace(
        "{eff}",
        "eff() cost(time <= auto, work <= auto, mem <= auto)",
    );
    let line = view_line(&view("synth-le-auto", &src), "sum");
    assert!(&line.contains("cost(time <="), "{line}");
    assert!(
        !&line.contains("auto"),
        "the word itself must not materialise: {line}"
    );
}

#[test]
fn eq_auto_is_refused_at_the_token() {
    let src = "pub fn f(x: u64) -> u64 eff() cost(time = auto) { x }\n";
    let o = check("synth-eq-auto", src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E1002"), "{t}");
    assert!(t.contains("`<= auto`"), "{t}");
}

#[test]
fn an_export_whose_measure_does_not_read_is_e4008() {
    let src = "#[export(\"drain\")]\n\
               pub fn drain(n: u64) -> u64\n\
               \x20 eff()\n\
               {\n\
               \x20 let mut i = 0u64;\n\
               \x20 while i < n { i = i + 1u64; }\n\
               \x20 i\n\
               }\n";
    let o = check("synth-export-top", src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E4008/COST_UNDERIVABLE"), "{t}");
    assert!(t.contains("`drain`"), "{t}");
}

#[test]
fn recursion_without_a_declared_bound_anywhere_stays_silent_top() {
    // A private/app function with no derivable bound claims nothing: no
    // E4008 (not a boundary), no materialised number.
    let src = "pub fn fib(n: u64) -> u64\n\
               \x20 requires n <= 90\n\
               \x20 eff()\n\
               {\n\
               \x20 if n <= 1u64 { n } else { fib(n - 1u64) + fib(n - 2u64) }\n\
               }\n";
    let o = check("synth-rec-top", src);
    assert!(o.status.success(), "{}", text(&o));
    let line = view_line(&view("synth-rec-top", src), "fib");
    assert!(
        !&line.contains("cost("),
        "nothing derived, nothing claimed: {line}"
    );
}

fn trait_loop(trait_cost: &str) -> String {
    format!(
        "pub trait T {{\n\
         \x20 fn m(&self, n: u64) -> u64\n\
         \x20   eff() cost({trait_cost});\n\
         }}\n\
         pub struct P {{ pub x: u64 }}\n\
         impl T for P {{\n\
         \x20 fn m(&self, n: u64) -> u64\n\
         \x20   requires n <= 900\n\
         \x20   eff()\n\
         \x20 {{\n\
         \x20   let mut i = 0u64;\n\
         \x20   let mut acc = 0u64;\n\
         \x20   while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {{\n\
         \x20     acc = acc + i;\n\
         \x20     i = i + 1u64;\n\
         \x20   }}\n\
         \x20   acc + self.x\n\
         \x20 }}\n\
         }}\n"
    )
}

#[test]
fn a_synthesised_impl_bound_wider_than_the_trait_is_refused() {
    let src = trait_loop("time <= 10, work <= 10, mem = 0");
    let o = check("synth-trait-wide", &src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E4007/COST_EXCEEDS_TRAIT"), "{t}");
    assert!(t.contains("`time` of `P::m` must fit"), "{t}");
}

#[test]
fn a_synthesised_impl_bound_inside_the_trait_passes() {
    let src = trait_loop("time <= 100000, work <= 100000, mem = 0");
    let o = check("synth-trait-fits", &src);
    assert!(o.status.success(), "{}", text(&o));
    let line = view_line(&view("synth-trait-fits", &src), "P::m");
    assert!(
        &line.contains("cost(time <="),
        "derived, then checked: {line}"
    );
}

#[test]
fn a_trait_method_without_a_declared_bound_is_e4008() {
    // A trait method has no body to synthesise from.
    let src = "pub trait T {\n\
               \x20 fn m(&self, n: u64) -> u64\n\
               \x20   eff();\n\
               }\n\
               pub struct P { pub x: u64 }\n\
               impl T for P {\n\
               \x20 fn m(&self, n: u64) -> u64 eff() { self.x }\n\
               }\n";
    let o = check("synth-trait-method", src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E4008/COST_UNDERIVABLE"), "{t}");
    assert!(t.contains("trait method `m`"), "{t}");
}

#[test]
fn par_time_is_the_dearest_lane_not_the_sum() {
    let src = "pub fn lane(n: u64) -> u64\n\
               \x20 requires n <= 100\n\
               \x20 eff()\n\
               {\n\
               \x20 let mut i = 0u64;\n\
               \x20 let mut acc = 0u64;\n\
               \x20 while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {\n\
               \x20   acc = acc + i;\n\
               \x20   i = i + 1u64;\n\
               \x20 }\n\
               \x20 acc\n\
               }\n\
               pub fn both(n: u64) -> u64\n\
               \x20 requires n <= 100\n\
               \x20 eff()\n\
               {\n\
               \x20 let (a, b) = par { let a = lane(n); || let b = lane(n); };\n\
               \x20 a + b\n\
               }\n";
    let o = check("synth-par", src);
    assert!(o.status.success(), "{}", text(&o));
    let line = view_line(&view("synth-par", src), "both");
    let time = view_const(&line, "time");
    let work = view_const(&line, "work");
    assert!(time < work, "parallel time < total work: {line}");
    assert!(time >= 1024, "the spawn axiom is in there: {line}");
}

// ── Phase C: `span` (opt-in critical path) and the `mem` peak algebra ──

#[test]
fn span_is_the_critical_path_and_materialises_only_where_written() {
    let src = "fn lane(n: u64) -> u64\n\
               \x20 requires n <= 100\n\
               \x20 eff()\n\
               {\n\
               \x20 let mut i = 0u64;\n\
               \x20 let mut acc = 0u64;\n\
               \x20 while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {\n\
               \x20   acc = acc + i;\n\
               \x20   i = i + 1u64;\n\
               \x20 }\n\
               \x20 acc\n\
               }\n\
               pub fn both(n: u64) -> u64\n\
               \x20 requires n <= 100\n\
               \x20 eff()\n\
               \x20 cost(span <= auto)\n\
               {\n\
               \x20 let (a, b) = par { let a = lane(n); || let b = lane(n); };\n\
               \x20 a + b\n\
               }\n\
               pub fn main() -> i64 {\n\
               \x20 both(3u64) as i64\n\
               }\n";
    let o = check("span-par", src);
    assert!(o.status.success(), "{}", text(&o));
    let out = view("span-par", src);
    let line = view_line(&out, "both");
    let span = view_const(&line, "span");
    let work = view_const(&line, "work");
    assert!(span < work, "critical path below total work: {line}");
    assert_eq!(
        span, 607,
        "fork + dearest lane + join, no spawn axiom: {line}"
    );
    let lane_line = view_line(&out, "lane");
    assert!(
        !lane_line.contains("span"),
        "span materialises only where written: {lane_line}"
    );
}

#[test]
fn span_auto_that_does_not_derive_is_e4008_at_an_export() {
    let src = "#[export(\"drain\")]\n\
               pub fn drain(n: u64) -> u64\n\
               \x20 eff()\n\
               \x20 cost(span <= auto)\n\
               {\n\
               \x20 let mut i = 0u64;\n\
               \x20 while i < n { i = i + 1u64; }\n\
               \x20 i\n\
               }\n";
    let o = check("span-export-top", src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E4008/COST_UNDERIVABLE"), "{t}");
    assert!(t.contains("`drain` must resolve a `span` bound"), "{t}");
}

#[test]
fn a_synthesised_span_wider_than_the_trait_is_refused() {
    let src = "pub trait T {\n\
               \x20 fn m(&self, n: u64) -> u64\n\
               \x20   eff() cost(span <= 10, time <= 100000, work <= 100000, mem = 0);\n\
               }\n\
               pub struct P { pub x: u64 }\n\
               impl T for P {\n\
               \x20 fn m(&self, n: u64) -> u64\n\
               \x20   requires n <= 900\n\
               \x20   eff()\n\
               \x20 {\n\
               \x20   let mut i = 0u64;\n\
               \x20   let mut acc = 0u64;\n\
               \x20   while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {\n\
               \x20     acc = acc + i;\n\
               \x20     i = i + 1u64;\n\
               \x20   }\n\
               \x20   acc + self.x\n\
               \x20 }\n\
               }\n";
    let o = check("span-trait-wide", src);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(1), "{t}");
    assert!(t.contains("E4007/COST_EXCEEDS_TRAIT"), "{t}");
    assert!(t.contains("`span` of `P::m` must fit"), "{t}");
}

#[test]
fn mem_of_a_growing_vec_is_the_capacity_policy_bound() {
    let src = "pub fn grow(n: u64) -> u64\n\
               \x20 requires n <= 1000\n\
               \x20 eff()\n\
               {\n\
               \x20 let mut v: own Vec[u64] = Vec::new();\n\
               \x20 let mut i: u64 = 0;\n\
               \x20 while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {\n\
               \x20   v.push(i);\n\
               \x20   i += 1;\n\
               \x20 }\n\
               \x20 let out = v.len() as u64;\n\
               \x20 v.free();\n\
               \x20 out\n\
               }\n\
               pub fn main() -> i64 {\n\
               \x20 grow(3u64) as i64\n\
               }\n";
    let o = check("mem-vecgrow", src);
    assert!(o.status.success(), "{}", text(&o));
    let out = view("mem-vecgrow", src);
    let line = view_line(&out, "grow");
    assert_eq!(
        view_const(&line, "mem"),
        16191,
        "64 object + 8 * 2*1000 block + slack 63: {line}"
    );
    let main_line = view_line(&out, "main");
    assert_eq!(
        view_const(&main_line, "mem"),
        16191,
        "caller inherits: {main_line}"
    );
}

#[test]
fn alloc_free_inside_a_trip_peaks_once_not_per_trip() {
    let src = "pub fn churn(n: u64) -> u64\n\
               \x20 requires n <= 100\n\
               \x20 eff()\n\
               {\n\
               \x20 let mut acc: u64 = 0;\n\
               \x20 let mut i: u64 = 0;\n\
               \x20 while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {\n\
               \x20   let mut v: own Vec[u64] = Vec::new();\n\
               \x20   v.push(i);\n\
               \x20   v.push(i);\n\
               \x20   acc += v.len() as u64;\n\
               \x20   v.free();\n\
               \x20   i += 1;\n\
               \x20 }\n\
               \x20 acc\n\
               }\n\
               pub fn main() -> i64 {\n\
               \x20 churn(3u64) as i64\n\
               }\n";
    let o = check("mem-looptrip", src);
    assert!(o.status.success(), "{}", text(&o));
    let line = view_line(&view("mem-looptrip", src), "churn");
    let mem = view_const(&line, "mem");
    assert!(
        mem < 1000,
        "one trip's peak, not Iter x peak (was 29109): {line}"
    );
}

#[test]
fn list_literal_memory_rounds_up_to_64() {
    let src = "pub fn f() -> u64\n\
               \x20 eff()\n\
               {\n\
               \x20 let a = [1u64, 2u64, 3u64, 4u64];\n\
               \x20 a[0] + a[1]\n\
               }\n\
               pub fn main() -> i64 { f() as i64 }\n";
    let o = check("mem-arr", src);
    assert!(o.status.success(), "{}", text(&o));
    let line = view_line(&view("mem-arr", src), "f");
    assert_eq!(view_const(&line, "mem"), 64, "round_up_64(32) = 64: {line}");
}

#[test]
fn a_container_argument_does_not_void_the_callers_bounds() {
    // Regression: argument substitution used to demand a polynomial
    // reading of every argument, so passing a container to a callee
    // whose bound never references that atom dropped the caller's
    // bound in every dimension.
    let src = "pub fn take(w: own Vec[u64]) -> u64\n\
               \x20 eff()\n\
               {\n\
               \x20 w.free();\n\
               \x20 7u64\n\
               }\n\
               pub fn main() -> i64 {\n\
               \x20 take(Vec::new()) as i64\n\
               }\n";
    let o = check("mem-container-arg", src);
    assert!(o.status.success(), "{}", text(&o));
    let line = view_line(&view("mem-container-arg", src), "main");
    assert!(line.contains("cost(time <="), "caller keeps time: {line}");
    assert!(line.contains("mem <="), "caller keeps mem: {line}");
}

#[test]
fn push_into_a_parameter_prices_from_the_contract_length() {
    let with_len = "pub fn append100(w: own String) -> u64\n\
                    \x20 requires w.len() <= 1000\n\
                    \x20 eff()\n\
                    {\n\
                    \x20 let mut i: u64 = 0;\n\
                    \x20 while i < 100u64 with (i = 0) meas (100 - i, LINEAR) inv (i <= 100) {\n\
                    \x20   w.push_str(\"abcd\");\n\
                    \x20   i += 1;\n\
                    \x20 }\n\
                    \x20 let out = w.len() as u64;\n\
                    \x20 w.free();\n\
                    \x20 out\n\
                    }\n";
    let o = check("mem-param-push", with_len);
    assert!(o.status.success(), "{}", text(&o));
    let line = view_line(&view("mem-param-push", with_len), "append100");
    assert_eq!(
        view_const(&line, "mem"),
        2871,
        "entry 1000 + 100 trips x 4 bytes through the capacity policy: {line}"
    );

    // Without the contract length the rescue honestly refuses: an
    // app-level `pub` claims no bound rather than a guessed one.
    let without_len = with_len.replace("  requires w.len() <= 1000\n", "");
    let line = view_line(&view("mem-param-push-top", &without_len), "append100");
    assert!(
        !line.contains("mem <="),
        "no entry length, no mem claim: {line}"
    );
}

// ---------------------------------------------------------------------------
// Declared vs derived (2026-12-31): a bound below what the body derives is
// `E4007/COST_BELOW_DERIVED` where the derivation is *exact* — a straight-line
// body with exact callees, where no `Iter` multiplies an upper bound and no
// branch takes a `max`-by-sum. Everywhere else the derivation is an
// over-approximation, and a tighter declaration may still be true: the
// standard library declares `time <= 8` where a loop-carrying derivation says
// 4101, so judging those would refuse the library, not the lie.
// ---------------------------------------------------------------------------

#[test]
fn a_straight_line_bound_below_the_derivation_is_refused() {
    let src = "pub fn f(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {\n\
               \x20 let a = x + 1u64;\n\
               \x20 let b = a * 2u64;\n\
               \x20 let c = b - 3u64;\n\
               \x20 c + a\n\
               }\n";
    let o = check("derived-below", src);
    let t = text(&o);
    assert!(!o.status.success(), "{t}");
    assert!(t.contains("COST_BELOW_DERIVED"), "{t}");
    assert!(t.contains("the body derives"), "{t}");
}

#[test]
fn a_loop_body_tighter_than_the_loose_derivation_is_not_refused() {
    // 64 weighted operations per trip against a derivation that multiplies a
    // capped `Iter`: the declaration is the author's, the derivation is loose,
    // and refusing here would be refusing arithmetic, not a lie.
    let src = "pub fn sum(n: u64) -> u64 requires n <= 1000 eff() cost(time <= n * 64, work <= n * 64, mem = 0) {\n\
               \x20 let mut i = 0u64;\n\
               \x20 let mut acc = 0u64;\n\
               \x20 while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {\n\
               \x20   acc = acc + i;\n\
               \x20   i = i + 1u64;\n\
               \x20 }\n\
               \x20 acc\n\
               }\n";
    let o = check("derived-loop-loose", src);
    let t = text(&o);
    assert!(o.status.success(), "{t}");
    assert!(!t.contains("COST_BELOW_DERIVED"), "{t}");
}

#[test]
fn an_auto_bound_at_a_boundary_is_e4008_not_a_growth_complaint() {
    // `time <= auto` asks for a derivation. When the derivation fails (a loop
    // with no `meas`), the answer is the boundary refusal, exactly as if the
    // dimension had been omitted — not "the bound does not grow with `n`",
    // which is what reading the word `auto` as a constant produced.
    let src = "#[export(\"k\")]\n\
               pub fn k(n: u64) -> u64 eff() cost(time <= auto, work <= auto) {\n\
               \x20 let mut i = 0u64;\n\
               \x20 while i < n { i = i + 1u64; }\n\
               \x20 i\n\
               }\n";
    let o = check("auto-boundary", src);
    let t = text(&o);
    assert!(!o.status.success(), "{t}");
    assert!(t.contains("E4008/COST_UNDERIVABLE"), "{t}");
    assert!(!t.contains("COST_UNBOUNDED"), "{t}");
}

#[test]
fn synthesis_reads_a_loop_invariant_call_argument() {
    // The argument is passed once and read inside the loop, so lowering threads
    // it through the loop's block parameters; the derivation has to follow the
    // rotation, or a callee with a symbolic bound makes the whole function ⊤.
    let src =
        "pub fn callee(x: u64) -> u64 eff() cost(time <= x, work <= x, mem = 0) { x + 1u64 }\n\
               pub fn caller(n: u64, m: u64) -> u64 requires n <= 1000 && m <= 1000 eff() {\n\
               \x20 let mut i = 0u64;\n\
               \x20 let mut s = 0u64;\n\
               \x20 while i < n with (i = 0) meas (n - i, LINEAR) inv (i <= n) {\n\
               \x20   s = s + callee(m);\n\
               \x20   i = i + 1u64;\n\
               \x20 }\n\
               \x20 s\n\
               }\n";
    let out = view("synth-loop-arg", src);
    let line = view_line(&out, "caller");
    assert!(line.contains("time <="), "{line}");
    // The bound keeps a parameter term (`m + …`) and a large constant, which is
    // what a 1000-trip loop over a callee bounded by `m <= 1000` costs; a `⊤`
    // derivation would leave the Core line as `cost(mem <= 0)`.
    assert!(line.contains("cost(time <="), "{line}");
    assert!(
        line.contains("2008005") || line.contains("1000000"),
        "the trips must be priced: {line}"
    );
}
