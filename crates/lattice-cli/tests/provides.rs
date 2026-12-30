//! `provides(k = <expr>)` — a root materialises what serves a capability kind
//! (`docs/design/TESTABILITY.md` §2a, SPEC §4.4).
//!
//! A capability in LATTICE is a permission, and the only door to the real world
//! is the linear `&Cap[k]` token: a `#[bind(cap = "k")]` primitive takes its
//! capability from the block attribute, so *anything that holds the token can
//! call it* — and anything that does not, cannot. Measured (`docs/design/TESTABILITY.md`
//! §2a): `fn touch() eff(fs) { probe_read() }` is `E3005/CAP_MISSING`, the same
//! body with `cap: &Cap[fs]` is accepted.
//!
//! `provides` is therefore allowed to lift the token requirement **only** when the
//! root can reach the kind no other way. These tests pin both halves: the clause
//! discharges `eff(k)` at a root, and every way of using the clause to slip past
//! the provider is a rejection with its own subcode.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn program(tag: &str, src: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-provides-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join("p.lat");
    std::fs::write(&p, src).unwrap();
    p
}

fn check(p: &Path) -> Output {
    lat(&["check", p.to_str().unwrap()])
}

/// A provider the program declares itself: the trait carries `#[provider(clock)]`,
/// the type implements it, and the method takes no `&Cap[clock]`.
const CLOCK: &str = "#[provider(clock)]
pub trait Clock {
  fn now_nanos(&self) -> u64
    eff() cost(time <= 1, work <= 1, mem = 0);
}

pub struct Fixed { pub at: u64 }

impl Clock for Fixed {
  fn now_nanos(&self) -> u64
    eff() cost(time <= 1, work <= 1, mem = 0)
  {
    self.at
  }
}
";

fn root(clause: &str, eff: &str, body: &str) -> String {
    format!(
        "{CLOCK}\npub fn main() -> i64\n  {clause}\n  eff({eff}) cost(time <= 8, work <= 8, mem = 0)\n{{\n  {body}\n}}\n"
    )
}

#[test]
fn a_provided_kind_needs_no_token_at_the_root() {
    let src = root(
        "provides(clock = Fixed { at: 5u64 })",
        "clock",
        "clock.now_nanos() as i64",
    );
    let p = program("ok", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    // …and it runs: the clause value is materialised at entry and bound
    // under the kind's name (`clock`), an ordinary local from there.
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "5");
}

#[test]
fn without_the_clause_the_token_is_still_required() {
    // The baseline the clause exists to lift: §4.4's rejection, unchanged.
    let src = root("", "clock", "Fixed { at: 5u64 }.now_nanos() as i64");
    let out = text(&check(&program("baseline", &src)));
    assert!(out.contains("E3005/CAP_MISSING"), "{out}");
}

#[test]
fn only_a_root_may_provide() {
    let src = format!(
        "{CLOCK}\npub fn helper() -> i64\n  provides(clock = Fixed {{ at: 5u64 }})\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  0\n}}\n"
    );
    let out = text(&check(&program("scope", &src)));
    assert!(out.contains("E3005/PROVIDES_SCOPE"), "{out}");
    assert!(out.contains("`helper` is not one"), "{out}");
}

#[test]
fn providing_a_kind_the_root_does_not_declare_is_a_dead_clause() {
    let src = root(
        "provides(clock = Fixed { at: 5u64 })",
        "",
        "Fixed { at: 5u64 }.now_nanos() as i64",
    );
    let out = text(&check(&program("unused", &src)));
    assert!(out.contains("E3005/PROVIDES_UNUSED"), "{out}");
}

#[test]
fn a_kind_without_a_provider_trait_is_unprovided() {
    // `fs` is a capability kind the language knows, but no trait is marked
    // `#[provider(fs)]`, so no declaration could serve it.
    let src = root(
        "provides(fs = Fixed { at: 5u64 })",
        "fs",
        "Fixed { at: 5u64 }.now_nanos() as i64",
    );
    let out = text(&check(&program("unprovided", &src)));
    assert!(out.contains("E3005/UNPROVIDED"), "{out}");
    assert!(
        out.contains("no trait is marked `#[provider(fs)]`"),
        "{out}"
    );
}

#[test]
fn two_traits_claiming_one_kind_leave_it_unserved() {
    // The table is kind -> trait, so a second claim would silently overwrite the
    // first (or be overwritten by it, depending on declaration order). A root
    // that names a provider for such a kind gets no provider at all, by name.
    let src = root(
        "provides(clock = Fixed { at: 5u64 })",
        "clock",
        "Fixed { at: 5u64 }.now_nanos() as i64",
    )
    .replace(
        "pub struct Fixed",
        "#[provider(clock)]\npub trait WallClock {\n  fn now_nanos(&self) -> u64\n    eff() cost(time <= 1, work <= 1, mem = 0);\n}\n\npub struct Fixed",
    );
    let out = text(&check(&program("ambiguous", &src)));
    assert!(out.contains("E3005/PROVIDER_AMBIGUOUS"), "{out}");
    assert!(out.contains("Clock, WallClock"), "{out}");
}

#[test]
fn a_type_that_does_not_implement_the_trait_is_unprovided() {
    let src = root(
        "provides(clock = Other { z: 1u64 })",
        "clock",
        "Fixed { at: 5u64 }.now_nanos() as i64",
    )
    .replace(
        "pub struct Fixed",
        "pub struct Other { pub z: u64 }\n\npub struct Fixed",
    );
    let out = text(&check(&program("not_a_provider", &src)));
    assert!(out.contains("E3005/UNPROVIDED"), "{out}");
    assert!(out.contains("`Other` does not implement `Clock`"), "{out}");
}

#[test]
fn a_provider_trait_may_not_take_the_token_it_provides() {
    // Otherwise the provider could reach the real world with the very capability
    // it is supposed to replace (`docs/design/TESTABILITY.md` §2a).
    let src = root(
        "provides(clock = Fixed { at: 5u64 })",
        "clock",
        "Fixed { at: 5u64 }.now_nanos() as i64",
    )
    .replace(
        "fn now_nanos(&self) -> u64",
        "fn now_nanos(&self, c: &Cap[clock]) -> u64",
    )
    .replace(
        "  fn now_nanos(&self) -> u64",
        "  fn now_nanos(&self, c: &Cap[clock]) -> u64",
    );
    let out = text(&check(&program("token", &src)));
    assert!(out.contains("E3005/UNPROVIDED"), "{out}");
    assert!(out.contains("may not take the token it provides"), "{out}");
}

#[test]
fn the_root_may_not_reach_the_kind_around_the_provider() {
    // The call would be legal without the clause (the callee declares `eff(clock)`
    // and takes the token); with it, the root has no token to give, so going
    // around the provider is exactly the lie the seventh rule forbids.
    let src = format!(
        "{CLOCK}
pub fn tick(c: &Cap[clock]) -> u64
  eff(clock) cost(time <= 1, work <= 1, mem = 0)
{{
  0u64
}}

pub fn main() -> i64
  provides(clock = Fixed {{ at: 5u64 }})
  eff(clock) cost(time <= 8, work <= 8, mem = 0)
{{
  tick(Fixed {{ at: 5u64 }} as &Cap[clock]) as i64
}}
"
    );
    let out = text(&check(&program("leak", &src)));
    assert!(out.contains("E3005/PROVIDER_LEAK"), "{out}");
    assert!(
        out.contains("reachable only through the methods of its provider trait"),
        "{out}"
    );
}

#[test]
fn the_clause_survives_the_formatter() {
    let src = root(
        "provides(clock = Fixed { at: 5u64 })",
        "clock",
        "Fixed { at: 5u64 }.now_nanos() as i64",
    );
    let p = program("fmt", &src);
    let w = lat(&["format", "--write", p.to_str().unwrap()]);
    assert_eq!(w.status.code(), Some(0), "{}", text(&w));
    let after = std::fs::read_to_string(&p).unwrap();
    assert!(after.contains("provides(clock = Fixed {"), "{after}");
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
}

#[test]
fn the_library_declares_which_trait_serves_which_kind() {
    // `std::sim`'s provider traits carry the attribute, which is what makes
    // `provides(clock = …)` resolvable in a program that uses the library.
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .expect("workspace root")
        .to_path_buf();
    let sim = std::fs::read_to_string(root.join("stdlib/std/sim.lat")).expect("sim.lat");
    assert!(sim.contains("#[provider(clock)]"), "{sim}");
    assert!(sim.contains("#[provider(rand)]"), "{sim}");
}

/// A one-file project: a manifest with the given `[quality]` lines, plus the
/// program under it. `lat check` locates the manifest upward from the file
/// (SPEC §1.2 loader) — that is how the strict mode reaches the checker.
fn project(tag: &str, quality_toml: &str, src: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-provides-{}-{tag}", std::process::id()));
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
fn strict_rejects_a_root_that_needs_an_unprovided_kind() {
    // Rule 6: under providers="strict" a root that declares eff(clock) and
    // provides nothing is refused by name — UNPROVIDED, with the remedy in
    // the message — not only by the token gate.
    let src = root("", "clock", "Fixed { at: 5u64 }.now_nanos() as i64");
    let p = project("strict-unprovided", "providers = \"strict\"", &src);
    let out = text(&check(&p));
    assert!(out.contains("E3005/UNPROVIDED"), "{out}");
    assert!(out.contains("`clock`"), "{out}");
}

#[test]
fn strict_accepts_a_provided_kind() {
    let src = root(
        "provides(clock = Fixed { at: 5u64 })",
        "clock",
        "clock.now_nanos() as i64",
    );
    let p = project("strict-provided", "providers = \"strict\"", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "5");
}

#[test]
fn strict_accepts_a_kind_provided_for_a_transitive_call() {
    // The provider serves the root; a helper below it calls the trait method
    // (eff() — a provider holds no token) and needs no clause of its own.
    let src = format!(
        "{CLOCK}\nfn read_it() -> u64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{{\n  Fixed {{ at: 7u64 }}.now_nanos()\n}}\n\npub fn main() -> i64\n  provides(clock = Fixed {{ at: 5u64 }})\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  read_it() as i64\n}}\n"
    );
    let p = project("strict-transitive", "providers = \"strict\"", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "7");
}

#[test]
fn strict_rejects_a_provider_trait_method_without_cost() {
    // §4.7 makes cost on trait methods normative: E4008 refuses the clause-
    // less method in either mode (COST-AUTO Phase B). Strict mode adds the
    // provider refusal — a contract callers cannot budget against is not
    // validated — which open mode does not raise (pinned contrast).
    let src = "#[provider(widget)]\npub trait W {\n  fn m(&self) -> u64\n    eff();\n}\n\npub struct P { pub x: u64 }\n\nimpl W for P {\n  fn m(&self) -> u64\n    eff() cost(time <= 1, work <= 1, mem = 0)\n  {\n    self.x\n  }\n}\n\npub fn main() -> i64\n  provides(widget = P { x: 3u64 })\n  eff(widget) cost(time <= 8, work <= 8, mem = 0)\n{\n  widget.m() as i64\n}\n";
    let p = project("strict-cost", "providers = \"strict\"", src);
    let out = text(&check(&p));
    assert!(out.contains("E3005/UNPROVIDED"), "{out}");
    assert!(out.contains("declares no `cost`"), "{out}");
    let open = program("strict-cost-open", src);
    let out = text(&check(&open));
    assert!(out.contains("E4008/COST_UNDERIVABLE"), "{out}");
    assert!(out.contains("must declare `cost(time <="), "{out}");
    assert!(!out.contains("E3005"), "{out}");
}

// -- Block 8: the clause value is materialised (DEVIATIONS D-119). The
// construction is lowered in the root's scope at entry and bound under the
// kind's name; a bare type path, a name clash, and passing the binding
// where a `&Cap[k]` is expected are each refused by name.

#[test]
fn a_bare_type_path_in_the_clause_is_refused() {
    let src = root("provides(clock = Fixed)", "clock", "0i64");
    let out = text(&check(&program("bare-type", &src)));
    assert!(out.contains("E3005/PROVIDER_VALUE"), "{out}");
    assert!(out.contains("names a type, not a value"), "{out}");
}

#[test]
fn a_kind_name_already_bound_in_the_root_is_refused() {
    let src = format!(
        "{CLOCK}\npub fn main(clock: u64) -> i64\n  provides(clock = Fixed {{ at: 5u64 }})\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  clock as i64\n}}\n"
    );
    let out = text(&check(&program("clash", &src)));
    assert!(out.contains("E3005/PROVIDER_NAME"), "{out}");
}

#[test]
fn the_construction_may_use_the_roots_parameters() {
    // The clause expression is ordinary root-scope code: `n` is in scope,
    // so the same clause serves every argument.
    let src = format!(
        "{CLOCK}\npub fn main(n: u64) -> i64\n  provides(clock = Fixed {{ at: n }})\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  (clock.now_nanos() + n) as i64\n}}\n"
    );
    let p = program("ctor-param", &src);
    let run = lat(&["run", p.to_str().unwrap(), "--arg", "10"]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "20");
}

#[test]
fn an_unused_own_provider_value_is_a_leak() {
    // The materialised binding is an ordinary own local: constructing an
    // owning provider the body never consumes is the usual leak, not a
    // silently dropped table.
    let src = "#[provider(bag)]\npub trait BagTrait {\n  fn total(&self) -> u64\n    eff() cost(time <= 1, work <= 1, mem = 0);\n}\n\npub struct Bag { pub items: own Vec[u8] }\n\nimpl BagTrait for Bag {\n  fn total(&self) -> u64\n    eff() cost(time <= 1, work <= 1, mem = 0)\n  {\n    self.items.len() as u64\n  }\n}\n\npub fn main() -> i64\n  provides(bag = Bag { items: Vec::new() })\n  eff(bag) cost(time <= 8, work <= 8, mem = 0)\n{\n  0\n}\n";
    let out = text(&check(&program("unused-own", src)));
    assert!(out.contains("E3003/LEAK"), "{out}");
}

#[test]
fn the_materialised_value_stands_where_a_cap_is_expected() {
    // Block 10: `&clock` is a `&Fixed`, not a `&Cap[clock]`, but at a root
    // that provides `clock` the materialised binding stands for the token
    // parameter. The token is erased at LIR (0 bytes), so this changes no
    // execution — and `tick`'s body is pure, so nothing behind the token
    // could tell the substitution happened.
    let src = format!(
        "{CLOCK}pub fn tick(c: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 1, work <= 1, mem = 0)\n{{\n  7u64\n}}\n\npub fn main() -> i64\n  provides(clock = Fixed {{ at: 5u64 }})\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  tick(&clock) as i64\n}}\n"
    );
    let p = program("stands", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "7");
}

#[test]
fn substitution_survives_a_forwarding_helper() {
    // The token is phantom in both hops: `outer` only forwards its own
    // `&Cap[clock]` parameter, `inner` never touches the world.
    let src = format!(
        "{CLOCK}pub fn inner(c: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 1, work <= 1, mem = 0)\n{{\n  3u64\n}}\n\npub fn outer(c: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 4, work <= 4, mem = 0)\n{{\n  inner(c) + 1u64\n}}\n\npub fn main() -> i64\n  provides(clock = Fixed {{ at: 5u64 }})\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  outer(&clock) as i64\n}}\n"
    );
    let p = program("forwarding", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "4");
}

#[test]
fn substitution_does_not_launder_a_bind() {
    // The type substitution is not the seventh rule's business to bless: a
    // callee that reaches a `#[bind(cap = "clock")]` primitive through the
    // token is still the leak, substitution or not. Note there is no
    // TYPE_MISMATCH — the binding stands; what is refused is the reach.
    // A bind block may only live in a driver package (E7005/EXTERN_IN_APP),
    // written here the way bind_preflight's fixtures are.
    let dir =
        lattice_tool::scratch::base().join(format!("lat-provides-{}-bind-pkg", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"sysclock\"\nedition = \"3.0.6\"\nkind = \"lib\"\n\n[arch]\nrole = \"driver\"\n",
    )
    .unwrap();
    let src = format!(
        "{CLOCK}#[bind(lib = \"c\", header = \"stdlib.h\", cap = \"clock\")]\nextern \"C\" {{\n    fn labs(x: i64) -> i64;\n}}\n\npub fn tick(c: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  (labs(3i64) - 1i64) as u64\n}}\n\npub fn main() -> i64\n  provides(clock = Fixed {{ at: 5u64 }})\n  eff(clock) cost(time <= 16, work <= 16, mem = 0)\n{{\n  tick(&clock) as i64\n}}\n"
    );
    std::fs::write(dir.join("src/main.lat"), &src).unwrap();
    let out = text(&lat(&["check", dir.join("lat.toml").to_str().unwrap()]));
    assert!(out.contains("E3005/PROVIDER_LEAK"), "{out}");
    assert!(!out.contains("E2001/TYPE_MISMATCH"), "{out}");
}

#[test]
fn a_real_token_is_not_substitution() {
    // The root holds a genuine `&Cap[clock]` parameter *and* provides the
    // kind: passing the token itself is reaching around the provider, and
    // stays the leak. Substitution is the binding, not any `&Cap[clock]`.
    let src = format!(
        "{CLOCK}pub fn tick(c: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 1, work <= 1, mem = 0)\n{{\n  7u64\n}}\n\npub fn main(cap: &Cap[clock]) -> i64\n  provides(clock = Fixed {{ at: 5u64 }})\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  tick(cap) as i64\n}}\n"
    );
    let out = text(&check(&program("real-token", &src)));
    assert!(out.contains("E3005/PROVIDER_LEAK"), "{out}");
    assert!(!out.contains("E2001/TYPE_MISMATCH"), "{out}");
}

#[test]
fn substitution_does_not_launder_println() {
    // `print!` is a builtin form, not a bind: no `#[bind(cap = "stdio")]`
    // name exists for the walk to find. The seventh rule's exemption
    // treats the form itself as the reach it is.
    let src = "#[provider(stdio)]
pub trait Sink {
  fn emit(&self, x: u64) -> u64
    eff() cost(time <= 1, work <= 1, mem = 0);
}

pub struct MemSink { pub n: u64 }

impl Sink for MemSink {
  fn emit(&self, x: u64) -> u64
    eff() cost(time <= 1, work <= 1, mem = 0)
  {
    x
  }
}

pub fn announce(c: &Cap[stdio]) -> u64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 8)
{
  println!(\"sink {}\", 1u64);
  0u64
}

pub fn main() -> i64
  provides(stdio = MemSink { n: 0u64 })
  eff(stdio) cost(time <= 128, work <= 128, mem <= 8)
{
  announce(&stdio) as i64
}
";
    let out = text(&check(&program("print-launder", src)));
    assert!(out.contains("E3005/PROVIDER_LEAK"), "{out}");
    assert!(!out.contains("E2001/TYPE_MISMATCH"), "{out}");
}
