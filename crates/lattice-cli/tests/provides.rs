//! `provides(k = P)` — a root names what serves a capability kind
//! (`docs/TESTABILITY.md` §2, SPEC §4.4).
//!
//! `Cap[k]` is the handler instance of the kind, elaborated per expansion:
//! by default it is the sealed sys token (entry supplies it, and the only
//! way to hold one is to declare the parameter), and `provides(k = P)` on a
//! root elaborates it to `P` instead — the root builds the provider value
//! and passes it wherever `&Cap[k]` is declared, and the borrow checks
//! precisely because it elaborated to that type. A `#[bind(cap = "k")]`
//! primitive needs the *sys* elaboration, so in a provider instantiation
//! calling one is `E3005/CAP_MISSING` at the call site: reaching the world
//! around the provider is unrepresentable, not scanned for. These tests pin
//! the clause's rejections and the elaboration itself (execution through a
//! helper written once over `&Cap[k]`, and the provider entering `#H`).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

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
        "provides(clock = Fixed)",
        "clock",
        "Fixed { at: 5u64 }.now_nanos() as i64",
    );
    let p = program("ok", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    // …and it runs: the provider is an ordinary value, threaded explicitly.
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
        "{CLOCK}\npub fn helper() -> i64\n  provides(clock = Fixed)\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  0\n}}\n"
    );
    let out = text(&check(&program("scope", &src)));
    assert!(out.contains("E3005/PROVIDES_SCOPE"), "{out}");
    assert!(out.contains("`helper` is not one"), "{out}");
}

#[test]
fn providing_a_kind_the_root_does_not_declare_is_a_dead_clause() {
    let src = root(
        "provides(clock = Fixed)",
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
        "provides(fs = Fixed)",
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
        "provides(clock = Fixed)",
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
        "provides(clock = Other)",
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
    // it is supposed to replace (`docs/TESTABILITY.md` §2a).
    let src = root(
        "provides(clock = Fixed)",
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
fn a_helper_over_cap_runs_on_the_provider_value() {
    // The facade shape of `docs/TESTABILITY.md` §2: written once over
    // `&Cap[clock]`, calling the kind trait's method on the borrow. With
    // `provides(clock = Fixed)` the kind elaborates to `Fixed`, so the
    // provider value the root built satisfies the parameter and the
    // method called is Fixed's impl — the same helper the sys
    // instantiation would check against the token type.
    let src = format!(
        "{CLOCK}\npub fn read(cap: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 16, work <= 16, mem = 0)\n{{\n  cap.now_nanos()\n}}\n\npub fn main() -> i64\n  provides(clock = Fixed)\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  let f = Fixed {{ at: 5u64 }};\n  read(&f) as i64\n}}\n"
    );
    let p = program("elaborated", &src);
    let run = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "5");
}

#[test]
fn the_provider_enters_the_hash() {
    // Elaboration happens before hashing: the same helper over
    // `&Cap[clock]` is a different Core function — a different `#H` — when
    // the kind elaborates to `Fixed` than when it elaborates to `Other`,
    // because its parameter *is* the provider type in each instantiation.
    let with_provider = |provider: &str| {
        format!(
            "{CLOCK}\npub struct Other {{ pub at: u64 }}\n\nimpl Clock for Other {{\n  fn now_nanos(&self) -> u64\n    eff() cost(time <= 1, work <= 1, mem = 0)\n  {{\n    self.at\n  }}\n}}\n\npub fn read(cap: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 16, work <= 16, mem = 0)\n{{\n  cap.now_nanos()\n}}\n\npub fn main() -> i64\n  provides(clock = {provider})\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  let f = {provider} {{ at: 5u64 }};\n  read(&f) as i64\n}}\n"
        )
    };
    let read_hash = |src: &str, tag: &str| -> String {
        let p = program(tag, src);
        let out = lat(&["view", "--core", p.to_str().unwrap()]);
        let text = text(&out);
        text.lines()
            .find(|l| l.contains(" read #"))
            .map(|l| {
                l.rsplit('#')
                    .next()
                    .unwrap_or("")
                    .trim_end_matches(':')
                    .to_string()
            })
            .unwrap_or_default()
    };
    let fixed = read_hash(&with_provider("Fixed"), "hash-fixed");
    let other = read_hash(&with_provider("Other"), "hash-other");
    assert!(
        !fixed.is_empty() && !other.is_empty(),
        "hashes: {fixed} {other}"
    );
    assert_ne!(fixed, other, "the provider must enter #H");
}

#[test]
fn the_root_may_not_take_the_token_it_provides() {
    // Entry injection supplies only the sys-elaborated token; a providing
    // root builds its value itself. Taking `&Cap[clock]` anyway would ask
    // entry for a `Fixed`, which nothing there can construct.
    let src = format!(
        "{CLOCK}\npub fn main(cap: &Cap[clock]) -> i64\n  provides(clock = Fixed)\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  cap.now_nanos() as i64\n}}\n"
    );
    let out = text(&check(&program("rootparam", &src)));
    assert!(out.contains("E3005/UNPROVIDED"), "{out}");
    assert!(out.contains("built by the root"), "{out}");
}

#[test]
fn a_bind_cannot_be_reached_through_a_provider() {
    // The one real door (§7.2): a bind primitive needs `&Cap[clock]` in
    // sys-elaboration. This expansion elaborates the kind to `Fixed`, so
    // the call inside `read` has no sys token to reach — rejected at the
    // call site, whatever function makes it.
    let src = format!(
        "{CLOCK}\n#[bind(lib = \"c\", header = \"none\", cap = \"clock\")]\nextern \"C\" {{\n  fn probe_nanos() -> i64 eff(clock) cost(time <= 10, work <= 10, mem = 0);\n}}\n\npub fn read(cap: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 16, work <= 16, mem = 0)\n{{\n  probe_nanos() as u64\n}}\n\npub fn main() -> i64\n  provides(clock = Fixed)\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  let f = Fixed {{ at: 5u64 }};\n  read(&f) as i64\n}}\n"
    );
    let out = text(&check(&program("binddoor", &src)));
    assert!(out.contains("E3005/CAP_MISSING"), "{out}");
    assert!(out.contains("sys-elaboration"), "{out}");
}

#[test]
fn two_roots_elaborating_one_kind_differently_each_get_their_instantiation() {
    // Per-root elaboration (SPEC §4.4): two test roots naming different
    // providers for `clock` elaborate `Cap[clock]` differently *in one
    // expansion*. The shared helper `read` is written once over `&Cap[clock]`
    // and instantiated per root — each root's call dispatches to its own
    // provider, which is what makes the elaboration per root rather than
    // per program. Both roots execute (VM), not just check.
    let src = format!(
        "{CLOCK}\npub struct Other {{ pub at: u64 }}\n\nimpl Clock for Other {{\n  fn now_nanos(&self) -> u64\n    eff() cost(time <= 1, work <= 1, mem = 0)\n  {{\n    self.at\n  }}\n}}\n\npub fn read(cap: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 16, work <= 16, mem = 0)\n{{\n  cap.now_nanos()\n}}\n\n#[test]\npub fn first() -> bool\n  provides(clock = Fixed)\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  let f = Fixed {{ at: 1u64 }};\n  read(&f) == 1u64\n}}\n\n#[test]\npub fn second() -> bool\n  provides(clock = Other)\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  let o = Other {{ at: 2u64 }};\n  read(&o) == 2u64\n}}\n"
    );
    let p = program("perroot", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let t = lat(&["test", p.to_str().unwrap(), "--backend", "vm"]);
    assert_eq!(t.status.code(), Some(0), "{}", text(&t));
    let out = text(&t);
    assert!(out.contains("2 passed"), "{out}");
}

#[test]
fn the_clause_survives_the_formatter() {
    let src = root(
        "provides(clock = Fixed)",
        "clock",
        "Fixed { at: 5u64 }.now_nanos() as i64",
    );
    let p = program("fmt", &src);
    let w = lat(&["format", "--write", p.to_str().unwrap()]);
    assert_eq!(w.status.code(), Some(0), "{}", text(&w));
    let after = std::fs::read_to_string(&p).unwrap();
    assert!(after.contains("provides(clock = Fixed)"), "{after}");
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

#[test]
fn an_impl_on_the_token_is_sealed_to_std_sys() {
    // D-119 step 2: the sys handler is an `impl` of the kind's trait on
    // `Cap[k]` itself, and that surface is sealed to `std::sys` — a program
    // that writes its own impl on the token would shadow the handler every
    // facade's `&Cap[k]` resolves to. The name pass refuses it
    // (`E1004/COHERENCE`) wherever it is written outside the sealed module.
    let src = "#[provider(clock)]\npub trait Clock {\n  fn now_nanos(&self) -> u64\n    eff(clock) cost(time <= 1, work <= 1, mem = 0);\n}\n\nimpl Clock for Cap[clock] {\n  fn now_nanos(&self) -> u64\n    eff(clock) cost(time <= 1, work <= 1, mem = 0)\n  {\n    42u64\n  }\n}\n\npub fn main(cap: &Cap[clock]) -> i64\n  eff(clock) cost(time <= 16, work <= 16, mem = 0)\n{\n  cap.now_nanos() as i64\n}\n";
    let p = program("sealed", src);
    let o = check(&p);
    assert_ne!(o.status.code(), Some(0), "{}", text(&o));
    let t = text(&o);
    assert!(t.contains("COHERENCE"), "{t}");
    assert!(t.contains("sealed sys handler"), "{t}");
}

/// The instantiation map beside the artifact (SPEC §4.4 Identity): `lat
/// build` writes `<artifact>.latmap` — format line, core hash, one line per
/// root with the elaboration it was compiled under (`sys` when the root
/// provides nothing). Divergent roots keep their own lines; a sys-only
/// program's map lists its root as `sys`; rebuilding reproduces the map
/// byte for byte.
#[test]
fn the_instantiation_map_is_written_beside_the_artifact() {
    let src = format!(
        "{CLOCK}\npub struct Other {{ pub at: u64 }}\n\nimpl Clock for Other {{\n  fn now_nanos(&self) -> u64\n    eff() cost(time <= 1, work <= 1, mem = 0)\n  {{\n    self.at\n  }}\n}}\n\npub fn read(cap: &Cap[clock]) -> u64\n  eff(clock) cost(time <= 16, work <= 16, mem = 0)\n{{\n  cap.now_nanos()\n}}\n\n#[test]\npub fn first() -> bool\n  provides(clock = Fixed)\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  let f = Fixed {{ at: 1u64 }};\n  read(&f) == 1u64\n}}\n\n#[test]\npub fn second() -> bool\n  provides(clock = Other)\n  eff(clock) cost(time <= 8, work <= 8, mem = 0)\n{{\n  let o = Other {{ at: 2u64 }};\n  read(&o) == 2u64\n}}\n"
    );
    let p = program("latmap", &src);
    let dir = p.parent().unwrap().to_path_buf();
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"latmap\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"p.lat\"\n",
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let out = dir.join("prog.latb");
    let b = lat(&[
        "build",
        manifest.to_str().unwrap(),
        "--target",
        "lbc",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_eq!(b.status.code(), Some(0), "{}", text(&b));
    let map_path = format!("{}.latmap", out.display());
    let map = std::fs::read_to_string(&map_path).expect("sidecar beside the artifact");
    assert!(map.starts_with("lat instantiation map v1\ncore #"), "{map}");
    assert!(map.contains("root first: clock=Fixed\n"), "{map}");
    assert!(map.contains("root second: clock=Other\n"), "{map}");

    // Rebuilding reproduces the map byte for byte (the core hash inside it
    // is the build's own, so equality is the determinism statement).
    let out2 = dir.join("prog2.latb");
    let b2 = lat(&[
        "build",
        manifest.to_str().unwrap(),
        "--target",
        "lbc",
        "-o",
        out2.to_str().unwrap(),
    ]);
    assert_eq!(b2.status.code(), Some(0), "{}", text(&b2));
    let map2 = std::fs::read_to_string(format!("{}.latmap", out2.display())).unwrap();
    assert_eq!(map, map2);

    // The native-IR flavour writes the same sidecar beside its artifact.
    let ll = dir.join("prog.ll");
    let b3 = lat(&[
        "build",
        manifest.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ll.to_str().unwrap(),
    ]);
    assert_eq!(b3.status.code(), Some(0), "{}", text(&b3));
    let map3 = std::fs::read_to_string(format!("{}.latmap", ll.display())).unwrap();
    assert_eq!(map, map3);

    // A sys-only program lists its root as the sys instantiation.
    let p2 = program(
        "latmap-sys",
        "pub fn main() -> i64\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  42i64\n}\n",
    );
    let dir2 = p2.parent().unwrap().to_path_buf();
    std::fs::write(
        dir2.join("lat.toml"),
        "[package]\nname = \"latmapsys\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"p.lat\"\n",
    )
    .unwrap();
    let out3 = dir2.join("sys.latb");
    let b4 = lat(&[
        "build",
        dir2.join("lat.toml").to_str().unwrap(),
        "--target",
        "lbc",
        "-o",
        out3.to_str().unwrap(),
    ]);
    assert_eq!(b4.status.code(), Some(0), "{}", text(&b4));
    let sys_map = std::fs::read_to_string(format!("{}.latmap", out3.display())).unwrap();
    assert!(sys_map.contains("root main: sys\n"), "{sys_map}");
}

/// `tick` over the elaborated `&Cap[clock]`: the helper shape the strict
/// probes below reach the kind through.
const TICK: &str = "
fn tick(cap: &Cap[clock]) -> i64
  eff(clock) cost(time <= 8, work <= 8, mem = 0)
{
  cap.now_nanos() as i64
}
";

#[test]
fn strict_profile_refuses_a_test_root_that_reaches_an_unprovided_kind() {
    // No manifest: the §1.2 defaults hold, and the default profile is strict.
    // The test root takes the sys token and reaches `clock` through `tick`
    // but provides nothing — under strict that sys instantiation is not
    // representable at a test root (TESTABILITY §2 rule 6).
    let mut src = String::from(CLOCK);
    src += TICK;
    src += r#"
#[test]
pub fn t(cap: &Cap[clock]) -> bool
  eff(clock) cost(time <= 16, work <= 16, mem = 0)
{
  tick(cap) > 0
}
"#;
    let out = text(&check(&program("strict-test", &src)));
    assert!(out.contains("E3005/UNPROVIDED"), "{out}");
    assert!(out.contains("test `t` reaches effect `clock`"), "{out}");
}

#[test]
fn strict_reachability_is_transitive() {
    // The kind is reached two calls deep; the refusal names the root, not
    // the intermediate helper.
    let mut src = String::from(CLOCK);
    src += TICK;
    src += r#"
fn mid(cap: &Cap[clock]) -> i64
  eff(clock) cost(time <= 8, work <= 8, mem = 0)
{
  tick(cap) + 1
}

#[test]
pub fn t(cap: &Cap[clock]) -> bool
  eff(clock) cost(time <= 16, work <= 16, mem = 0)
{
  mid(cap) > 0
}
"#;
    let out = text(&check(&program("strict-deep", &src)));
    assert!(out.contains("E3005/UNPROVIDED"), "{out}");
    assert!(out.contains("test `t` reaches effect `clock`"), "{out}");
}

#[test]
fn strict_profile_accepts_a_providing_test_root_and_it_runs() {
    let mut src = String::from(CLOCK);
    src += TICK;
    src += r#"
#[test]
pub fn t() -> bool
  provides(clock = Fixed)
  eff(clock) cost(time <= 16, work <= 16, mem = 0)
{
  tick(&Fixed { at: 7u64 }) == 7
}
"#;
    let p = program("strict-provided", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let run = lat(&["test", p.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run));
    assert!(text(&run).contains("1 passed"), "{}", text(&run));
}

#[test]
fn strict_profile_flags_only_the_unprovided_kind() {
    // The root provides `clock` but reaches `stdio` through the sys token:
    // exactly one refusal, for `stdio` — precision, not a blanket ban.
    let mut src = String::from(CLOCK);
    src += TICK;
    src += r#"
fn noisy(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem = 0)
{
  3
}

#[test]
pub fn t(cap: &Cap[stdio]) -> bool
  provides(clock = Fixed)
  eff(clock, stdio) cost(time <= 16, work <= 16, mem = 0)
{
  tick(&Fixed { at: 7u64 }) == 7 && noisy(cap) == 3
}
"#;
    let out = text(&check(&program("strict-partial", &src)));
    assert_eq!(out.matches("E3005/UNPROVIDED").count(), 1, "{out}");
    assert!(out.contains("reaches effect `stdio`"), "{out}");
    assert!(!out.contains("reaches effect `clock`"), "{out}");
}

#[test]
fn strict_profile_does_not_police_main() {
    // Rule 6 is about test roots: a `main` reaching `clock` over the sys
    // token is the ordinary application shape and stays accepted.
    let mut src = String::from(CLOCK);
    src += TICK;
    src += r#"
pub fn main(cap: &Cap[clock]) -> i64
  eff(clock) cost(time <= 16, work <= 16, mem = 0)
{
  tick(cap) + 1
}
"#;
    let o = check(&program("strict-main", &src));
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
}

#[test]
fn standard_profile_leaves_the_sys_test_an_announced_choice() {
    // The same unprovided test root as the strict refusal above, under
    // `profile = "standard"`: the sys instantiation is the declared
    // integration-test choice, so the check passes.
    let mut src = String::from(CLOCK);
    src += TICK;
    src += r#"
#[test]
pub fn t(cap: &Cap[clock]) -> bool
  eff(clock) cost(time <= 16, work <= 16, mem = 0)
{
  tick(cap) > 0
}
"#;
    let p = program("standard-test", &src);
    std::fs::write(
        p.parent().unwrap().join("lat.toml"),
        "[package]\nname = \"demo\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
    )
    .unwrap();
    let o = check(&p);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
}
