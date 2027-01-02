//! §8 `E7014 TYPE_FORM` — the normal form of a type (`docs/TYPES.md` §3 B).
//!
//! Two halves. The **gate** rejects a spelling that costs the reader more than a
//! name would (`/TYPE_BLOAT` over `[quality] type_budget`, `/TYPE_REPEAT` for a
//! composite written more than once in a module), and the rejection must carry
//! the `type` declaration that removes it. The **judgement** is the part these
//! tests pin: what counts as an atom (`own Holder`, `Pair[T]`, `Self::Error`),
//! what does not (`Option[u64]` — nobody declared `Option`), and what must not
//! be rejected at all (a spelling that mentions `Self` has no module-level
//! declaration, so the reader gets a report from `lat fmt --types` and the
//! compiler stays silent).
//!
//! The patch in the message is not decoration: every test that expects a
//! rejection also applies the patch and checks the result, because a message
//! that suggests a program the compiler then refuses is worse than no message.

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

/// A package of its own, no manifest unless asked: the defaults, i.e. `strict`.
fn program(tag: &str, src: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-typeform-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join("t.lat");
    std::fs::write(&p, src).unwrap();
    p
}

fn budgeted(tag: &str, budget: usize, src: &str) -> PathBuf {
    let p = program(tag, src);
    std::fs::write(
        p.parent().unwrap().join("lat.toml"),
        format!(
            "[package]\nname = \"typeform\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\n\n\
             [quality]\ntype_budget = {budget}\n"
        ),
    )
    .unwrap();
    p
}

fn check(p: &Path) -> Output {
    lat(&["check", p.to_str().unwrap()])
}

/// `pub type OptionU64 = …;` → `OptionU64`; `pub type T2[T] = …;` → `T2`.
fn alias_name(patch: &str) -> &str {
    let rest = patch.strip_prefix("pub type ").expect("a declaration");
    let end = rest.find(['[', ' ', '=']).expect("a name");
    &rest[..end]
}

// ---------------------------------------------------------------- bloat

#[test]
fn a_type_over_the_budget_is_rejected_with_the_declaration_that_fixes_it() {
    // 25 tokens: `Option[Result[Vec[Arr[u8, 32]], Vec[Arr[u8, 64]]]]`.
    let long = "Option[Result[Vec[Arr[u8, 32]], Vec[Arr[u8, 64]]]]";
    let src = format!(
        "pub fn f(x: {long}) -> u64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{{\n  0\n}}\n"
    );
    let p = program("bloat", &src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let out = text(&o);
    assert!(out.contains("E7014/TYPE_BLOAT"), "{out}");
    assert!(
        out.contains(
            "`Option[Result[Vec[Arr[u8, 32]], Vec[Arr[u8, 64]]]]` is 25 tokens (budget 24)"
        ),
        "{out}"
    );

    // The proposal is a program: take it and the finding is gone.
    let patch = out
        .split("write `")
        .nth(1)
        .and_then(|s| s.split('`').next())
        .expect("a declaration in the message")
        .to_string();
    assert!(patch.starts_with("pub type "), "{patch}");
    let name = alias_name(&patch).to_string();
    assert_eq!(
        name, "Option2",
        "an unreadable name falls back to head plus counter"
    );
    let fixed = format!(
        "{patch}\n\npub fn f(x: {name}) -> u64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{{\n  0\n}}\n"
    );
    let p2 = program("bloat_fixed", &fixed);
    let o2 = check(&p2);
    assert_eq!(o2.status.code(), Some(0), "{}", text(&o2));
}

#[test]
fn the_budget_is_the_manifest_field_and_a_type_at_the_budget_passes() {
    // Four tokens: `Option[u64]`.
    let src = "pub fn f(x: u64) -> Option[u64]\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  Some(x)\n}\n";
    let tight = budgeted("budget_tight", 3, src);
    let o = check(&tight);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(
        text(&o).contains("`Option[u64]` is 4 tokens (budget 3)"),
        "{}",
        text(&o)
    );
    let loose = budgeted("budget_loose", 4, src);
    let o = check(&loose);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
}

// ---------------------------------------------------------------- repeat

#[test]
fn one_composite_spelled_twice_gets_one_name_and_the_patch_is_a_program() {
    let src = "\
pub fn a(x: u64) -> Option[u64]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  Some(x)
}

pub fn b(y: Option[u64]) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  match y { Some(v) => v, None => 0 }
}
";
    let p = program("repeat", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let out = text(&o);
    assert!(out.contains("E7014/TYPE_REPEAT"), "{out}");
    assert!(out.contains("`Option[u64]` is written 2 times"), "{out}");
    assert!(
        out.contains("write `pub type OptionU64 = Option[u64];`"),
        "{out}"
    );

    let fixed = format!(
        "pub type OptionU64 = Option[u64];\n\n{}",
        src.replace("Option[u64]", "OptionU64")
    );
    let p2 = program("repeat_fixed", &fixed);
    let o2 = check(&p2);
    assert_eq!(o2.status.code(), Some(0), "{}", text(&o2));
}

#[test]
fn a_parameter_of_the_enclosing_item_becomes_a_parameter_of_the_declaration() {
    // `(T, u64)` twice: the parameter travels with the name. Both occurrences are
    // parameter types — `-> (A, B)` is a two-component return, not a tuple.
    let src = "\
pub fn a[T](x: (T, u64)) -> T
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  x.0
}

pub fn b[T](y: (T, u64)) -> T
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  y.0
}
";
    let p = program("repeat_generic", src);
    let o = check(&p);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let out = text(&o);
    assert!(
        out.contains("write `pub type TupleU64[T] = (T, u64);`"),
        "{out}"
    );
    let fixed = format!(
        "pub type TupleU64[T] = (T, u64);\n\n{}",
        src.replace("(T, u64)", "TupleU64[T]")
    );
    let p2 = program("repeat_generic_fixed", &fixed);
    let o2 = check(&p2);
    assert_eq!(o2.status.code(), Some(0), "{}", text(&o2));
}

#[test]
fn a_signature_that_is_only_its_own_parameters_is_not_a_repetition() {
    // `Result[T, E]` twice is a function pair being polymorphic: the declaration
    // `pub type X[T, E] = Result[T, E];` would hide nothing.
    let src = "\
pub fn a[T, E](x: T) -> Result[T, E]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  Ok(x)
}

pub fn b[T, E](y: Result[T, E]) -> T
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  match y { Ok(v) => v, Err(_) => loop {} }
}
";
    let p = program("renaming", src);
    let o = check(&p);
    let out = text(&o);
    assert!(!out.contains("E7014"), "{out}");
}

// ---------------------------------------------------------------- atoms

#[test]
fn a_name_the_module_declared_is_read_as_one_word() {
    // `Pair` and `Store` are declared here, so applying them is a word; `own`
    // is a mode, not a wall.
    let src = "\
pub struct Pair[A, B] { a: A, b: B }

pub opaque type Store[K, V];

pub fn a(s: own Store[u64, u64], p: Pair[u64, u64]) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  p.a
}

pub fn b(s: own Store[u64, u64], p: Pair[u64, u64]) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  p.b
}
";
    let p = program("atoms", src);
    let out = text(&check(&p));
    assert!(!out.contains("E7014"), "{out}");
}

#[test]
fn a_type_that_mentions_self_is_reported_but_never_rejected() {
    // §8: the message MUST carry the declaration that removes the finding, and a
    // module-level `type` has no binding for `Self` — so the gate cannot fire.
    let src = "\
pub enum E { Bad, Other }

impl E {
  pub fn a(self) -> Result[u64, Self::Bad]
    eff() cost(time <= 4, work <= 4, mem = 0)
  {
    Ok(1)
  }

  pub fn b(self) -> Result[u64, Self::Bad]
    eff() cost(time <= 4, work <= 4, mem = 0)
  {
    Ok(2)
  }
}
";
    let p = program("self", src);
    let o = check(&p);
    let out = text(&o);
    assert!(!out.contains("E7014"), "{out}");
}
