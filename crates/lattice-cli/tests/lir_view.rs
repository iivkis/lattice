//! D-81: `lat view --lir` must show a program it can actually describe.
//!
//! `--lir` is the §11.1 layer gate: the middle layer between typed Core and LLVM
//! IR, and the only place where an erased signature can be read on its own. It
//! erased the *original* Core, where every generic function is still a template.
//! A template is not executable LIR — its parameters become ghost values and a
//! call to another symbol has no declared signature to check against — so the
//! view rejected valid programs (`E5006/LIR_INVALID: region R1 returns 0
//! value(s), but the LIR signature requires 1`) and, when it did print one,
//! printed `fn id() -> ()` for `fn id[T](x: T) -> T`.
//!
//! What the backends receive is the monomorphised program, so that is what the
//! view shows now; a template that was never reached is printed with its
//! declared signature and no body, because that is the honest answer. What stays
//! a diagnostic is a layout that never closed (an enum payload or a const
//! generic, D-30): there the concrete type would be fabricated, so erasing stops
//! the same way the executors do.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-lir-view-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

/// `lat view --lir` of `src`, which must be accepted: a viewer that rejects a
/// program the executors run is the defect this file exists for.
fn lir_view(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["view", p.to_str().unwrap(), "--lir"]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert!(!text.contains("E5006"), "{text}");
    text
}

/// A generic function reached through a trait bound on a type parameter — the
/// program that made D-81 visible: the template's `x.peek()` is a call to a
/// symbol with no signature in its own program, so its result erased away.
const BOUNDED: &str = r#"pub trait Peek { fn peek(&self) -> u64 eff() cost(time <= 8, work <= 8, mem = 0); }
pub struct P { n: u64 }
pub struct Q { n: u64 }
impl Peek for P { fn peek(&self) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { self.n } }
impl Peek for Q { fn peek(&self) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { self.n + 100u64 } }
pub fn drive[T: Peek](x: &T) -> u64 eff() cost(time <= 64, work <= 64, mem <= 64) { x.peek() + 1u64 }
pub fn main(cap: &Cap[stdio]) -> i64 eff(stdio) cost(time <= 128, work <= 128, mem <= 128) {
  let p = P { n: 2u64 };
  let q = Q { n: 2u64 };
  println!("{}", drive(&p) + drive(&q));
  0
}
"#;

/// The program runs, so its LIR view must exist — both instances of `drive`,
/// each with the concrete parameter type the substitution produced, and no
/// refusal.
#[test]
fn a_generic_program_has_a_lir_view() {
    let text = lir_view("bounded", BOUNDED);
    let instances = text
        .lines()
        .filter(|l| l.starts_with("fn drive@"))
        .collect::<Vec<_>>();
    assert_eq!(instances.len(), 2, "{text}");
    assert!(
        instances.iter().any(|l| l.contains("(%0: &P) -> u64")),
        "{text}"
    );
    assert!(
        instances.iter().any(|l| l.contains("(%0: &Q) -> u64")),
        "{text}"
    );
    assert!(text.lines().any(|l| l.starts_with("fn main(")), "{text}");
}

/// The lines the view prints are the functions the backend receives: every
/// instance's mangling suffix has to appear in the emitted module, and a
/// function that is not there must not be listed as if it were.
#[test]
fn the_instances_the_view_lists_are_the_ones_the_backend_gets() {
    let p = scratch("agree", BOUNDED);
    let text = lir_view("agree", BOUNDED);
    let ir_path = p.with_extension("ll");
    let build = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir_path.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{}", stderr(&build));
    let ir = std::fs::read_to_string(&ir_path).unwrap();
    let mut checked = 0;
    for line in text.lines().filter(|l| l.starts_with("fn drive@")) {
        let name = line
            .trim_start_matches("fn ")
            .split('(')
            .next()
            .expect("a function name");
        let Some((_, suffix)) = name.split_once('@') else {
            continue;
        };
        assert!(ir.contains(&format!("_{suffix}")), "{name} in\n{ir}");
        checked += 1;
    }
    assert_eq!(checked, 2, "{text}");
    let _ = std::fs::remove_file(ir_path);
}

/// A template that nothing instantiates has no erased body at all, so the view
/// prints its *declared* signature and says so. What it must not do is print
/// `fn id() -> ()` — a signature with the parameters and result filed off.
#[test]
fn an_uninstantiated_template_is_shown_with_its_declared_signature() {
    let src = r#"pub fn id[T](x: T) -> T eff() cost(time <= 4, work <= 4, mem = 0) { x }
pub fn main(cap: &Cap[stdio]) -> i64 eff(stdio) cost(time <= 16, work <= 16, mem <= 16) {
  println!("{}", 5u64);
  0
}
"#;
    let text = lir_view("template", src);
    let line = text
        .lines()
        .find(|l| l.starts_with("fn id("))
        .unwrap_or_else(|| panic!("no `fn id(` line in {text}"));
    assert_eq!(
        line, "fn id(x: T) -> T  [template: declared signature, no instance to erase]",
        "{text}"
    );
    assert!(!text.contains("fn id() -> ()"), "{text}");
    // The entry point is not a template, so it keeps its LIR line and does not
    // get a second one.
    assert_eq!(
        text.lines().filter(|l| l.starts_with("fn main(")).count(),
        1,
        "{text}"
    );
}

/// An instantiated template is shown through its instances only: there is an
/// erased body, so a second, bodiless `fn id` line would be noise.
#[test]
fn an_instantiated_template_is_shown_only_as_its_instances() {
    let src = r#"pub fn id[T](x: T) -> T eff() cost(time <= 4, work <= 4, mem = 0) { x }
pub fn main(cap: &Cap[stdio]) -> i64 eff(stdio) cost(time <= 16, work <= 16, mem <= 16) {
  println!("{}", id(5u64));
  0
}
"#;
    let text = lir_view("instantiated", src);
    assert!(text.contains("(%0: u64) -> u64"), "{text}");
    assert!(!text.contains("fn id("), "{text}");
}

/// The one thing a viewer may not paper over: a template whose layout never
/// closed. `E[n]` with no instance has no erased size, so it is rejected the
/// same way the executors reject it (D-30) — not printed as a template, and
/// certainly not erased to a fabricated layout.
#[test]
fn an_unresolved_layout_is_still_rejected() {
    let src = r#"pub enum E[T] {
    C(T),
    Empty,
}
pub fn f[T](e: E[T]) -> i64 {
    match e {
        E::C(x) => 1,
        E::Empty => 0,
    }
}
pub fn main() -> i64 { 0 }
"#;
    let p = scratch("unresolved", src);
    let o = lat(&["view", p.to_str().unwrap(), "--lir"]);
    assert_eq!(o.status.code(), Some(1), "{}{}", stdout(&o), stderr(&o));
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert!(text.contains("E5006/LIR_INVALID"), "{text}");
    assert!(text.contains("no closed erased layout"), "{text}");
}

/// The instances of one template are distinct symbols: a second instantiation
/// must not collapse into the first one's name, or the view would claim one
/// erased body where the backend emits two.
#[test]
fn two_instantiations_are_two_lir_functions() {
    let src = r#"pub trait Peek { fn peek(&self) -> u64 eff() cost(time <= 8, work <= 8, mem = 0); }
pub struct P { n: u64 }
pub struct Q { n: u64 }
impl Peek for P { fn peek(&self) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { self.n } }
impl Peek for Q { fn peek(&self) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { self.n } }
pub fn drive[T: Peek](x: &T) -> u64 eff() cost(time <= 64, work <= 64, mem <= 64) { x.peek() }
pub fn main(cap: &Cap[stdio]) -> i64 eff(stdio) cost(time <= 128, work <= 128, mem <= 128) {
  let p = P { n: 1u64 };
  let q = Q { n: 2u64 };
  println!("{}", drive(&p) + drive(&q));
  0
}
"#;
    let text = lir_view("two_instances", src);
    let names: BTreeSet<&str> = text
        .lines()
        .filter(|l| l.starts_with("fn drive@"))
        .filter_map(|l| l.trim_start_matches("fn ").split('(').next())
        .collect();
    assert_eq!(names.len(), 2, "{text}");
}
