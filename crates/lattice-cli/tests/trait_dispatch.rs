//! Dispatch through a type parameter (SPEC §4.1, §12.1; DEVIATIONS D-80).
//!
//! A generic body is lowered once, with its parameters still open. A method call
//! on such a parameter (`x.peek()`, `x: &T`, `T: Peek`) was emitted as a call of
//! the *trait* symbol `Peek::peek`. Monomorphisation rewrote calls whose owner is
//! a parameter (`T::default` from a derived body) but not this one, so the
//! instance kept a name no runtime has and the program that compiled died in the
//! VM with `E5005/VM: no such function Peek::peek`.
//!
//! Two rules close the hole, and this file pins both:
//!
//! * the call is emitted on the parameter (`T::peek`), so the existing
//!   substitution turns it into the instance's `P::peek`;
//! * a bound is an obligation at the call site, so instantiating `T: Peek` with
//!   a type that has no impl is `E2001/TRAIT_IMPL_MISSING` during checking —
//!   not a missing symbol discovered by an executor.
//!
//! `Self` in the trait's own signature means the parameter, so a `-> Self`
//! method has to be read as `-> T`; otherwise the return type survives
//! substitution as an uninstantiable `Self`.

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
    let dir =
        lattice_tool::scratch::base().join(format!("lat-trait-dispatch-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Integration fixtures: `#[test]` roots here print to the real stdout so
    // the executors' bytes can be compared — under the default `strict`
    // profile that sys instantiation at a test root is refused
    // (`E3005/UNPROVIDED`, TESTABILITY §2 rule 6), so the scratch project
    // declares `standard`, the announced choice (as in `tests/buffers.rs`).
    static MANIFEST: std::sync::Once = std::sync::Once::new();
    MANIFEST.call_once(|| {
        std::fs::write(
            dir.join("lat.toml"),
            "[package]\nname = \"trait-dispatch\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
    });
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

/// The program's own output (everything before `lat run`'s entry-result line).
fn run_vm(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    let text = stdout(&o);
    let body = text.strip_suffix('\n').unwrap_or(&text);
    match body.rsplit_once('\n') {
        Some((printed, _result)) => format!("{printed}\n"),
        None => String::new(),
    }
}

/// A `&self` method reached through a `T: Peek` bound runs the concrete impl.
///
/// Before D-80 this program compiled and printed `E5005/VM: no such function
/// Peek::peek`.
const THROUGH_A_BOUND: &str = r#"pub trait Peek { fn peek(&self) -> u64 eff() cost(time <= 8, work <= 8, mem = 0); }

pub struct P { n: u64 }

impl Peek for P {
  fn peek(&self) -> u64
    eff() cost(time <= 8, work <= 8, mem = 0)
  {
    self.n
  }
}

pub fn drive[T: Peek](x: &T) -> u64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  x.peek()
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let p = P { n: 5 };
  println!("{}", drive(&p));
  0
}
"#;

#[test]
fn a_trait_method_on_a_type_parameter_reaches_the_impl() {
    let out = run_vm("through_bound", THROUGH_A_BOUND);
    assert_eq!(out, "5\n", "the instance's impl is what runs: {out}");
}

/// A `&mut self` method reached through a bound writes through to the caller's
/// value. The receiver form itself is D-78; this is the dispatch half.
#[test]
fn a_mut_receiver_through_a_bound_writes_through() {
    let src = r#"pub trait Fill { fn fill(&mut self, piece: &str) -> u64 eff() cost(time <= 16, work <= 16, mem <= 64); }

pub struct Sink { text: own String }

impl Fill for Sink {
  fn fill(&mut self, piece: &str) -> u64
    eff() cost(time <= 16, work <= 16, mem <= 64)
  {
    self.text.push_str(piece);
    self.text.len()
  }
}

pub fn twice[S: Fill](s: &mut S, piece: &str) -> u64
  eff() cost(time <= 32, work <= 32, mem <= 128)
{
  let first = s.fill(piece);
  let second = s.fill(piece);
  first + second
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 128, work <= 128, mem <= 512)
{
  let mut sink = Sink { text: String::new() };
  let written = twice(&mut sink, "ab");
  println!("{} {}", sink.text.as_str(), written);
  sink.text.free();
  0
}
"#;
    let out = run_vm("mut_through_bound", src);
    assert_eq!(out, "abab 6\n", "{out}");
}

/// A trait method that returns `Self` returns the parameter: the instance's
/// return type is `P`, not the placeholder.
#[test]
fn a_self_returning_trait_method_becomes_the_parameter() {
    let src = r#"pub trait Dup { fn dup2(&self) -> Self eff() cost(time <= 8, work <= 8, mem <= 16); }

pub struct P { n: u64 }

impl Dup for P {
  fn dup2(&self) -> P
    eff() cost(time <= 8, work <= 8, mem <= 16)
  {
    P { n: self.n * 2u64 }
  }
}

pub fn twice[T: Dup](x: &T) -> T
  eff() cost(time <= 16, work <= 16, mem <= 32)
{
  x.dup2()
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let p = P { n: 21 };
  let q = twice(&p);
  println!("{}", q.n);
  0
}
"#;
    let out = run_vm("self_returning", src);
    assert_eq!(out, "42\n", "{out}");
}

/// One runtime is a bug report, not a proof: `lat test --backend both` runs the
/// same test in both executors and compares what each printed. `DIVERGED` marks
/// a difference, so its absence is the differential result.
#[test]
fn dispatch_through_a_bound_agrees_between_the_executors() {
    let src = r#"pub trait Peek { fn peek(&self) -> u64 eff() cost(time <= 8, work <= 8, mem = 0); }

pub trait Fill { fn fill(&mut self, piece: &str) -> u64 eff() cost(time <= 16, work <= 16, mem <= 64); }

pub struct P { n: u64 }

impl Peek for P {
  fn peek(&self) -> u64
    eff() cost(time <= 8, work <= 8, mem = 0)
  {
    self.n
  }
}

pub struct Sink { text: own String }

impl Fill for Sink {
  fn fill(&mut self, piece: &str) -> u64
    eff() cost(time <= 16, work <= 16, mem <= 64)
  {
    self.text.push_str(piece);
    self.text.len()
  }
}

pub fn peek_of[T: Peek](x: &T) -> u64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  x.peek()
}

pub fn fill_twice[S: Fill](s: &mut S, piece: &str) -> u64
  eff() cost(time <= 32, work <= 32, mem <= 128)
{
  let first = s.fill(piece);
  let second = s.fill(piece);
  first + second
}

#[test]
fn both_executors_dispatch_the_same_way(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 128, work <= 128, mem <= 256)
{
  let p = P { n: 5 };
  let mut sink = Sink { text: String::new() };
  let written = fill_twice(&mut sink, "ab");
  println!("{} {} {}", peek_of(&p), sink.text.as_str(), written);
  sink.text.free();
  true
}
"#;
    let p = scratch("both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(0), "{}{}", text, stderr(&o));
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// The impl is the whole point of the bound: without it the call has no callee,
/// and that is a checking error, not a missing symbol in a backend.
#[test]
fn a_type_argument_without_the_impl_is_rejected_at_check_time() {
    let src = r#"pub trait Peek { fn peek(&self) -> u64 eff() cost(time <= 8, work <= 8, mem = 0); }

pub struct Q { n: u64 }

pub fn drive[T: Peek](x: &T) -> u64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  x.peek()
}

pub fn main() -> i64 { let q = Q { n: 5 }; drive(&q) as i64 }
"#;
    let p = scratch("missing_impl", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_ne!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("E2001/TRAIT_IMPL_MISSING"), "{text}");
    assert!(text.contains("Peek"), "{text}");
    assert!(text.contains('Q'), "{text}");
}
