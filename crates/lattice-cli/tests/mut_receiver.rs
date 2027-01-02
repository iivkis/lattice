//! `&mut self` receivers (SPEC §2.1, §3.1, §4.2; DEVIATIONS D-78).
//!
//! `&mut T` is a full borrow mode and §3.1 lists `&mut self` among the receiver
//! forms, but the parser only accepted the branch for `& self`: the `&mut self`
//! branch asked for a *hard* keyword (`is_kw("self")`) while `self` lexes as an
//! identifier (`is_soft("self")`), so the branch was unreachable and the
//! parameter fell through to the type parser — `expected ")", found "&"`.
//!
//! The shape this file pins is the one §12.1's formatting sink needs:
//! a type holding an `own String` and a `&mut self` method that appends to that
//! field through the field's own `&mut self` method. Field places exist now
//! (`p.f = e`, DEVIATIONS D-79), but a store *through a borrow* is still refused
//! — `self.text = …` is `E2007/THROUGH_BORROW` — so a receiver is mutated
//! through `&mut`-methods of its fields, and this file is worth exactly what it
//! shows: the mutation reaches the caller's value, in both executors, with the
//! same bytes.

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
        lattice_tool::scratch::base().join(format!("lat-mut-receiver-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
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

fn run_native(name: &str, src: &str) -> (String, i64) {
    let p = scratch(name, src);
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
        "native build failed: {}{}",
        stdout(&o),
        stderr(&o)
    );
    let out = Command::new(&exe).output().expect("run native program");
    (
        String::from_utf8_lossy(&out.stdout).to_string(),
        out.status.code().unwrap_or(-1) as i64,
    )
}

/// The formatting-sink shape: an `own String` inside a struct, appended to
/// through `&mut self`. Before the fix this program did not even parse.
const SINK: &str = r#"pub struct Sink { text: own String }

impl Sink {
  fn put(&mut self, piece: &str) -> u64
    eff() cost(time <= 16, work <= 16, mem <= 64)
  {
    self.text.push_str(piece);
    self.text.len()
  }
  fn twice(&mut self, piece: &str) -> u64
    eff() cost(time <= 32, work <= 32, mem <= 128)
  {
    let first = self.put(piece);
    let second = self.put(piece);
    first + second
  }
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 128, work <= 128, mem <= 512)
{
  let mut sink = Sink { text: String::new() };
  let written = sink.twice("ab");
  println!("{} {}", sink.text.as_str(), written);
  sink.text.free();
  0
}
"#;

#[test]
fn a_mut_receiver_writes_through_to_its_caller() {
    let out = run_vm("write_through", SINK);
    assert_eq!(
        out, "abab 6\n",
        "the receiver's own field is what the caller sees; the u64 is 2 + 4"
    );
}

/// One runtime is a bug report, not a proof: the receiver arrives at the same
/// place in both executors, and the bytes agree.
#[test]
fn a_mut_receiver_agrees_between_the_executors() {
    let (native_out, code) = run_native("write_through_native", SINK);
    let vm_out = run_vm("write_through_vm", SINK);
    assert_eq!(
        vm_out, native_out,
        "the two executors must write the same bytes"
    );
    assert_eq!(code, 0);
}

/// A `&mut self` method in a trait impl is the same receiver form, and the call
/// reaches the impl. It is driven **concretely** here; dispatch through a `T:
/// Fill` bound is `crates/lattice-cli/tests/trait_dispatch.rs` (D-80, closed),
/// and mixing the two would make this file fail for a reason it does not
/// describe.
#[test]
fn a_mut_receiver_works_in_a_trait_impl() {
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

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 128, work <= 128, mem <= 512)
{
  let mut sink = Sink { text: String::new() };
  let first = sink.fill("xy");
  let second = sink.fill("z");
  println!("{} {} {}", sink.text.as_str(), first, second);
  sink.text.free();
  0
}
"#;
    let out = run_vm("trait_receiver", src);
    assert_eq!(out, "xyz 2 3\n", "{out}");
    let (native_out, code) = run_native("trait_receiver_native", src);
    assert_eq!(out, native_out);
    assert_eq!(code, 0);
}
