//! The library a program names is the library it runs (SPEC §12.4, §13).
//!
//! A standard declaration used to be a *signature*: a call to `core::numeric::
//! is_even` type checked, got a cost and an effect set, and lowered to a call of
//! a function nobody emitted — the VM answered `no such function` and the native
//! backend called a symbol that did not exist. These tests are the contract that
//! closed it: what a program names is linked into it, the executors agree on the
//! answer, and the `#[example]` programs the library publishes actually run.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .expect("workspace root")
        .to_path_buf()
}

fn scratch(name: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-stdlib-link-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir.join(name)
}

fn output_text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// Run `src` in the VM and return `(exit code, stdout)`.
fn vm(name: &str, src: &str) -> (i32, String) {
    let path = scratch(&format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    let o = Command::new(BIN)
        .args(["run", "--entry", "main"])
        .arg(&path)
        .output()
        .expect("lat run");
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).trim().to_string(),
    )
}

/// Build `src` for the native target and return what the artifact *returned*.
///
/// The native entry returning `i64` makes the process exit code that value, so
/// the comparison is against the VM's printed result rather than its exit code
/// (which only says the VM ran).
fn native(name: &str, src: &str) -> i32 {
    let path = scratch(&format!("{name}.lat"));
    let bin = scratch(&format!("{name}.native"));
    std::fs::write(&path, src).unwrap();
    let build = Command::new(BIN)
        .arg("build")
        .arg(&path)
        .args(["--target", "llvm", "-o"])
        .arg(&bin)
        .output()
        .expect("lat build");
    assert!(
        build.status.success(),
        "native build failed: {}",
        output_text(&build)
    );
    let o = Command::new(&bin).output().expect("run native artifact");
    assert!(
        o.status.code().is_some(),
        "native artifact was killed: {}",
        output_text(&o)
    );
    o.status.code().unwrap_or(-1)
}

/// The value a program returned, as the VM printed it.
fn returned(name: &str, src: &str) -> i64 {
    let (code, stdout) = vm(name, src);
    assert_eq!(code, 0, "{name} did not run: {stdout}");
    stdout.parse().unwrap_or_else(|_| {
        panic!("{name} printed `{stdout}`, not a value");
    })
}

#[test]
fn a_named_stdlib_function_is_linked_into_the_program() {
    // `core::numeric::is_even` is a library body: nothing in the program writes
    // it, and before linking the call named a function no executor had.
    let src = r#"use core::numeric::is_even;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  if is_even(8u64) { 3 } else { 4 }
}
"#;
    assert_eq!(returned("is_even", src), 3);
    assert_eq!(
        native("is_even", src),
        3,
        "VM and native must agree on linked code"
    );
}

#[test]
fn a_generic_stdlib_function_is_instantiated_at_the_call() {
    // The body is generic over `T` and constructs a `match` on an enum, so the
    // template cannot be lowered before the call site closes `T`: the instance
    // is what the link has to bring, not the template.
    let src = r#"use core::option::Option;
use core::option::unwrap_or;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  let v: Option[u64] = Option::Some(7u64);
  unwrap_or(v, 0u64) as i64
}
"#;
    assert_eq!(returned("unwrap_or", src), 7);
    assert_eq!(native("unwrap_or", src), 7);
}

#[test]
fn a_loop_whose_measure_is_proved_runs_natively_and_in_the_vm() {
    // `sum_to` and `gcd` are the library's checked loops: linking them means the
    // measure obligations travel with the body, and both executors see the same
    // sequence.
    let src = r#"use std::numeric::gcd;
use std::numeric::sum_to;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 8)
{
  sum_to(10u32) as i64 + gcd(48u64, 18u64) as i64
}
"#;
    // 0 + 1 + … + 9 = 45, gcd(48, 18) = 6.
    assert_eq!(returned("loops", src), 51);
    assert_eq!(native("loops", src), 51);
}

#[test]
fn a_function_inside_an_inline_module_is_linked() {
    // `std::ser::json::to_json` lives in an inline `mod json` inside the `ser`
    // file: the module path and the file path are not the same thing, and a link
    // that only knew files would answer `unlinked` for it.
    let src = r#"use std::ser::json::to_json;

#[derive(Serialize)]
pub struct Point { x: u64, y: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 32, work <= 32, mem <= 128)
{
  let p = Point { x: 1u64, y: 2u64 };
  match to_json(&p) {
    Ok(text) => {
      let n = text.len();
      text.free();
      if n > 0u64 { 0 } else { 1 }
    }
    Err(_e) => 1,
  }
}
"#;
    assert_eq!(returned("json", src), 0);
}

#[test]
fn a_program_can_name_a_library_type_and_call_its_impl() {
    // A `core`/`std` *type* is linked like a body. Before this, a program could
    // call `core::numeric::is_even` but could not name `std::sim::clock::Fixed`:
    // the function path was linked and the type path was not, so the struct, its
    // `impl` and the method call all answered `E1004`. The `.now_nanos()` call is
    // the part that proves the impl travelled with the declaration — without it
    // the type would be a bag of fields and the call a name nobody declares.
    let src = r#"use std::sim::clock::Clock;
use std::sim::clock::fixed;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  let c = fixed(500u64);
  // The answer is a boolean because the native leg reports the program's return
  // value as a process exit status, and the OS keeps the low eight bits.
  if c.now_nanos() == 500u64 { 1 } else { 0 }
}
"#;
    assert_eq!(returned("sim_clock", src), 1);
    assert_eq!(
        native("sim_clock", src),
        1,
        "VM and native must agree on a linked provider"
    );
}

#[test]
fn a_seeded_tape_is_reproducible_and_seed_dependent() {
    // The provider is the whole point of `std::sim`: the same seed answers the
    // same words in every executor, and a different seed answers another word. A
    // test that could not rely on both halves would be measuring the platform.
    let src = r#"use std::sim::rand::Draw;
use std::sim::rand::seeded;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 8)
{
  let mut a = seeded(7u64);
  let mut b = seeded(7u64);
  let mut c = seeded(8u64);
  let x = a.draw();
  let y = b.draw();
  let z = c.draw();
  if x == y && x != z { 1 } else { 0 }
}
"#;
    assert_eq!(returned("sim_tape", src), 1);
    assert_eq!(native("sim_tape", src), 1);
}

#[test]
fn a_program_that_names_no_standard_item_gains_no_library_code() {
    // Linking is demand-driven: a program that names nothing from `core`/`std`
    // carries no library body, so `view --core` shows the program and nothing
    // else. The linked case is the same command with one `use` added.
    let plain = r#"use core::numeric::is_even;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  3
}
"#;
    // The same program with the import turned into a call.
    let linked = r#"use core::numeric::is_even;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  if is_even(2u64) { 3 } else { 4 }
}
"#;
    let view = |name: &str, src: &str| {
        let path = scratch(&format!("{name}.lat"));
        std::fs::write(&path, src).unwrap();
        let o = Command::new(BIN)
            .args(["view", "--core"])
            .arg(&path)
            .output()
            .expect("lat view");
        assert_eq!(o.status.code(), Some(0), "{}", output_text(&o));
        String::from_utf8_lossy(&o.stdout).to_string()
    };
    let without = view("view_plain", plain);
    assert!(
        !without.contains("core::numeric"),
        "an unused library body entered the program: {without}"
    );
    let with = view("view_linked", linked);
    assert!(
        with.contains("core::numeric::is_even"),
        "the named body was not linked: {with}"
    );
}

#[test]
fn every_example_in_the_library_runs() {
    // Each `#[example]` is a program with a documented answer: `main` returns 0
    // when the claim holds. Running them is what makes §12.4's "example" mean
    // something stronger than "it type checks" — the library is executable and
    // its examples are true.
    let index =
        lattice_tool::stdlib_index::build(&workspace().join("stdlib")).expect("stdlib index");
    let mut ran = 0usize;
    for entry in index.entries.iter().filter(|e| e.example.is_some()) {
        let src = entry.example.clone().unwrap_or_default();
        let name = entry.path().replace("::", "_");
        let (code, stdout) = vm(&format!("example_{name}"), &src);
        assert_eq!(code, 0, "`{}` example does not run: {stdout}", entry.path());
        ran += 1;
    }
    assert!(ran >= 15, "expected the library's examples, ran {ran}");
}

/// D-127: a derived `Free` on a library type must be callable downstream.
/// Three splice shapes stack here, each measured broken before the fix:
///
/// * the type obtained through an inherent-method key (`PathBuf::from_str`)
///   — the impl landed whole under the type's name and the declaration
///   itself was then never spliced, so the derive had nothing to
///   generate from (`p.free()` was E1004 while `from_str` worked);
/// * a container of the type (`Vec[own PathBuf]`) — the drop-glue check
///   refused the element, and once admitted the glue's monomorphised
///   `T::free` call was rewritten to the bare `PathBuf::free`, a phantom
///   symbol native rejected (the definition is
///   `std::fs::PathBuf::free`); the manual element free and the
///   `v.free()` drain below exercise both the direct and the glue call;
/// * a helper that only *names* the type in its signature — no call
///   consultation, so no key was recorded for the declaration at all.
#[test]
fn a_derived_free_on_a_spliced_type_runs_on_both_legs() {
    let src = r#"use std::fs::PathBuf;

pub fn drop_one(p: own PathBuf) -> u64
  eff() cost(time <= 1024, work <= 1024, mem <= 1024)
{
  let n = p.as_str().len();
  p.free();
  n
}

pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let mut verdict: i64 = 42i64;
  let p = PathBuf::from_str("logs");
  let q = p.join("app.log");
  if drop_one(p) != 4u64 { verdict = -1i64; }
  if q.as_str().len() != 12u64 { verdict = -2i64; }
  q.free();
  let mut v: own Vec[own PathBuf] = Vec::new();
  v.push(PathBuf::from_str("a"));
  v.push(PathBuf::from_str("bb"));
  v.push(PathBuf::from_str("ccc"));
  match v.remove(0u64) {
    Option::Some(x) => { x.free(); }
    Option::None => { verdict = -3i64; }
  }
  if v.len() != 2u64 { verdict = -4i64; }
  v.free();
  verdict
}
"#;
    let (code, out) = vm("derived_free_splice", src);
    assert_eq!(code, 0, "VM leg: {out}");
    assert_eq!(out, "42", "VM leg");
    assert_eq!(native("derived_free_splice", src), 42, "native leg");
}

/// D-127, the signature-only shape: a library type named only in a
/// parameter annotation (never constructed, never called through) must
/// still link its declaration and impls — inherent and derived alike —
/// when a method on it is used. Before the fix both programs were
/// `E1004 unknown method` downstream even though the signature table
/// knew the types.
#[test]
fn a_type_named_only_in_a_signature_still_links_its_impls() {
    let src = r#"use std::fs::PathBuf;
use std::sim::fs::Mem;

pub fn drop_path(p: own PathBuf) -> u64
  eff() cost(time <= 1024, work <= 1024, mem <= 1024)
{
  let n = p.as_str().len();
  p.free();
  n
}

pub fn drop_mem_par(m: own Mem) -> i64
  eff() cost(time <= 1024, work <= 1024, mem <= 1024)
{
  m.free();
  0i64
}
"#;
    let path = scratch("signature_only_names.lat");
    std::fs::write(&path, src).unwrap();
    let o = Command::new(BIN)
        .args(["check"])
        .arg(&path)
        .output()
        .expect("lat check");
    assert_eq!(o.status.code(), Some(0), "check: {}", output_text(&o));
}
