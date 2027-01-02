//! A closure value executes on both executors (D-93, closed 2026-12-31).
//!
//! D-93 recorded the split: `lat check` accepted a call through a `FnPtr`
//! value and *both* executors failed on it —
//!
//! ```text
//! VM:     E5005/VM: no such function `fnptr:f`
//! native: clang: use of undefined value '@lat_fnptr_f'
//! ```
//!
//! — because the call lowered to a symbol nothing emits. D-108 closed the
//! silent half by refusing every such call; D-93 now gives the value a
//! representation: an environment block (word 0 the trampoline's code
//! pointer, captures after it), a per-(target, visible-signature) trampoline
//! for one uniform `(env, visible…)` ABI, and an indirect call in both
//! executors. The VM checks the visible signature before the callee runs.
//!
//! The measurements below pin the doors D-108 found — a local, a struct field
//! (`(h.f)(3)`), a `FnPtr` parameter, and `f.call(3)` — plus the shapes the
//! fix had to survive: an aggregate capture, a tuple return, a named
//! (generic) function used as a value, and a closure inside a generic
//! function. The one asymmetry left is honest: a native program answers
//! through its exit status, so the small answers are asserted there and the
//! full answers in the VM's stdout.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn write_source(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-fnptr-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run(sub: &str, name: &str, src: &str) -> Output {
    let p = write_source(name, src);
    lattice_tool::driver::with_driver(BIN, |d| d.run(&[sub, p.to_str().unwrap()], &[], None).into_output())
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// Run on the VM and return its stdout answer.
fn vm_answer(name: &str, src: &str) -> String {
    let p = write_source(name, src);
    let out = lattice_tool::driver::with_driver(BIN, |d| d.run(&["run", p.to_str().unwrap()], &[], None).into_output());
    assert!(
        out.status.success(),
        "`{name}` did not run on the VM: {}",
        text(&out)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

/// Build and run natively; the answer is the process exit status. `None`
/// means the host has no C compiler, the same skip `tests/backend.rs` takes.
fn native_answer(name: &str, src: &str) -> Option<i32> {
    let p = write_source(name, src);
    let exe = p.with_extension("native");
    let out = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &[
                "build",
                p.to_str().unwrap(),
                "--target",
                "llvm",
                "-o",
                exe.to_str().unwrap(),
            ],
            &[],
            None,
        )
        .into_output()
    });
    if !out.status.success() {
        let t = text(&out);
        assert!(
            t.contains("no C compiler"),
            "`{name}` native build failed: {t}"
        );
        eprintln!("native: skipped: no C compiler on PATH");
        return None;
    }
    let status = Command::new(&exe).status().expect("run the native program");
    Some(status.code().expect("native program died by signal"))
}

/// The D-93 reproduction, verbatim: a closure in a local, called.
const LOCAL: &str = r##"pub fn main() -> i64 {
  let n = 2u64;
  let f = |x: u64| x + n;
  f(3u64) as i64
}
"##;

/// The same value behind a struct field — the "field as call" door.
const FIELD: &str = r##"pub struct Holder { f: FnPtr[u64] }
pub fn main() -> u64 {
  let h = Holder { f: |x: u64| x + 1u64 };
  (h.f)(3u64)
}
"##;

/// A `FnPtr` parameter called twice — a body that is not a vacuous wrapper, so
/// `E7004` does not pre-empt the measurement.
const PARAM: &str = r##"pub fn apply_twice(f: FnPtr[u64], x: u64) -> u64 {
  let a = f(x);
  let b = f(a + 1u64);
  b + 1u64
}
pub fn main() -> u64 {
  let n = 2u64;
  let g = |y: u64| y + n;
  apply_twice(g, 3u64)
}
"##;

/// A method on the closure value: `f.call(3)` is the indirect call spelling.
const METHOD: &str = r##"pub fn main() -> u64 {
  let n = 2u64;
  let f = |x: u64| x + n;
  f.call(3u64)
}
"##;

/// A named function used as a value is a zero-capture closure.
const NAMED: &str = r##"pub fn add_one(x: u64) -> u64 eff() cost(time <= 1, work <= 1, mem = 0) { x + 1u64 }
pub fn main() -> u64 {
  let f = add_one;
  f(4u64) + f(5u64)
}
"##;

/// A generic named function taken as a value, closed by its first call.
const NAMED_GENERIC: &str = r##"pub fn identity[T](x: T) -> T { x }
pub fn main() -> u64 {
  let f = identity;
  f(3u64) + f(4u64)
}
"##;

/// The same, closed by the `FnPtr[u64]` parameter it is passed to.
const NAMED_GENERIC_APPLY: &str = r##"pub fn identity[T](x: T) -> T { x }
pub fn apply_twice(f: FnPtr[u64], x: u64) -> u64 {
  f(x) + f(x + 1u64)
}
pub fn main() -> u64 {
  apply_twice(identity, 3u64) + 100u64
}
"##;

/// A closure literal inside a generic function: the body is instantiated
/// with the enclosing function's arguments.
const CLOSURE_IN_GENERIC: &str = r##"pub fn choose[T](x: T, flag: bool) -> T {
  let f = |y: T| y;
  if flag { f(x) } else { x }
}
pub fn main() -> u64 {
  choose(7u64, true) + choose(8u64, false)
}
"##;

/// An aggregate capture: the environment block stores the aggregate's
/// address natively and the value in the VM's side table.
const AGG_CAPTURE: &str = r##"pub struct Pair { a: u64, b: u64 }
pub fn main() -> u64 {
  let p = Pair { a: 3u64, b: 4u64 };
  let f = |x: u64| x + p.a + p.b;
  f(5u64)
}
"##;

/// A tuple return is one stored aggregate result, on both legs.
const MULTI_RETURN: &str = r##"pub fn main() -> u64 {
  let n = 3u64;
  let f = |x: u64| (x + n, x * n);
  let p = f(4u64);
  p.0 + p.1
}
"##;

/// Creating a closure that is never called still runs the rest.
const UNUSED: &str = r##"pub fn main() -> u64 {
  let n = 2u64;
  let f = |x: u64| x + n;
  5u64
}
"##;

#[test]
fn closure_values_execute_on_both_executors() {
    for (label, name, src, want_vm, want_native) in [
        ("a local", "local", LOCAL, "5", 5),
        ("a struct field", "field", FIELD, "4", 4),
        ("a parameter", "param", PARAM, "9", 9),
        ("a method", "method", METHOD, "5", 5),
        ("a named function value", "named", NAMED, "11", 11),
        (
            "a generic named local",
            "named-generic",
            NAMED_GENERIC,
            "7",
            7,
        ),
        (
            "a generic named argument",
            "named-generic-apply",
            NAMED_GENERIC_APPLY,
            "107",
            107,
        ),
        (
            "a closure in a generic function",
            "closure-in-generic",
            CLOSURE_IN_GENERIC,
            "15",
            15,
        ),
        ("an aggregate capture", "agg-capture", AGG_CAPTURE, "12", 12),
        ("a tuple return", "multi-return", MULTI_RETURN, "19", 19),
        ("created and unused", "unused-exec", UNUSED, "5", 5),
    ] {
        assert_eq!(vm_answer(name, src), want_vm, "`{label}`: VM answer");
        if let Some(code) = native_answer(name, src) {
            assert_eq!(code, want_native, "`{label}`: native answer");
        }
    }
}

#[test]
fn the_shapes_still_without_an_executor_are_refused_where_written() {
    // An `async` closure's body is a future, and no driver exists here.
    let async_out = run(
        "check",
        "async-closure",
        "pub fn main() -> u64 {\n  let f = async |x: u64| x + 1u64;\n  5u64\n}\n",
    );
    let t = text(&async_out);
    assert!(!async_out.status.success(), "async closure accepted: {t}");
    assert!(
        t.contains("E5006/FNPTR_UNEXECUTED"),
        "expected E5006/FNPTR_UNEXECUTED: {t}"
    );
    assert!(
        t.contains("D-93"),
        "the refusal must name the record that owns the gap: {t}"
    );

    // A method other than `call` on a closure value is not an indirect call.
    let method_out = run(
        "check",
        "other-method",
        "pub fn main() -> u64 {\n  let f = |x: u64| x + 1u64;\n  f.apply(3u64)\n}\n",
    );
    let t = text(&method_out);
    assert!(!method_out.status.success(), "`f.apply` accepted: {t}");
    assert!(
        t.contains("E5006/FNPTR_UNEXECUTED"),
        "expected E5006/FNPTR_UNEXECUTED: {t}"
    );

    // A body that mutates its capture needs the mutation written back into
    // the environment by both executors; until then it is refused at the
    // literal, `move` or not (the non-`move` row is the capture matrix's).
    let mut_out = run(
        "check",
        "mutating-move",
        "pub fn main() -> u64 {\n  let mut total = 0u64;\n  let mut add = move |x: u64| { total = total + x; };\n  add(3u64);\n  add(4u64);\n  total\n}\n",
    );
    let t = text(&mut_out);
    assert!(!mut_out.status.success(), "mutating capture accepted: {t}");
    assert!(t.contains("E2007/CAPTURE"), "expected E2007/CAPTURE: {t}");
    assert!(
        t.contains("D-93"),
        "the refusal must name the record that owns the gap: {t}"
    );
}

/// What else works: a closure is inlined where the compiler plans the call, and
/// `par_map` takes a *named* function.
const PAR_MAP: &str =
    "pub fn add_one(x: u64) -> u64 eff() cost(time <= 1, work <= 1, mem = 0) { x + 1u64 }\n\
                       pub fn main() -> u64 {\n\
                       \x20 let a: Arr[u64, 4] = [1u64, 2u64, 3u64, 4u64];\n\
                       \x20 let b = a.par_map(add_one);\n\
                       \x20 b[0]\n\
                       }\n";

#[test]
fn the_supported_path_still_checks_and_runs() {
    let check = run("check", "par-map", PAR_MAP);
    assert!(
        check.status.success(),
        "`par_map` with a named function was refused: {}",
        text(&check)
    );
    let out = run("run", "par-map-run", PAR_MAP);
    assert!(out.status.success(), "it did not run: {}", text(&out));
    assert!(
        text(&out).trim().ends_with('2'),
        "expected `2` (add_one applied to 1): {}",
        text(&out)
    );
}

#[test]
fn creating_a_closure_is_not_a_call() {
    // A closure that is never called runs nothing, so there is no wrong answer
    // to refuse — the same boundary as an unpolled future (`tests/suspension.rs`).
    let out = run("check", "unused", UNUSED);
    assert!(
        out.status.success(),
        "creating a closure was refused: {}",
        text(&out)
    );
}
