//! Which closure calls execute, and which are still refused (D-93).
//!
//! D-93 recorded the split: `lat check` accepted a call through a `FnPtr` value
//! and *both* executors failed on it —
//!
//! ```text
//! VM:     E5005/VM: no such function `fnptr:f`
//! native: clang: use of undefined value '@lat_fnptr_f'
//! ```
//!
//! — because the call lowered to a symbol nothing emits. The gap had four doors:
//! a local, a struct field (`(h.f)(3)` used to reach the VM as `unsupported LIR
//! op: field index out of range`, because the ghosted field never existed in the
//! aggregate), a `FnPtr` *parameter*, and a method on the value (`f.call(3)`
//! became `Builtin("FnPtr::call")`).
//!
//! A closure literal now becomes a real Core function whose leading parameters
//! are its captures, so a call the lowering can resolve — a local, or `f.call(x)`
//! on one — is an ordinary direct call that both executors run. What is left is
//! a `FnPtr` the lowering cannot resolve: one that travelled through a parameter
//! or a struct field, because this build has no indirect-call form. Those stay
//! refused at `check`, which is the point: no program reaches a runtime failure,
//! and no wrong answer is produced.
//!
//! The positive side is not decoration: `par_map` with a named function must keep
//! working end to end, and a callable closure must return the same answer in the
//! VM and natively. If either stops working, this test fails before a user finds
//! out.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(sub: &str, name: &str, src: &str) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-fnptr-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    Command::new(BIN)
        .args([sub, p.to_str().unwrap()])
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

/// The D-93 reproduction, verbatim: a closure in a local, called.
const LOCAL: &str = "pub fn main() -> i64 {\n\
                     \x20 let n = 2u64;\n\
                     \x20 let f = |x: u64| x + n;\n\
                     \x20 f(3u64) as i64\n\
                     }\n";

/// The same value behind a struct field — the "field as call" door.
const FIELD: &str = "pub struct Holder { f: FnPtr[u64] }\n\
                     pub fn main() -> u64 {\n\
                     \x20 let h = Holder { f: |x: u64| x + 1u64 };\n\
                     \x20 (h.f)(3u64)\n\
                     }\n";

/// A `FnPtr` parameter called twice — a body that is not a vacuous wrapper, so
/// `E7004` does not pre-empt the measurement.
const PARAM: &str = "pub fn apply_twice(f: FnPtr[u64], x: u64) -> u64 {\n\
                     \x20 let a = f(x);\n\
                     \x20 let b = f(a + 1u64);\n\
                     \x20 b + 1u64\n\
                     }\n\
                     pub fn main() -> u64 {\n\
                     \x20 let n = 2u64;\n\
                     \x20 let g = |y: u64| y + n;\n\
                     \x20 apply_twice(g, 3u64)\n\
                     }\n";

/// A method on the closure value: `f.call(3)` used to lower to a phantom
/// `FnPtr::call` builtin (the same class as the unknown-method hole of D-107).
const METHOD: &str = "pub fn main() -> u64 {\n\
                      \x20 let n = 2u64;\n\
                      \x20 let f = |x: u64| x + n;\n\
                      \x20 f.call(3u64)\n\
                      }\n";

/// A `FnPtr` that travelled as data has no executor: there is no indirect-call
/// form in this build, so `check` refuses it instead of letting one executor
/// invent a call.
#[test]
fn a_fnptr_that_travelled_as_data_is_refused_in_every_form() {
    for (label, name, src) in [
        ("a struct field", "field", FIELD),
        ("a parameter", "param", PARAM),
    ] {
        let out = run("check", name, src);
        let t = text(&out);
        assert!(
            !out.status.success(),
            "`{label}`: calling a closure value was accepted: {t}"
        );
        assert!(
            t.contains("E5006/FNPTR_UNEXECUTED"),
            "`{label}`: expected E5006/FNPTR_UNEXECUTED, got: {t}"
        );
        assert!(
            t.contains("D-93"),
            "`{label}`: the refusal must name the record that owns the gap: {t}"
        );
    }
}

#[test]
fn run_is_not_the_first_leg_to_say_no() {
    // The whole point: `check` refuses the form it cannot execute, so the VM's
    // `no such function fnptr:f` is no longer how a user learns about this.
    let out = run("run", "param-run", PARAM);
    let t = text(&out);
    assert!(!t.contains("E5005/VM"), "`run` still reached the VM: {t}");
    assert!(t.contains("FNPTR_UNEXECUTED"), "run said: {t}");
}

/// A closure literal called where it is written executes, and both executors
/// answer the same: `f(3) = 3 + 2` for the local, `f.call(3)` for the method
/// form (D-93).
#[test]
fn a_callable_closure_runs_in_both_executors() {
    for (label, name, src) in [
        ("a local", "local-run", LOCAL),
        ("a method", "method-run", METHOD),
    ] {
        let out = run("run", name, src);
        let t = text(&out);
        assert!(out.status.success(), "`{label}`: {t}");
        assert!(
            t.trim().ends_with('5'),
            "`{label}`: expected 5 (3 + 2), got: {t}"
        );
    }
}

/// What does work: a closure is inlined where the compiler plans the call, and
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
    let out = run(
        "check",
        "unused",
        "pub fn main() -> u64 {\n\
         \x20 let n = 2u64;\n\
         \x20 let f = |x: u64| x + n;\n\
         \x20 5u64\n\
         }\n",
    );
    assert!(
        out.status.success(),
        "creating a closure was refused: {}",
        text(&out)
    );
}
