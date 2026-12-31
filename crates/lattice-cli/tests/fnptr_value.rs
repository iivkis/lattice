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
//! on one — is an ordinary direct call that both executors run.
//!
//! **2026-12-31: the value is addressable (D-93, option (b)).** A `FnPtr` is one
//! machine word — the VM writes the callee's index in the program's function
//! table — so a callable can travel as a parameter or a struct field and be
//! called where it arrives: `Op::CallValue` dispatches on the word. What cannot
//! travel is a closure with **captures**: a compiled closure takes its captures as
//! leading parameters and an indirect call passes only the callee's own
//! arguments, so such a value is refused at `check`
//! (`E5006/FNPTR_CAPTURE_LEAVES_FRAME`) instead of being called with a frame it
//! cannot build.
//!
//! The native backend runs the indirect form too (D-93, option (b), native
//! leg): a call through a `FnPtr` is an LLVM indirect call, emitted only when
//! every function whose address is taken agrees with every call site. A program
//! that does not agree is refused with `E5006/FNPTR_SIGNATURE` before any IR is
//! written. The tests below pin both halves.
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

/// A closure with **captures** cannot cross a frame (D-93): the compiled closure
/// takes its captures as leading parameters and an indirect call has nowhere to
/// put them. That is still a `check`-time refusal — the gap the old build had was
/// permitting the program and failing in an executor.
#[test]
fn a_capturing_closure_cannot_cross_a_frame() {
    let out = run("check", "param", PARAM);
    let t = text(&out);
    assert!(
        !out.status.success(),
        "a capturing `FnPtr` was accepted: {t}"
    );
    assert!(
        t.contains("E5006/FNPTR_CAPTURE_LEAVES_FRAME"),
        "expected E5006/FNPTR_CAPTURE_LEAVES_FRAME, got: {t}"
    );
    assert!(
        t.contains("D-93"),
        "the refusal must name the record that owns the gap: {t}"
    );
    // And `run` is still not the first leg to say no.
    let out = run("run", "param-run", PARAM);
    let t = text(&out);
    assert!(!t.contains("E5005/VM"), "`run` still reached the VM: {t}");
    assert!(t.contains("FNPTR_CAPTURE_LEAVES_FRAME"), "run said: {t}");
}

/// A `FnPtr` **parameter** called in the body, with a named function passed to it:
/// the indirect call executes in the VM (D-93 option (b)).
///
/// `apply_twice(sq, 3)`: `sq(3) = 9`, `sq(10) = 100`, `+ 1 = 101`. The body has
/// two calls so `E7004/VACUOUS_WRAPPER` does not pre-empt it.
const PARAM_NAMED: &str = "pub fn sq(x: u64) -> u64 { x * x }\n\n\
                           pub fn apply_twice(f: FnPtr[u64], x: u64) -> u64 {\n\
                           \x20 let a = f(x);\n\
                           \x20 let b = f(a + 1u64);\n\
                           \x20 b + 1u64\n\
                           }\n\n\
                           pub fn main() -> i64 {\n\
                           \x20 apply_twice(sq, 3u64) as i64\n\
                           }\n";

/// The same word stored in a struct field and called through the projection.
const FIELD_RUNNABLE: &str = "pub struct Holder { f: FnPtr[u64] }\n\n\
                              pub fn main() -> i64 {\n\
                              \x20 let h = Holder { f: |x: u64| x + 41u64 };\n\
                              \x20 (h.f)(3u64) as i64\n\
                              }\n";

#[test]
fn a_fnptr_parameter_is_called_in_the_vm() {
    let out = run("run", "param-named", PARAM_NAMED);
    let t = text(&out);
    assert!(out.status.success(), "an indirect call did not run: {t}");
    assert!(
        t.trim().ends_with("101"),
        "expected 101 (sq(3)=9, sq(10)=100, +1): {t}"
    );
}

#[test]
fn a_fnptr_field_is_called_in_the_vm() {
    let out = run("run", "field-runnable", FIELD_RUNNABLE);
    let t = text(&out);
    assert!(
        out.status.success(),
        "a call through a field did not run: {t}"
    );
    assert!(t.trim().ends_with("44"), "expected 44 (3 + 41): {t}");
}

/// Build `src` natively and run it: the exit code, or the build's own text.
fn native_exit(name: &str, src: &str) -> Result<i32, String> {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-fnptr-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src_path = dir.join(format!("{name}.lat"));
    let exe = dir.join(format!("{name}.bin"));
    std::fs::write(&src_path, src).unwrap();
    let built = Command::new(BIN)
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ])
        .output()
        .expect("run lat build");
    if !built.status.success() {
        return Err(text(&built));
    }
    let ran = Command::new(&exe).output().expect("run native");
    Ok(ran.status.code().unwrap_or(-1))
}

/// The indirect call runs natively and agrees with the VM (D-93, native leg):
/// `apply_twice(sq, 3)` is 101 in both executors, and the struct-field form is 44.
#[test]
fn the_indirect_call_runs_natively_and_agrees_with_the_vm() {
    let vm = run("run", "native-param-vm", PARAM_NAMED);
    assert!(vm.status.success(), "{}", text(&vm));
    assert!(text(&vm).trim().ends_with("101"), "VM: {}", text(&vm));
    assert_eq!(native_exit("native-param", PARAM_NAMED), Ok(101));
    assert_eq!(native_exit("native-field", FIELD_RUNNABLE), Ok(44));
}

/// Two call sites with different signatures make the word's callee unknowable
/// to a native call: `apply(one, …)` and `apply(pair, …)` pass a one- and a
/// two-parameter function through the same `FnPtr[u64]` parameter. Native refuses
/// the program by name rather than emitting an unchecked call.
#[test]
fn native_refuses_a_callee_no_call_site_agrees_with() {
    let src = "pub fn pair(x: u64, y: u64) -> u64 { x + y }\n\
               pub fn one(x: u64) -> u64 { x + 1u64 }\n\
               pub fn apply(f: FnPtr[u64], x: u64) -> u64 {\n\
               \x20 let a = f(x);\n\
               \x20 let b = f(a);\n\
               \x20 a + b\n\
               }\n\
               pub fn main() -> i64 { apply(one, 3u64) as i64 + apply(pair, 1u64) as i64 }\n";
    let err = native_exit("native-mismatch", src).expect_err("native built an unchecked call");
    assert!(
        err.contains("E5006/FNPTR_SIGNATURE"),
        "expected the signature refusal: {err}"
    );
    assert!(
        err.contains("pair") && err.contains("D-93"),
        "the refusal must name the callee and the record: {err}"
    );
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

// ---------------------------------------------------------------------------
// D-93, second update: a **named function** used as a value is callable in the
// frame that names it.
//
// The path lowering already gave a function in value position its symbol as the
// payload — the same payload `par_map` reads — so the call site has everything a
// direct call needs: the symbol names a Core function, and the type table knows
// its parameters. That is the zero-capture case, so no environment object and no
// indirect form are involved; what is checked here is that the call is a *call*
// and not a rename: the same answer in both executors, the callee's `requires`
// proved at the caller, and the wrong arity named.
// ---------------------------------------------------------------------------

/// A named function in a local, called twice.
const NAMED: &str =
    "fn inc(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x + 1u64 }\n\
                     pub fn main() -> u64 eff() { let g = inc; g(20u64) + g(21u64) }\n";

/// A callee whose precondition the local path could quietly drop.
const REQUIRES: &str = "fn safe_div(x: u64) -> u64 requires x >= 1u64 eff() cost(time <= 2, work <= 2, mem = 0) { 100u64 / x }\n\
                        pub fn main(n: u64) -> u64 eff() { let f = safe_div; f(n) + f(n + 1u64) }\n";

/// The same program with the precondition discharged at the call site.
const REQUIRES_PROVED: &str = "fn safe_div(x: u64) -> u64 requires x >= 1u64 eff() cost(time <= 2, work <= 2, mem = 0) { 100u64 / x }\n\
                               pub fn main(n: u64) -> u64 eff() { let f = safe_div; f(n + 1u64) + f(n + 2u64) }\n";

#[test]
fn a_named_function_through_a_value_runs_in_both_executors() {
    let checked = run("check", "named-check", NAMED);
    assert!(checked.status.success(), "{}", text(&checked));
    let vm = run("run", "named-run", NAMED);
    assert!(vm.status.success(), "{}", text(&vm));
    assert_eq!(text(&vm).trim(), "43", "VM said: {}", text(&vm));

    // The native leg: the status byte is the entry's value, so 43 arrives as 43.
    let dir = lattice_tool::scratch::base().join(format!("lat-fnptr-{}-named", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("named.lat");
    let exe = dir.join("named.bin");
    std::fs::write(&src, NAMED).unwrap();
    let built = Command::new(BIN)
        .args([
            "build",
            src.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ])
        .output()
        .expect("run lat build");
    assert!(built.status.success(), "build: {}", text(&built));
    let native = Command::new(&exe).output().expect("run native");
    assert_eq!(
        native.status.code(),
        Some(43),
        "native said: {}",
        text(&native)
    );
}

#[test]
fn a_value_call_owes_the_callees_precondition() {
    let out = run("check", "requires-drop", REQUIRES);
    let t = text(&out);
    assert!(!out.status.success(), "the precondition was dropped: {t}");
    assert!(
        t.contains("E2002/UNPROVABLE") && t.contains("requires of safe_div"),
        "expected the callee's precondition to be proved, got: {t}"
    );

    let proved = run("check", "requires-proved", REQUIRES_PROVED);
    assert!(
        proved.status.success(),
        "a discharged precondition was refused: {}",
        text(&proved)
    );
}

#[test]
fn a_wrong_arity_through_a_value_names_the_callee() {
    let out = run(
        "check",
        "value-arity",
        "fn pair(x: u64, y: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x + y }\n\
         pub fn main() -> u64 eff() { let g = pair; g(1u64) }\n",
    );
    let t = text(&out);
    assert!(
        !out.status.success(),
        "a one-argument call of two was accepted: {t}"
    );
    assert!(
        t.contains("E2001/TYPE_MISMATCH") && t.contains("takes 2 argument(s), got 1"),
        "expected the arity diagnostic, got: {t}"
    );
}

#[test]
fn a_named_function_through_a_parameter_is_called_now() {
    // This used to be the remainder of D-93, pinned as a refusal. It is the
    // positive case now: `apply(inc, 41)` is `inc(41) + inc(42) = 42 + 43 = 85`,
    // `apply(inc, 1)` is `2 + 3 = 5`, and `main` makes two calls so
    // `E7004/VACUOUS_WRAPPER` does not pre-empt the measurement.
    let src = "fn inc(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x + 1u64 }\n\
               fn apply(f: FnPtr[u64], x: u64) -> u64 eff() { let a = f(x); a + f(x + 1u64) }\n\
               pub fn main() -> u64 eff() { apply(inc, 41u64) + apply(inc, 1u64) }\n";
    let checked = run("check", "named-param", src);
    assert!(
        checked.status.success(),
        "an indirect call is no longer accepted: {}",
        text(&checked)
    );
    let out = run("run", "named-param-run", src);
    let t = text(&out);
    assert!(out.status.success(), "it did not run: {t}");
    assert!(t.trim().ends_with("90"), "expected 90 (85 + 5): {t}");
}
