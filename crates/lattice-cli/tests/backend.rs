//! `lat test --backend vm|jit|native|both|all` (D-70).
//!
//! All three executors are the default, and the single-executor modes are an
//! explicit request rather than a silent degradation. What these tests pin down is
//! that each mode really uses the executor it names — the discriminating program is
//! a genuine VM/native divergence (D-67), so "vm" and "native" cannot both be the
//! same code path — plus the cases where a comparison could not happen: that must be
//! reported, never turned into a silent pass.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn lat_with_path(args: &[&str], path: &str) -> Output {
    Command::new(BIN)
        .args(args)
        .env("PATH", path)
        .output()
        .expect("run lat")
}

fn file(name: &str, src: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-backend-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::write(&p, src).unwrap();
    p
}

fn stdout(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

const AGREEING: &str = "#[test]\npub fn adds() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 2u64\n}\n\n#[test]\npub fn units() -> bool\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  true\n}\n";

/// `u64::MAX << 1` used to be the repository's one honest divergence: a trap in the
/// VM and a wrapped `shl` natively. D-75 settled it the way §3.3 states the
/// obligation — a shift owes its *amount*, not its value — so both executors now
/// discard the bit that leaves the width and agree on `18446744073709551614`.
const WRAPPING_SHIFT: &str = "#[test]\npub fn overflowing_shift() -> bool\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  (u64::MAX << 1u64) == 18446744073709551614u64\n}\n";

/// The permanent asymmetry between the executors: the §12.2 derived-`Debug`
/// traversal is a VM-side reflective walker with no native runtime (D-65). One
/// executor runs this program; the other refuses it with its own diagnostic.
const VM_ONLY: &str = "use std::fmt;\n\n#[derive(Debug)]\npub struct Outer { a: i64 }\n\n#[test]\npub fn formats_a_derived_debug() -> bool\n  eff() cost(time <= 8, work <= 8, mem <= 64)\n{\n  let text = try fmt::to_string(&Outer { a: 1 }) else |e| { return false; };\n  let ok = text.as_str() == \"Outer { a: 1 }\";\n  text.free();\n  ok\n}\n";

/// A loop that builds an aggregate per iteration used to emit its `alloca`
/// inside the loop body, so a `-O0` build — exactly what `lat build` produces —
/// grew the stack by the slot size per iteration and died by SIGSEGV at about
/// 131 000 iterations, where the VM kept counting (DEVIATIONS D-91). The slots
/// now live at the top of the entry block, once per function.
#[test]
fn a_long_loop_with_an_aggregate_keeps_its_stack() {
    const SRC: &str = "pub fn main(n: u64) -> i64 {\n  let mut i = 0u64;\n  let mut acc = 0u64;\n  while i < n {\n    let o = Some(i);\n    let x = match o { Some(y) => y, None => 0u64 };\n    acc = acc + 1u64;\n    let _ = x;\n    i = i + 1u64;\n  }\n  acc as i64\n}\n";
    let p = file("long-loop.lat", SRC);
    let exe = p.with_extension("native");
    let out = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
    ]);
    if out.status.code() != Some(0) {
        let text = stdout(&out);
        assert!(
            text.contains("no C compiler"),
            "build failed for a reason other than a missing toolchain: {text}"
        );
        eprintln!("native: skipped: no C compiler on PATH");
        return;
    }
    // 300 000 iterations is past the size that used to crash; the answer comes
    // back as the exit status's low byte, 300 000 % 256 = 224.
    let run = Command::new(&exe)
        .arg("300000")
        .status()
        .expect("run the native program");
    assert_eq!(run.code(), Some(224), "native exit status");
    let vm = lat(&["run", p.to_str().unwrap(), "--arg", "300000"]);
    assert_eq!(vm.status.code(), Some(0), "{}", stdout(&vm));
    assert_eq!(
        String::from_utf8_lossy(&vm.stdout).trim(),
        "300000",
        "the VM counts the same iterations"
    );
}

/// The default is every executor the host has: the interpreter, machine code and
/// the native backend. A test with no loop never enters machine code, and the note
/// says so instead of implying that a comparison happened (D-70).
#[test]
fn all_executors_run_by_default() {
    let p = file("default.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap()]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("ok      adds (vm+jit+native, jit: no machine code)"),
        "the default is all three executors: {text}"
    );
    assert!(text.contains("backend all"), "{text}");
}

/// `both` stays: the two executors that existed before machine code, and the only
/// mode whose verdict is a claim about the native backend alone.
#[test]
fn backend_both_runs_the_two_original_executors() {
    let p = file("both.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("ok      adds (vm == native)"),
        "`both` is the interpreter against the native backend: {text}"
    );
    assert!(text.contains("backend both"), "{text}");
}

/// `jit` is machine code alone — the mode that answers "does the machine code do
/// the work", with the interpreter's verdict out of the picture.
#[test]
fn backend_jit_runs_machine_code_only() {
    let p = file("jit-only.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "jit"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("ok      adds (jit, no machine code)"),
        "{text}"
    );
    assert!(
        !text.contains("native"),
        "no native work was asked for: {text}"
    );
    assert!(
        !text.contains("(vm)"),
        "the interpreter was not asked: {text}"
    );
}

#[test]
fn backend_vm_runs_the_vm_only() {
    let p = file("vm-only.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "vm"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("ok      adds (vm)"), "{text}");
    assert!(
        !text.contains("native"),
        "no native work was asked for: {text}"
    );
}

#[test]
fn backend_native_runs_the_native_side_only() {
    let p = file("native-only.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "native"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("ok      adds (native, exit 0)"), "{text}");
    assert!(
        !text.contains("(vm)"),
        "the VM was not asked to run: {text}"
    );
}

/// `u64::MAX << 1` wraps in both executors (D-75), so the modes now agree on the
/// program that used to pin the divergence.
#[test]
fn a_shift_that_used_to_diverge_now_agrees() {
    let p = file("wrapping.lat", WRAPPING_SHIFT);
    let path = p.to_str().unwrap();

    let vm = lat(&["test", path, "--backend", "vm"]);
    let text = stdout(&vm);
    assert_eq!(vm.status.code(), Some(0), "{text}");
    assert!(text.contains("ok      overflowing_shift (vm)"), "{text}");

    let both = lat(&["test", path]);
    let text = stdout(&both);
    assert_eq!(both.status.code(), Some(0), "{text}");
    assert!(
        text.contains("ok      overflowing_shift (vm+jit+native, jit: no machine code)"),
        "all three executors must agree on a wrapping `<<`: {text}"
    );
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// A closure literal becomes an ordinary function whose leading parameters are its
/// captures (D-93), so the three executors must agree on a program that calls one —
/// including inside a loop, where the JIT compiles it and the comparison is real.
const CLOSURE_CALLS: &str = "#[test]\npub fn captures() -> bool\n  eff() cost(time <= 128, work <= 128, mem = 0)\n{\n  let k = 3u64;\n  let f = |x: u64| x + k;\n  let mut i = 0u64;\n  let mut acc = 0u64;\n  while i < 10u64 {\n    acc = acc + f(i);\n    i = i + 1u64;\n  }\n  acc == 75u64\n}\n";

#[test]
fn a_captured_closure_agrees_across_executors() {
    let p = file("closure-calls.lat", CLOSURE_CALLS);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "all"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("ok      captures (vm+jit+native, jit:") && !text.contains("no machine code"),
        "a closure in a loop must run in machine code too, not only in the VM: {text}"
    );
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// The three modes are three different answers about the same program, and each one
/// is the answer its own executor produced: the derived-`Debug` traversal runs in the
/// VM and cannot be built for a native target (D-65).
#[test]
fn each_backend_is_really_used() {
    let p = file("vm-only-runtime.lat", VM_ONLY);
    let path = p.to_str().unwrap();

    // The VM has the reflective walker, so the test runs there — and only there.
    let vm = lat(&["test", path, "--backend", "vm"]);
    let text = stdout(&vm);
    assert_eq!(vm.status.code(), Some(0), "{text}");
    assert!(
        text.contains("ok      formats_a_derived_debug (vm)"),
        "{text}"
    );
    assert!(!text.contains("native"), "{text}");

    // Native asked for exactly what does not exist, and names the traversal.
    let native = lat(&["test", path, "--backend", "native"]);
    let text = stdout(&native);
    assert_ne!(native.status.code(), Some(0), "{text}");
    assert!(text.contains("FAILED"), "{text}");
    assert!(text.contains("E5005"), "{text}");
    assert!(text.contains("no runtime for this target"), "{text}");
    assert!(text.contains("__lat_derive_debug"), "{text}");

    // The default: the VM verdict stands, machine code runs it too, and the
    // comparison that did not happen is named rather than turned into a silent pass.
    let both = lat(&["test", path]);
    let text = stdout(&both);
    assert!(text.contains("native: skipped: E5005"), "{text}");
    assert!(text.contains("no runtime for this target"), "{text}");
    assert!(
        text.contains("ok      formats_a_derived_debug (vm+jit, jit: no machine code)"),
        "{text}"
    );
}

/// A test that answers `false` in both executors is an ordinary failure, not a
/// divergence — otherwise every red test would also look like a broken executor.
#[test]
fn a_failing_test_is_not_a_divergence() {
    let p = file(
        "fails.lat",
        "#[test]\npub fn wrong() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 3u64\n}\n",
    );
    let out = lat(&["test", p.to_str().unwrap()]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("FAILED  wrong"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

#[test]
fn an_unknown_backend_is_a_usage_error() {
    let p = file("bad-backend.lat", AGREEING);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "wasm"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(2), "{text}");
    assert!(
        text.contains("`--backend wasm`: expected `vm`, `jit`, `native`, `both` or `all`"),
        "{text}"
    );
}

#[test]
fn backend_outside_a_test_source_is_a_usage_error() {
    let out = lat(&["test", "--suite", "all", "--backend", "vm"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(2), "{text}");
    assert!(text.contains("`--backend` needs a source file"), "{text}");
}

/// No C compiler means no second executor. The VM verdict still stands, and the
/// missing comparison is reported — claiming verification would be a lie.
#[test]
fn no_c_compiler_is_not_a_failure() {
    let p = file("no-clang.lat", AGREEING);
    let dir = lattice_tool::scratch::base()
        .join(format!("lat-backend-empty-path-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let out = lat_with_path(&["test", p.to_str().unwrap()], dir.to_str().unwrap());
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains("native: skipped: no C compiler on PATH"),
        "{text}"
    );
    assert!(text.contains("ok      adds"), "{text}");
}

/// … but `--backend native` asked for precisely what is missing, so that is a
/// rejection: answering with the VM would be answering a different question.
#[test]
fn native_without_a_compiler_is_a_rejection() {
    let p = file("no-clang-native.lat", AGREEING);
    let dir = lattice_tool::scratch::base()
        .join(format!("lat-backend-empty-path2-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let out = lat_with_path(
        &["test", p.to_str().unwrap(), "--backend", "native"],
        dir.to_str().unwrap(),
    );
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("native execution is not available"), "{text}");
}

/// One red test in a batch is red on its own: the batch's `V:0` marker is a
/// verdict, not a broken comparison, so the other test in the same process still
/// passes.
#[test]
fn a_batched_failure_belongs_to_the_test_that_failed() {
    const SRC: &str = "#[test]\npub fn right() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 2u64\n}\n\n#[test]\npub fn wrong() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1u64 + 1u64 == 3u64\n}\n";
    let p = file("batch-fail.lat", SRC);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "all"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("ok      right (vm+jit+native"), "{text}");
    assert!(text.contains("FAILED  wrong"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// A test that dies takes the rest of the batch with it, so the tests behind it
/// are linked and run one by one instead of being reported as "no observation".
/// The trapped test still says what the interpreter said about the trap.
#[test]
fn a_batch_that_dies_falls_back_to_one_process_per_test() {
    const SRC: &str = "#[test]\npub fn before() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  true\n}\n\n#[test]\npub fn boom() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  18446744073709551615u64 + 1u64 == 0u64\n}\n\n#[test]\npub fn after() -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  true\n}\n";
    let p = file("batch-dies.lat", SRC);
    let out = lat(&["test", p.to_str().unwrap()]);
    let text = stdout(&out);
    assert_ne!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("ok      before (vm+jit+native"), "{text}");
    assert!(text.contains("ok      after (vm+jit+native"), "{text}");
    assert!(text.contains("checked arithmetic"), "{text}");
}

/// `INT_MIN / -1` is the one overflowing signed division. There is no
/// DivOverflow obligation — divisor-zero is contractual and fully
/// static (D-58 audit, 2026-12-30) — so the check is operational:
/// the VM traps with checked arithmetic and native lowers signed
/// `div` through the trap helper (`llvm.trap`, SIGILL), never through
/// a plain `sdiv` (poison). A plain `sdiv` here used to answer garbage
/// natively while the VM trapped.
#[test]
fn int_min_div_minus_one_traps_on_both_executors() {
    const SRC: &str = r#"#[test]
pub fn int_min_div_minus_one() -> bool
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let m: i64 = -9223372036854775808;
  m / -1 == 0i64
}
"#;
    let p = file("div-overflow.lat", SRC);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = stdout(&out);
    assert_ne!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("checked arithmetic"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// The remainder at the same edge is defined, not a trap: `INT_MIN % -1`
/// is 0 in the VM, and native lowers signed `mod` with a safe
/// denominator. Plain signed division away from the edge agrees too.
#[test]
fn int_min_mod_minus_one_and_signed_division_agree() {
    const SRC: &str = r#"#[test]
pub fn int_min_mod_and_signed_division() -> bool
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  let m: i64 = -9223372036854775808;
  m % -1 == 0i64 && 10i64 / 3 == 3i64 && -10i64 / 3 == -3i64 && 10i64 / -3 == -3i64
}
"#;
    let p = file("div-edge.lat", SRC);
    let out = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}
