//! The benchmark programs of `scripts/bench/` (docs/BENCH.md).
//!
//! A benchmark is a claim with a number attached, so the programs are kept
//! honest the same way the fixtures are: each one runs in the VM *and* as a
//! native executable, prints the same answer, and exits 0 on both sides. The
//! sizes here are tiny on purpose — what is checked is not the timing (that is
//! `scripts/bench/run.sh`) but that the two executors agree on the same program,
//! which is the invariant every timing in the document rests on.
//!
//! `scripts/bench/run.sh` re-checks the same thing at the measurement size; the
//! harness fails rather than reporting a fast wrong answer.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn fixture(name: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../scripts/bench")
        .join(format!("{name}.lat"));
    path.canonicalize()
        .unwrap_or_else(|e| panic!("no benchmark program at {}: {e}", path.display()))
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).to_string()
}

/// The VM's answer: the program prints it and returns `()`, so the exit status
/// is a success signal instead of the answer's low byte.
fn vm(name: &str, arg: u64) -> String {
    let arg = arg.to_string();
    let o = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &["run", fixture(name).to_str().unwrap(), "--arg", &arg],
            &[],
            None,
        )
        .into_output()
    });
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    stdout(&o).trim().to_string()
}

/// The native answer, or `None` when this host cannot build one at all (no C
/// compiler): the comparison is then reported as skipped, not claimed.
fn native(name: &str, arg: u64) -> Option<String> {
    let exe = lattice_tool::scratch::base()
        .join(format!("lat-bench-{}", std::process::id()))
        .join(name);
    std::fs::create_dir_all(exe.parent().unwrap()).unwrap();
    let o = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &[
                "build",
                fixture(name).to_str().unwrap(),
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
    if o.status.code() != Some(0) {
        let text = format!("{}{}", stdout(&o), stderr(&o));
        assert!(
            text.contains("no C compiler") || text.contains("clang"),
            "build {name} failed: {text}"
        );
        return None;
    }
    let run = Command::new(&exe)
        .arg(arg.to_string())
        .output()
        .expect("run the native program");
    assert_eq!(
        run.status.code(),
        Some(0),
        "native {name} exited with {:?}: {}{}",
        run.status.code(),
        stdout(&run),
        stderr(&run)
    );
    Some(stdout(&run).trim().to_string())
}

fn both(name: &str, arg: u64, expected: &str) {
    let vm_answer = vm(name, arg);
    assert_eq!(vm_answer, expected, "VM answer for {name}");
    match native(name, arg) {
        Some(native_answer) => assert_eq!(native_answer, vm_answer, "native answer for {name}"),
        None => eprintln!("native: skipped: no C compiler on PATH"),
    }
}

#[test]
fn arith_benchmark_agrees() {
    // sum(0..100) = 4950.
    both("arith", 100, "4950");
}

#[test]
fn fib_benchmark_agrees() {
    // fib(15) = 610.
    both("fib", 15, "610");
}

#[test]
fn vec_benchmark_agrees() {
    // The vector pushes 0..100 and drains them: the same 4950.
    both("vec", 100, "4950");
}

#[test]
fn deque_benchmark_agrees() {
    // push_front reverses the order, the sum does not notice: 4950.
    both("deque", 100, "4950");
}

#[test]
fn string_benchmark_agrees() {
    // 100 appends of 8 bytes.
    both("string", 100, "800");
}

#[test]
fn structure_benchmark_agrees() {
    // x_k = 1 + k(k+1)/2 with x_0 = 1, so x_100 = 5051.
    both("structure", 100, "5051");
}
