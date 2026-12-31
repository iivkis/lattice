//! Two shapes the machine code got wrong and now does not: a right operand that
//! dies into the destination's register (D-133), and the shifts (D-100 item 4).
//!
//! Both are *answers*, not traps, which is why neither the operation matrix nor
//! the benchmark sample could have caught the first one: the matrix compiles one
//! operation per region and the sample never writes `x = x ^ (x & k)`. So the
//! regression is pinned at the level a user would hit it — a whole program, run
//! twice, with the counters proving that the second run went through machine code
//! and not through the interpreter the first run already was.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-d133-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

/// `lat run` with the JIT off: the interpreter's answer, which is the definition.
fn interpreted(name: &str, src: &str, n: &str) -> String {
    let p = scratch(name, src);
    let o = Command::new(BIN)
        .arg("run")
        .arg(p.to_str().unwrap())
        .args(["--arg", n])
        .env("LAT_JIT", "0")
        .output()
        .expect("run lat");
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stdout)
    );
    String::from_utf8_lossy(&o.stdout).trim().to_string()
}

/// The same program through the generator, with `LAT_JIT_STATS=1` for `steps` and
/// `compiled`: a differential test whose right-hand side never entered a compiled
/// body would compare the interpreter with itself.
fn machine(name: &str, src: &str, n: &str) -> (String, u64, u64) {
    let p = scratch(name, src);
    let o: Output = Command::new(BIN)
        .arg("run")
        .arg(p.to_str().unwrap())
        .args(["--arg", n])
        .env("LAT_JIT", "1")
        .env("LAT_JIT_STATS", "1")
        .output()
        .expect("run lat");
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stdout)
    );
    let err = String::from_utf8_lossy(&o.stderr).to_string();
    let count = |word: &str| {
        err.split_whitespace()
            .position(|w| w == word)
            .and_then(|at| err.split_whitespace().nth(at + 1))
            .and_then(|n| n.parse().ok())
            .unwrap_or(0)
    };
    (
        String::from_utf8_lossy(&o.stdout).trim().to_string(),
        count("steps"),
        count("compiled"),
    )
}

/// `x = x ^ (x & 31337)` in a loop (DEVIATIONS D-133).
///
/// The allocator gives the destination the register of an operand that dies at
/// that instruction. When the dying operand is the *right* one, the emitter loaded
/// the left operand into the same register first and then read the right one from
/// it — `t ^ t`, which is 0. The program answered 0 under `LAT_JIT=1` and the
/// correct value under `LAT_JIT=0`.
#[test]
fn a_dying_right_operand_keeps_its_value() {
    const SRC: &str = "
fn main(n: u64) -> u64 {
    let mut x: u64 = 2463534242u64;
    let mut i: u64 = 0u64;
    while (i < n) { x = x ^ (x & 31337u64); i = i + 1u64; }
    x
}
";
    let slow = interpreted("dying-interpreted", SRC, "3");
    let (fast, steps, compiled) = machine("dying-machine", SRC, "3");
    // The same answer written out: three passes, in Rust, so a shared mistake
    // between the two executors is not called agreement.
    let mut want: u64 = 2_463_534_242;
    for _ in 0..3 {
        want ^= want & 31337;
    }
    assert_eq!(slow, want.to_string(), "the interpreter is the definition");
    assert_eq!(fast, slow, "machine code and the interpreter differ");
    assert!(
        compiled >= 1 && steps > 0,
        "no machine code ran: {steps} steps, {compiled} compiled"
    );
}

/// `x = (x << 13) ^ (x >> 7)` in a loop: the two operations the generator had no
/// template for until D-100 item 4 (DEVIATIONS D-100).
///
/// The count is a literal below 64 here — the checker's own obligation — so this
/// pins the common case; the three answers of a shift (in the lane, past it, past
/// 128) are the operation matrix's business, which builds the plan directly.
#[test]
fn shifts_run_in_machine_code_and_agree() {
    const SRC: &str = "
fn main(n: u64) -> u64 {
    let mut x: u64 = 2463534242u64;
    let mut i: u64 = 0u64;
    while (i < n) { x = (x << 13u64) ^ (x >> 7u64); i = i + 1u64; }
    x
}
";
    let slow = interpreted("shift-interpreted", SRC, "5");
    let (fast, steps, compiled) = machine("shift-machine", SRC, "5");
    let mut want: u64 = 2_463_534_242;
    for _ in 0..5 {
        want = (want << 13) ^ (want >> 7);
    }
    assert_eq!(slow, want.to_string(), "the interpreter is the definition");
    assert_eq!(fast, slow, "machine code and the interpreter differ");
    assert!(
        compiled >= 1 && steps > 0,
        "no machine code ran: {steps} steps, {compiled} compiled"
    );
}
