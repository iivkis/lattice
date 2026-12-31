//! Integer literal range (§2.2, `E1001/INT_LIT_RANGE`): a literal must fit
//! the type it solves to — its suffix, its annotation, or the type solved
//! from operations. The float half is `FLOAT_LIT_RANGE` (D-13); until
//! 2026-12-30 an out-of-range integer literal silently wrapped or widened
//! (`let x: u8 = 256;` checked and printed 256). The signed negative
//! endpoint is the one asymmetry: `128` for `i8` is legitimate only under
//! a negation — `-128i8` — and refused in every positive position.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-int-lit-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("program.lat");
    std::fs::write(&path, src).unwrap();
    path
}

fn stdout(output: &Output) -> String {
    let mut text = String::from_utf8_lossy(&output.stdout).to_string();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    text
}

/// A program whose `main` returns 0 exactly when its assertion holds.
fn prog(body: &str) -> String {
    format!("pub fn main() -> i64 {{\n{body}\n}}\n")
}

fn run_ok(name: &str, src: &str) {
    let path = scratch(name, src);
    let output = lat(&["run", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert_eq!(text.trim(), "0", "{text}");
}

/// The same program, built natively: the exit code is `main`'s return value.
fn native_ok(name: &str, src: &str) {
    use lattice_llvm::toolchain::Toolchain;
    if !Toolchain::detect().can_build_native() {
        return;
    }
    let path = scratch(name, src);
    let bin = path.with_extension("");
    let output = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        bin.to_str().unwrap(),
    ]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let output = Command::new(&bin).output().expect("run native binary");
    assert_eq!(output.status.code(), Some(0), "native exit");
}

fn check_reject(name: &str, src: &str) {
    let path = scratch(name, src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("INT_LIT_RANGE"), "{text}");
}

fn check_ok(name: &str, src: &str) {
    let path = scratch(name, src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
}

#[test]
fn out_of_range_literals_are_refused() {
    // Against an annotation, used or not.
    check_reject("u8-used", &prog("    let x: u8 = 256;\n    x as i64"));
    check_reject("u8-unused", &prog("    let x: u8 = 256;\n    0"));
    check_reject(
        "i64-positive",
        &prog("    let x: i64 = 9223372036854775808;\n    0"),
    );
    check_reject(
        "u64-overflow",
        &prog("    let x: u64 = 18446744073709551616;\n    0"),
    );
    check_reject("hex", &prog("    let x: u16 = 0x10000;\n    0"));
    // By suffix, with no annotation to judge against.
    check_reject("suffix-u8", &prog("    let x = 256u8;\n    0"));
    check_reject("suffix-hex", &prog("    let x = 0x100u8;\n    0"));
    // The negative endpoint's magnitude stands only under a negation.
    check_reject(
        "endpoint-positive",
        &prog("    let x = 128i8;\n    x as i64"),
    );
    check_reject(
        "neg-over-used",
        &prog("    let x: i8 = -129;\n    x as i64"),
    );
    check_reject("neg-over-unused", &prog("    let x: i8 = -129;\n    0"));
    check_reject("neg-over-suffixed", &prog("    let x = -129i8;\n    0"));
    // Observed positively anywhere else, the magnitude does not hide
    // behind a negation elsewhere in the function.
    check_reject(
        "endpoint-aliased",
        &prog("    let a = 128i8;\n    let b = -a;\n    let c = a;\n    c as i64"),
    );
    // Module constants are judged where they are declared.
    check_reject(
        "const-u8",
        "pub const X: u8 = 256;\n\npub fn main() -> i64 {\n    0\n}\n",
    );
    check_reject(
        "const-neg",
        "pub const X: i8 = -129;\n\npub fn main() -> i64 {\n    0\n}\n",
    );
}

#[test]
fn in_range_literals_still_pass() {
    check_ok("u8-max", &prog("    let x: u8 = 255;\n    0"));
    check_ok(
        "neg-endpoint-annotated",
        &prog("    let x: i8 = -128;\n    0"),
    );
    check_ok("neg-endpoint-suffixed", &prog("    let x = -128i8;\n    0"));
    check_ok(
        "i64-min",
        &prog("    let x: i64 = -9223372036854775808;\n    0"),
    );
    check_ok(
        "u64-max",
        &prog("    let x: u64 = 18446744073709551615;\n    0"),
    );
    check_ok(
        "const-endpoint",
        "pub const X: i8 = -128;\n\npub fn main() -> i64 {\n    0\n}\n",
    );
    check_ok(
        "const-max",
        "pub const X: u8 = 255;\n\npub fn main() -> i64 {\n    X as i64\n}\n",
    );
}

#[test]
fn boundary_values_compute() {
    let cases: &[(&str, &str)] = &[
        (
            "u8-max-value",
            "    let x: u8 = 255;\n    if x as i64 == 255 { 0 } else { 1 }",
        ),
        (
            "neg-endpoint-value",
            "    let x = -128i8;\n    if x as i64 == -128 { 0 } else { 1 }",
        ),
        (
            "i64-min-value",
            "    let x: i64 = -9223372036854775808;\n    if x == -9223372036854775808 { 0 } else { 1 }",
        ),
        (
            "u64-max-value",
            "    let x: u64 = 18446744073709551615;\n    if x == 18446744073709551615u64 { 0 } else { 1 }",
        ),
        (
            "unsuffixed-in-u64",
            "    let x: u64 = 256;\n    if x as i64 == 256 { 0 } else { 1 }",
        ),
    ];
    for (name, body) in cases {
        run_ok(name, &prog(body));
        native_ok(name, &prog(body));
    }
}
