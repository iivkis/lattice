//! Primitive boundaries are named, not spelled.
//!
//! `u64::MAX` exists so a contract can state a bound *as* the type's bound. The
//! number it replaces is not merely less readable: it says nothing about which
//! type it belongs to, and it does not move when the type does. So the constant
//! is both a value the solver knows and the only spelling a contract may use
//! (`E4001/MAGIC_BOUND`).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-bounds-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    path
}

fn stdout(output: &Output) -> String {
    let mut text = String::from_utf8_lossy(&output.stdout).to_string();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    text
}

fn core_view(path: &Path) -> String {
    stdout(&lat(&["view", "--core", path.to_str().unwrap()]))
}

fn check(name: &str, src: &str) -> (Option<i32>, String) {
    let path = scratch(name, src);
    let output = lat(&["check", path.to_str().unwrap()]);
    (output.status.code(), stdout(&output))
}

/// The constant is a value on both sides: `ret <= u8::MAX` is provable only
/// because the checker knows `u8::MAX` is 255 and that a `u8` is at most that.
#[test]
fn a_primitive_bound_carries_its_value() {
    let (code, text) = check(
        "u8max",
        "pub fn f(x: u8) -> ret: u8\n  ensures ret <= u8::MAX\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n",
    );
    assert_eq!(code, Some(0), "{text}");
}

/// In a body the constant is the same value as the number: identical Core.
#[test]
fn a_primitive_bound_is_a_value_in_a_body() {
    let constant = scratch(
        "body-const",
        "pub fn f() -> ret: u64\n  ensures ret == 0u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  u64::MAX - u64::MAX\n}\n",
    );
    let number = scratch(
        "body-number",
        "pub fn f() -> ret: u64\n  ensures ret == 0u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  18446744073709551615u64 - 18446744073709551615u64\n}\n",
    );
    assert_eq!(
        core_view(&constant),
        core_view(&number),
        "`u64::MAX` must lower to the same value as the literal it names"
    );
}

/// A boundary written as a number in a contract is a rejection that says which
/// constant to use.
#[test]
fn a_boundary_written_as_a_number_is_rejected() {
    let (code, text) = check(
        "magic",
        "pub fn f(x: u64) -> ret: u64\n  requires x <= 18446744073709551615u64\n  ensures ret == x\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    assert_ne!(code, Some(0));
    assert!(text.contains("MAGIC_BOUND"), "{text}");
    assert!(text.contains("u64::MAX"), "{text}");
}

/// The rule reads the comparison, not the digits: `4294967295` compared with a
/// `u64` is not that type's boundary, and `n <= 2147483647` (the §14.10 shape) is
/// a domain limit of the program — demanding `i32::MAX` there would be worse than
/// the number.
#[test]
fn a_number_that_is_not_this_types_boundary_is_left_alone() {
    for (name, src) in [
        (
            "u32-max-on-u64",
            "pub fn f(x: u64) -> ret: u64\n  requires x <= 4294967295u64\n  ensures ret == x\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
        ),
        (
            "sql-text-limit",
            "pub fn f(n: u64) -> ret: u64\n  requires n > 0u64 && n <= 2147483647u64\n  ensures ret == n\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
        ),
        (
            "not-a-boundary",
            "pub fn f(x: u8) -> ret: u8\n  requires x <= 100u8\n  ensures ret == x\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
        ),
    ] {
        let (code, text) = check(name, src);
        assert_eq!(code, Some(0), "{name}: {text}");
    }
}

/// Zero is the minimum of every unsigned type, so `n > 0` must not turn into
/// `n > u64::MIN`: a boundary worth naming is one a reader cannot derive from the
/// type they see.
#[test]
fn zero_is_not_reported_as_a_boundary() {
    let (code, text) = check(
        "zero",
        "pub fn f(n: u64) -> ret: u64\n  requires n > 0u64\n  ensures ret == n\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    assert_eq!(code, Some(0), "{text}");
}

/// `i64::MIN` has no literal of its own — it can only be written as a negated
/// magnitude — so the negative form has to be recognised too.
#[test]
fn a_signed_boundary_is_recognised_in_its_negative_form() {
    let (code, text) = check(
        "magic-min",
        "pub fn f(a: i64) -> ret: i64\n  requires a >= -9223372036854775808i64\n  ensures ret == a\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    assert_ne!(code, Some(0));
    assert!(text.contains("MAGIC_BOUND"), "{text}");
    assert!(text.contains("i64::MIN"), "{text}");
}

/// A number that is not a boundary is just a number.
#[test]
fn an_ordinary_number_is_not_a_boundary() {
    let (code, text) = check(
        "ordinary",
        "pub fn f(x: u64) -> ret: u64\n  requires x <= 1000u64\n  ensures ret == x\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    assert_eq!(code, Some(0), "{text}");
}

/// The number belongs in the constant's definition, not in a contract: defining
/// a value is exactly where a literal is the right thing to write.
#[test]
fn a_constant_definition_may_hold_the_number() {
    let (code, text) = check(
        "const-def",
        "pub const M: u64 = 18446744073709551615u64;\n\npub fn f(x: u64) -> ret: u64\n  requires x <= 1000u64\n  ensures ret == x\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    assert_eq!(code, Some(0), "{text}");
}

/// A constant reaches the solver as its value — otherwise `requires x <= M` with
/// `const M: u64 = 7u64` is a statement about a symbol nothing constrains, and the
/// proof fails with `CE: M=8` (which is what happened before).
#[test]
fn a_constant_reaches_the_solver_as_its_value() {
    let (code, text) = check(
        "const-value",
        "pub const HALF: u64 = 7u64;\n\npub fn f(x: u64) -> ret: u64\n  requires x <= HALF\n  ensures ret <= 7u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  HALF\n}\n",
    );
    assert_eq!(code, Some(0), "{text}");
}

/// A constant defined by an expression is evaluated, not merely stored.
#[test]
fn a_computed_constant_reaches_the_solver() {
    let (code, text) = check(
        "const-computed",
        "pub const N: u64 = 2u64 * 3u64;\n\npub fn f(x: u64) -> ret: u64\n  requires x <= N\n  ensures ret <= 6u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  N\n}\n",
    );
    assert_eq!(code, Some(0), "{text}");
}

/// A constant may define a derived body, and the body is the number it holds.
#[test]
fn a_constant_defines_a_derived_body() {
    let constant = scratch(
        "const-derived",
        "pub const M: u64 = 42u64;\n\npub fn f() -> ret: u64\n  ensures ret == M\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    let number = scratch(
        "const-derived-number",
        "pub fn f() -> ret: u64\n  ensures ret == 42u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    assert_eq!(
        core_view(&constant),
        core_view(&number),
        "the constant must lower to the value it holds"
    );
}

/// A parameter shadows a constant of the same name: a contract about the
/// parameter is not a contract about the constant.
#[test]
fn a_parameter_shadows_a_constant_of_the_same_name() {
    let (code, text) = check(
        "const-shadow",
        "pub const K: u64 = 5000u64;\n\npub fn f(K: u64) -> ret: u64\n  requires K <= 10u64\n  ensures ret <= 10u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  K\n}\n",
    );
    assert_eq!(
        code,
        Some(0),
        "the parameter, not the constant, is what `K` means here: {text}"
    );
}

/// D-115: a `pub const` of a library module resolves in a program — by
/// import, by full path, and (for `core::*`, as with functions) bare — as
/// its value, exactly like a program's own constant. Before this,
/// `core::numeric::U64_MAX` was `E1004/UNKNOWN_NAME` in every spelling,
/// so the boundary was written as a literal at each use.
fn run_main(name: &str, src: &str) -> Option<i32> {
    let path = scratch(name, src);
    lat(&["run", path.to_str().unwrap()]).status.code()
}

#[test]
fn a_library_pub_const_resolves_by_import() {
    let code = run_main(
        "lib-const-import",
        "use core::numeric::U64_MAX;\n\npub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  if U64_MAX % 7u64 == 1u64 { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, Some(0));
}

#[test]
fn a_library_pub_const_resolves_by_full_path() {
    let code = run_main(
        "lib-const-path",
        "pub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  if core::numeric::U64_MAX % 7u64 == 1u64 { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, Some(0));
}

#[test]
fn a_library_pub_const_resolves_bare_like_a_core_function() {
    let code = run_main(
        "lib-const-bare",
        "pub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  if U64_MAX % 7u64 == 1u64 { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, Some(0));
}

#[test]
fn a_group_import_resolves_a_library_const() {
    let code = run_main(
        "lib-const-group",
        "use core::numeric::{U64_MAX};\n\npub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  if U64_MAX % 7u64 == 1u64 { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, Some(0));
}

/// The program's own constant shadows the imported library one: the
/// program table is consulted before the standard table.
#[test]
fn a_program_constant_shadows_the_library_one() {
    let code = run_main(
        "lib-const-shadow",
        "use core::numeric::U64_MAX;\n\npub const U64_MAX: u64 = 3u64;\n\npub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  if U64_MAX % 7u64 == 3u64 { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, Some(0));
}

/// The `u32` boundary is named the same way, in the same module.
#[test]
fn the_u32_boundary_resolves_like_the_u64_one() {
    let code = run_main(
        "lib-const-u32",
        "pub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  if core::numeric::U32_MAX % 7u32 == 3u32 { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, Some(0));
}

/// A name that is not a constant of any standard module is still
/// `E1004/UNKNOWN_NAME` — the standard table answers only for what the
/// library actually declares. (`U16_MAX`/`U32_MAX`/`U64_MAX` all exist;
/// there is no 24-bit width.)
#[test]
fn an_undeclared_library_const_stays_unknown() {
    let (code, text) = check(
        "lib-const-absent",
        "pub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  if core::numeric::U24_MAX == 65535u16 { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("E1004/UNKNOWN_NAME"), "{text}");
}

/// The imported constant reaches the solver as its value: `x == U64_MAX`
/// proves `ret == u64::MAX` only if the name carries its number (the
/// D-74 substitution, across the library boundary).
#[test]
fn a_library_const_reaches_the_solver_as_its_value() {
    let (code, text) = check(
        "lib-const-solver",
        "use core::numeric::U64_MAX;\n\npub fn f(x: u64) -> ret: u64\n  requires x == U64_MAX\n  ensures ret == u64::MAX\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n",
    );
    assert_eq!(code, Some(0), "{text}");
}
