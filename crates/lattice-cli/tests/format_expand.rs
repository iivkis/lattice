//! The `format!`/`print!` expansion (SPEC §3.4, §12.2; DEVIATIONS D-35).
//!
//! The forms are builtin, not user macros: the parser validates the literal, and
//! `lattice-expand` turns a valid call into `own String` assembly — a literal run
//! is a `push_str`, a typed hole is a rendered scalar or a derived `Debug`
//! traversal appended to the same string — plus, for the printing forms, exactly
//! one write of the finished line.
//!
//! What is pinned here:
//! * the bytes, in the VM, for every rendering the expansion has: integers of
//!   both signs, `bool`, `char`, floats (shortest round-trip, §12.2), `&str`
//!   (display and debug), escaped bytes and literal braces;
//! * that the native executable writes the *same* bytes and returns the same
//!   code — the expansion is one of the few places where a value is produced by
//!   two independent runtime implementations (Rust in the VM, C natively), so
//!   "runs in both" is not the claim, "agrees" is;
//! * that the effect half is real: printing needs `eff(stdio)` *and* a reachable
//!   `&Cap[stdio]`, and both halves are enforced;
//! * that a hole which cannot be rendered is diagnosed at the hole, not rendered
//!   as something else.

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
    let dir = lattice_tool::scratch::base().join(format!("lat-fmt-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Integration fixtures: `#[test]` roots here print to the real stdout so
    // the executors' bytes can be compared — under the default `strict`
    // profile that sys instantiation at a test root is refused
    // (`E3005/UNPROVIDED`, TESTABILITY §2 rule 6), so the scratch project
    // declares `standard`, the announced choice (as in `tests/buffers.rs`).
    static MANIFEST: std::sync::Once = std::sync::Once::new();
    MANIFEST.call_once(|| {
        std::fs::write(
            dir.join("lat.toml"),
            "[package]\nname = \"fmt-expand\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
    });
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

/// Run in the VM. `lat run` prints the program's own bytes first and the entry
/// result last, so the program's output is everything before the last line.
fn run_vm(name: &str, src: &str) -> (String, String) {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    let text = stdout(&o);
    // The entry's returned value is the last line; everything before it, with its
    // own trailing newline intact, is what the program printed.
    let body = text.strip_suffix('\n').unwrap_or(&text);
    match body.rsplit_once('\n') {
        Some((printed, result)) => (format!("{printed}\n"), result.to_string()),
        None => (String::new(), body.to_string()),
    }
}

/// Build and run natively: `(stdout, exit code)`.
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

fn check(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    (o.status.code().unwrap_or(-1), stdout(&o))
}

/// A `main` that may print: `eff(stdio)` with the capability that justifies it.
fn printing_main(body: &str) -> String {
    format!(
        "pub fn main(cap: &Cap[stdio]) -> i64\n  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 8192)\n{{\n{body}\n  0\n}}\n"
    )
}

// ------------------------------------------------------------------ rendering

/// Every scalar the expansion renders, in one line: an integer of each
/// signedness, `bool`, `char`, a string in both modes, and literal braces.
#[test]
fn scalars_are_rendered_in_the_vm() {
    let src = printing_main(
        r#"  print!("[{}][{}][{}][{}][{}][{:?}][{:?}][{}][{{}}]\n",
         42u64, -7i64, 255u8, true, 'x', "hey", 'y', "z");"#,
    );
    let (out, result) = run_vm("scalars", &src);
    assert_eq!(
        out, "[42][-7][255][true][x][\"hey\"]['y'][z][{}]\n",
        "the rendered line is the program's own output, newline included"
    );
    assert_eq!(result, "0");
}

/// The width of an unsigned value is not the width of its rendering: `u64::MAX`
/// has twenty digits and must not be truncated to a signed value on the way to
/// the formatter.
#[test]
fn unsigned_widths_survive_the_widening() {
    let src = printing_main(
        r#"  print!("{} {} {} {}\n", 18446744073709551615u64, 4294967295u32, 65535u16, 255u8);
  print!("{}\n", -9223372036854775808i64);"#,
    );
    let (out, _) = run_vm("widths", &src);
    assert_eq!(
        out,
        "18446744073709551615 4294967295 65535 255\n-9223372036854775808\n"
    );
}

/// §12.2 fixes the *text* of a float, not only its digits: the shortest decimal
/// that round-trips, exponent form iff `|x| >= 1e16` or `0 < |x| < 1e-4`, no
/// trailing `.0` in `Display`, and in `Debug` a `.` or an exponent always
/// present. The boundary values on both sides of each threshold are here because
/// an off-by-one in a threshold is invisible in the middle of the range.
#[test]
fn floats_are_rendered_shortest_with_the_specified_shape() {
    let src = printing_main(
        r#"  println!("{} {} {} {}", 0.0f64, -0.0f64, 1.0f64, 1.5f64);
  println!("{} {} {}", 0.1f64, 0.25f64, 2.5f64);
  println!("{} {} {}", 9999999999999998.0f64, 1e15f64, 1e16f64);
  println!("{} {} {}", 0.0001f64, 0.00009f64, 0.00001f64);
  println!("{} {} {}", 3.14159265358979f64, 1e300f64, 1e-300f64);
  println!("{} {}", 123456789012345680.0f64, 0.30000000000000004f64);
  println!("{:?} {:?} {:?}", 1.0f64, -2.5f64, 1e16f64);
  println!("{:?} {:?}", 0.0f64, 1e-5f64);
  println!("{} {} {:?}", 0.1f32, 1.0f32, 0.1f32);
  println!("{} {} {:?}", 3.4028235e38f32, 0.33333334f32, 1.0f32);"#,
    );
    let (out, _) = run_vm("floats", &src);
    assert_eq!(
        out,
        "0 -0 1 1.5\n\
         0.1 0.25 2.5\n\
         9999999999999998 1000000000000000 1e16\n\
         0.0001 9e-5 1e-5\n\
         3.14159265358979 1e300 1e-300\n\
         1.2345678901234568e17 0.30000000000000004\n\
         1.0 -2.5 1e16\n\
         0.0 1e-5\n\
         0.1 1 0.1\n\
         3.4028235e38 0.33333334 1.0\n"
    );
}

/// The float renderer is a precision ladder in *both* executors, so a program
/// that prints floats is a differential test of the two ladders. The values are
/// the ones where a shorter decimal does not round-trip and a longer one would:
/// a `f32` hole whose shortest form is one digit (`0.1f32`) and a `f64` hole
/// whose shortest form is seventeen (`1.2345678901234568e17`).
#[test]
fn floats_agree_between_the_executors() {
    let src = printing_main(
        r#"  println!("{} {} {}", 0.1f64, 0.30000000000000004f64, 1e300f64);
  println!("{} {} {:?}", 1e-300f64, -0.0f64, 2.0f64);
  println!("{} {} {:?}", 0.1f32, 0.33333334f32, 3.4028235e38f32);"#,
    );
    let (vm_out, _) = run_vm("float_bytes_vm", &src);
    let (native_out, code) = run_native("float_bytes", &src);
    assert_eq!(
        vm_out, native_out,
        "the two ladders must agree digit for digit"
    );
    assert_eq!(code, 0);
    assert_eq!(vm_out.lines().count(), 3, "{vm_out}");
}

/// `{:?}` escapes what has to be escaped and nothing else: the quote, the
/// backslash, tab/newline, and a control byte as `\u{..}` in lowercase hex.
#[test]
fn debug_escapes_quotes_backslashes_and_control_bytes() {
    let src = printing_main(
        r#"  let raw = "q\"b\\t\tn\nc\u{1}";
  print!("{:?}\n{:?}\n{:?}\n", raw, '"', '\n');"#,
    );
    let (out, _) = run_vm("escapes", &src);
    let mut lines = out.lines();
    assert_eq!(lines.next(), Some(r#""q\"b\\t\tn\nc\u{1}""#));
    assert_eq!(lines.next(), Some(r#"'"'"#));
    assert_eq!(lines.next(), Some(r#"'\n'"#));
}

/// Bytes of a non-ASCII code point are copied through: escaping them would need
/// Unicode tables in the C runtime, and both executors implement the same
/// narrower rule (`strbuf::escape_debug`).
#[test]
fn non_ascii_text_is_copied_through() {
    let src = printing_main(r#"  print!("{} {:?} {:?}\n", "héllo", "héllo", 'é');"#);
    let (out, _) = run_vm("unicode", &src);
    assert_eq!(out, "héllo \"héllo\" 'é'\n");
}

/// `println!` appends exactly one newline, `println!()` prints it alone, and
/// `print!` adds nothing.
#[test]
fn newline_forms_are_exact() {
    let src = printing_main(
        r#"  print!("a");
  println!("b");
  println!();
  print!("c\n");"#,
    );
    let (out, _) = run_vm("newlines", &src);
    assert_eq!(out, "ab\n\nc\n");
}

/// `eprint!`/`eprintln!` are the same assembly written to stderr: stdout stays
/// empty, so a program that logs does not corrupt its own data channel.
#[test]
fn stderr_forms_write_stderr_only() {
    let src = printing_main(
        r#"  eprintln!("to stderr {}\n", 5u8);
  eprint!("and more\n");"#,
    );
    let p = scratch("stderr", &src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "0\n", "only the entry result reaches stdout");
    assert_eq!(stderr(&o), "to stderr 5\n\nand more\n");
}

/// The expansion evaluates each argument once, left to right, and the calls
/// happen where the source says they do — a nested printing call between two
/// holes is not reordered behind the assembly.
#[test]
fn arguments_are_evaluated_left_to_right_exactly_once() {
    let src = printing_main(
        r#"  print!("{} {} {}\n", noisily(1u64, cap), noisily(2u64, cap), noisily(3u64, cap));"#,
    )
    .replace(
        "pub fn main",
        "pub fn noisily(x: u64, cap: &Cap[stdio]) -> u64\n  eff(stdio) cost(time <= 8, work <= 8, mem <= 32)\n{\n  print!(\"<{}>\", x);\n  x\n}\n\npub fn main",
    );
    let (out, _) = run_vm("order", &src);
    assert_eq!(out, "<1><2><3>1 2 3\n");
}

// ----------------------------------------------------------------- form + write

/// `format!` returns the assembled `own String`: its length is the byte length
/// of the rendered line, and the string is freed like any other.
#[test]
fn format_returns_an_owned_string() {
    let src = r#"pub fn main() -> i64 {
  let text: own String = format!("{} {} {:?}", 12u32, "ab", 'c');
  let len = text.len() as i64;
  text.free();
  len
}
"#;
    let (out, result) = run_vm("format_len", src);
    assert_eq!(out, "");
    assert_eq!(result, "9", "`12 ab 'c'` is 9 bytes");
}

/// A `format!` inside a `format!` hole and a `format!` used as a value: the
/// expansion composes, because the result is an ordinary `own String`.
#[test]
fn format_composes() {
    let src = r#"pub fn main() -> i64 {
  let inner: own String = format!("{}", 7u8);
  let n = inner.len() as i64;
  let outer: own String = format!("[{}]", inner.as_str());
  let m = outer.len() as i64;
  outer.free();
  inner.free();
  n * 10 + m
}
"#;
    let (_, result) = run_vm("compose", src);
    assert_eq!(result, "13", "inner is 1 byte, `[7]` is 3");
}

// -------------------------------------------------------------------- natives

/// The native runtime renders the same bytes as the VM. This is the point of the
/// feature and the reason the rendering rule is written down once: the two
/// implementations (Rust's `to_string`/our `escape_debug` in the VM, `snprintf`
/// and the same escape loop in C) have to agree on every line below.
#[test]
fn the_native_executable_prints_the_same_bytes() {
    let src = printing_main(
        r#"  print!("[{}][{}][{}][{}][{}][{:?}][{:?}][{}][{{}}]\n",
     42u64, -7i64, 255u8, true, 'x', "hey", 'y', "z");
  print!("{} {} {}\n", 18446744073709551615u64, -9223372036854775808i64, 0i64);
  println!("q\"b\\t\tn\nc\u{1}");
  println!("{:?}", "q\"b\\t\tn\nc\u{1}");
  println!("{:?}", '"');
  println!("{} {:?} {:?}", "héllo", "héllo", 'é');
  println!();
  eprintln!("stderr {}", 4u8);"#,
    );
    let (vm_out, _) = run_vm("same_bytes_vm", &src);
    let (native_out, code) = run_native("same_bytes", &src);
    assert_eq!(
        vm_out, native_out,
        "the two executors must write the same bytes"
    );
    assert_eq!(code, 0);
    assert_eq!(vm_out.lines().count(), 8, "{}", vm_out);
}

/// `lat test --backend both` compares what a test *printed*, not only what it
/// returned: the printing half of the expansion is verified differentially by the
/// same command that runs the tests.
#[test]
fn a_test_that_prints_is_cross_checked_by_both_backends() {
    let src = r#"#[test]
fn prints(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 256)
{
  println!("{} {:?}", 5u8, "x");
  println!("{} {:?} {}", 0.1f64, 1e16f64, 0.1f32);
  true
}
"#;
    let p = scratch("both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(0), "{}{}", text, stderr(&o));
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

// --------------------------------------------------------------- the effects

/// Printing is an effect: a public function that prints must say so, and saying
/// so requires a capability someone can hand it.
#[test]
fn printing_requires_the_effect_and_the_capability() {
    // No `eff` at all: the inferred `stdio` must be declared.
    let (code, out) = check(
        "no_eff",
        "pub fn log(x: u64) -> u64 {\n  println!(\"{}\", x);\n  x\n}\npub fn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E3005/CAP_MISSING"), "{out}");
    assert!(out.contains("must declare"), "{out}");

    // Declared, but no `&Cap[stdio]` is reachable.
    let (code, out) = check(
        "no_cap",
        "pub fn log(x: u64) -> u64\n  eff(stdio) cost(time <= 8, work <= 8, mem <= 64)\n{\n  println!(\"{}\", x);\n  x\n}\npub fn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E3005/CAP_MISSING"), "{out}");

    // Declared, but the ceiling excludes it.
    let (code, out) = check(
        "ceiling",
        "pub fn main(cap: &Cap[stdio]) -> i64\n  eff() cost(time <= 8, work <= 8, mem <= 64)\n{\n  println!(\"hi\");\n  0\n}\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E3005/EFFECT_INCLUSION"), "{out}");

    // The justification, and only the printing form needs it: `format!` is pure.
    let (code, out) = check(
        "justified",
        "pub fn main() -> i64\n  eff() cost(time <= 64, work <= 64, mem <= 256)\n{\n  let s: own String = format!(\"{}\", 1u8);\n  s.free();\n  0\n}\n",
    );
    assert_eq!(code, 0, "{out}");
}

// ------------------------------------------------------- holes the type rejects

/// A hole is rendered by its static type, so a type the expansion cannot render
/// is diagnosed where the hole is — never rendered as a pointer, a length or an
/// empty string.
#[test]
fn an_unrenderable_hole_is_diagnosed() {
    // `{}` needs `Display`, which named types do not get.
    let (code, out) = check(
        "display",
        "pub struct P { x: u64 }\npub fn main() -> i64 {\n  let p = P { x: 1 };\n  let s: own String = format!(\"{}\", p);\n  s.free();\n  0\n}\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E2001/FMT_DISPLAY"), "{out}");

    // `{:?}` needs the derive, and says so.
    let (code, out) = check(
        "no_derive",
        "pub struct P { x: u64 }\npub fn main() -> i64 {\n  let p = P { x: 1 };\n  let s: own String = format!(\"{:?}\", p);\n  s.free();\n  0\n}\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E2008/DERIVE_MISSING"), "{out}");
}

/// A hole this pass has no rule for is refused with a diagnostic that says *what*
/// is missing: a float needs §12.2's shortest-round-trip rendering, a tuple needs
/// a rendering at all. Neither is silently printed through the integer path.
#[test]
fn holes_outside_the_rendering_rule_say_so() {
    // §12.2 names `f32`/`f64` as the float types with a `Display`; a narrower
    // width is refused by name rather than rendered by a rule nobody wrote down.
    let narrow = "pub fn main() -> i64 {\n  let s: own String = format!(\"{}\", 1.5f16);\n  s.free();\n  0\n}\n";
    let (code, out) = check("narrow_float", narrow);
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E2001/FMT_FLOAT"), "{out}");
    assert!(out.contains("narrower widths"), "{out}");

    let tuple = "pub fn main() -> i64 {\n  let t = (1u64, 2u64);\n  let s: own String = format!(\"{:?}\", t);\n  s.free();\n  0\n}\n";
    let (code, out) = check("tuple", tuple);
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E2001/FMT_UNSUPPORTED"), "{out}");
}

/// The arguments of a formatting call are token trees until lowering, so the
/// surface analyses see only their identifiers. Two consequences are pinned here
/// because both were real on the way in: a private function called *only* from a
/// hole must not be reported dead, and an effectful call inside a hole must not
/// escape the certificate.
#[test]
fn a_call_inside_a_hole_is_still_seen_by_the_surface_analyses() {
    let alive = "fn helper(x: u64) -> u64 { x + 1 }\npub fn main() -> i64 {\n  let s: own String = format!(\"{}\", helper(1u64));\n  s.free();\n  0\n}\n";
    let (code, out) = check("alive", alive);
    assert_eq!(
        code, 0,
        "a call in a hole must keep its callee alive: {out}"
    );

    let effectful = "pub fn fetch(cap: &Cap[env]) -> u64 eff(env) cost(time <= 8, work <= 8, mem <= 64) { 1 }\npub fn show(cap: &Cap[env]) -> i64 eff() cost(time <= 8, work <= 8, mem <= 64) {\n  let s: own String = format!(\"{}\", fetch(cap));\n  s.free();\n  0\n}\npub fn main() -> i64 { 0 }\n";
    let (code, out) = check("effectful_hole", effectful);
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E3005/EFFECT_INCLUSION"), "{out}");
}

/// With the derive, `{:?}` uses the same traversal `std::fmt::to_string` uses and
/// produces the same text in the VM. Natively that traversal has no runtime
/// (D-65), and the refusal names it instead of emitting a call to a symbol
/// nothing defines.
#[test]
fn a_derived_debug_hole_runs_in_the_vm_and_is_refused_natively() {
    let src = r#"#[derive(Debug)]
pub struct Point { x: u64, y: i64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 1024)
{
  let p = Point { x: 7, y: -3 };
  println!("{:?}", p);
  0
}
"#;
    let (out, _) = run_vm("derived_vm", src);
    assert_eq!(out, "Point { x: 7, y: -3 }\n");

    let p = scratch("derived_native", src);
    let exe = p.with_extension("native");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
    ]);
    assert_ne!(
        o.status.code(),
        Some(0),
        "the native target cannot walk a type"
    );
    let text = stdout(&o);
    // The refusal names the missing runtime, not a mangled symbol: the derived
    // `fmt_debug` of the type is what has no native implementation (D-65).
    assert!(text.contains("E5005/DERIVE_RUNTIME"), "{text}");
    assert!(text.contains("`Debug::fmt_debug`"), "{text}");
}
