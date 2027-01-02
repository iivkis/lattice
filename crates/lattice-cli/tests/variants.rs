//! Enum variants at run time (SPEC §4.1, §3.3, §3.4 `match`).
//!
//! A variant value is `[tag, payload...]`. Construction (`E::B(7)`, `Ok(x)`,
//! `Some(x)`, `None`), `match` on the tag and payload, and `?` on `Result` and
//! `Option` must agree on that one representation (DEVIATIONS D-36).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(name: &str, src: &str) -> (i32, String) {
    let dir = lattice_tool::scratch::base().join(format!("lat-variants-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o: Output = lattice_tool::driver::with_driver(BIN, |d| d.run(&["run", "--entry", "main", p.to_str().unwrap()], &[], None).into_output());
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).trim().to_string(),
    )
}

fn native_run(name: &str, src: &str) -> i32 {
    let dir = lattice_tool::scratch::base().join(format!("lat-variants-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    let out = dir.join(format!("{name}.bin"));
    std::fs::write(&p, src).unwrap();
    let output = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &[
                "build",
                p.to_str().unwrap(),
                "--target",
                "llvm",
                "-o",
                out.to_str().unwrap(),
            ],
            &[],
            None,
        )
        .into_output()
    });
    assert!(
        output.status.success(),
        "native llvm build failed: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    Command::new(out)
        .output()
        .expect("run native llvm")
        .status
        .code()
        .unwrap_or(-1)
}

fn output_text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn build_llvm_ir(name: &str, src: &str) -> (Output, PathBuf) {
    let dir = lattice_tool::scratch::base().join(format!("lat-variants-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    let out = dir.join(format!("{name}.ll"));
    let _ = std::fs::remove_file(&out);
    std::fs::write(&p, src).unwrap();
    let output = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &[
                "build",
                p.to_str().unwrap(),
                "--target",
                "llvm-ir",
                "-o",
                out.to_str().unwrap(),
            ],
            &[],
            None,
        )
        .into_output()
    });
    (output, out)
}

fn llvm_ir(name: &str, src: &str) -> String {
    let (output, out) = build_llvm_ir(name, src);
    assert!(
        output.status.success(),
        "llvm-ir failed: {}",
        output_text(&output)
    );
    std::fs::read_to_string(out).unwrap()
}

/// Check that a field's GEP and its typed store/load are adjacent. SSA names
/// are deliberately not part of the assertion.
fn has_field_access(ir: &str, offset: u32, operation: &str) -> bool {
    let offset = format!("i64 {offset}");
    let lines = ir.lines().collect::<Vec<_>>();
    lines
        .windows(2)
        .any(|pair| pair[0].contains(&offset) && pair[1].contains(operation))
}

#[test]
fn unit_and_payload_variants_match_by_tag() {
    let src = "pub enum E {\n    A,\n    B(i64),\n}\n\n\
pub fn f(e: E) -> i64 {\n    match e {\n        E::A => 0,\n        E::B(x) => x,\n    }\n}\n\n\
pub fn g(n: i64) -> E {\n    if n > 0 { E::B(n) } else { E::A }\n}\n\n\
pub fn main() -> i64 {\n    f(g(5)) + f(g(0))\n}\n";
    assert_eq!(run("tags", src), (0, "5".to_string()));
    // The callee returns an enum aggregate; the native caller must receive a
    // copy in its own storage rather than a dangling callee-local pointer.
    assert_eq!(native_run("tags_native", src), 5);
}

#[test]
fn payload_is_bound_in_every_arm_position() {
    let src = "pub enum E {\n    A,\n    B(i64),\n}\n\n\
pub fn main() -> i64 {\n    let e = E::B(7);\n    match e {\n        E::B(x) => {\n            let y = if x > 3 { x + 1 } else { 2 };\n            y\n        }\n        E::A => 0,\n    }\n}\n";
    assert_eq!(run("arm_if", src), (0, "8".to_string()));
}

#[test]
fn prelude_result_constructs_and_matches() {
    let src = "pub fn main() -> i64 {\n    let r: Result[i64, i64] = Ok(3);\n    match r {\n        Ok(v) => v,\n        Err(e) => e,\n    }\n}\n";
    assert_eq!(run("result", src), (0, "3".to_string()));
}

#[test]
fn question_mark_propagates_result_and_option() {
    let src = "pub enum AppErr {\n    Bad(i64),\n}\n\npub type ResultI64AppErr = Result[i64, AppErr];\n\npub type OptionI64 = Option[i64];\n\n\
pub fn parse(n: i64) -> ResultI64AppErr {\n    if n > 0 { Ok(n * 2) } else { Err(AppErr::Bad(n)) }\n}\n\n\
pub fn twice(n: i64) -> ResultI64AppErr {\n    let v = parse(n)?;\n    Ok(v + 1)\n}\n\n\
pub fn code(r: ResultI64AppErr) -> i64 {\n    match r {\n        Ok(v) => v,\n        Err(AppErr::Bad(k)) => 100 + k,\n    }\n}\n\n\
pub fn opt(n: i64) -> OptionI64 {\n    if n > 5 { Some(n) } else { None }\n}\n\n\
pub fn first(n: i64) -> OptionI64 {\n    let v = opt(n)?;\n    Some(v * 10)\n}\n\n\
pub fn getor(o: OptionI64) -> i64 {\n    match o {\n        Some(v) => v,\n        None => 77,\n    }\n}\n\n\
pub fn main() -> i64 {\n    code(twice(4)) + code(twice(0)) * 1000 + getor(first(9)) + getor(first(2)) * 10000\n}\n";
    // twice(4) = 9; twice(0) = Err(Bad(0)) -> 100; first(9) = 90; first(2) = None -> 77.
    assert_eq!(run("question", src), (0, "870099".to_string()));
}

#[test]
fn try_else_projects_the_error_payload_at_runtime() {
    let src = "pub fn choice(c: bool) -> Result[i64, i64] {\n    if c { Ok(1) } else { Err(2) }\n}\n\n\
pub fn main() -> i64 {\n    let ok = try choice(true) else |e| { e };\n    let err = try choice(false) else |e| { e };\n    ok + err * 10\n}\n";
    assert_eq!(run("try_payload", src), (0, "21".to_string()));
}

#[test]
fn struct_values_cross_region_boundaries() {
    let src = "pub struct P {\n    x: i64,\n    y: i64,\n}\n\n\
pub fn main() -> i64 {\n    let p = P { x: 4, y: 5 };\n    let v = if p.x > 3 { p.x + p.y } else { 0 };\n    v\n}\n";
    assert_eq!(run("struct_region", src), (0, "9".to_string()));
}

#[test]
fn named_payload_projection_uses_declared_widths_and_offsets() {
    let src = r#"pub enum E {
    Empty,
    Pair { a: u8, b: char, c: u16 },
}
pub fn main() -> i64 {
    let e = E::Pair { a: 7, b: 'A', c: 9 };
    (e.a as i64) + (e.b as i64) + (e.c as i64)
}
"#;
    assert_eq!(run("mixed_width", src), (0, "81".to_string()));
    assert_eq!(native_run("mixed_width", src), 81);
    let ir = llvm_ir("mixed_width", src);
    assert!(ir.contains("alloca i8, i64 24"), "{ir}");
    for (offset, ty) in [(8, "i8"), (12, "i32"), (16, "i16")] {
        assert!(
            has_field_access(&ir, offset, &format!("store {ty}")),
            "missing {ty} store at {offset}: {ir}"
        );
        assert!(
            has_field_access(&ir, offset, &format!("load {ty}")),
            "missing {ty} load at {offset}: {ir}"
        );
    }
    assert!(ir.contains("add i32 65, 0"), "char literal: {ir}");
    assert!(ir.contains("c\"Pair\""), "variant tag: {ir}");
}

#[test]
fn erased_enum_payload_is_compacted_for_vm_and_llvm() {
    let src = r#"pub enum E {
    A,
    C(u8, (), u16),
}
pub fn main() -> i64 {
    let e = E::C(11, (), 13);
    match e {
        E::C(x, _, z) => (x as i64) + (z as i64),
        E::A => 0,
    }
}
"#;
    assert_eq!(run("erased_payload", src), (0, "24".to_string()));
    assert_eq!(native_run("erased_payload", src), 24);
    let ir = llvm_ir("erased_payload", src);
    assert!(ir.contains("alloca i8, i64 16"), "{ir}");
    // The unit field has no argument, byte offset, or VM Agg slot. The two
    // retained payloads are at byte offsets 8 and 10.
    assert!(has_field_access(&ir, 8, "store i8"), "{ir}");
    assert!(has_field_access(&ir, 10, "store i16"), "{ir}");
    assert!(has_field_access(&ir, 8, "load i8"), "{ir}");
    assert!(has_field_access(&ir, 10, "load i16"), "{ir}");
    assert_eq!(
        ir.matches("store i8").count(),
        1,
        "erased unit was stored: {ir}"
    );
}

#[test]
fn generic_enum_payloads_substitute_type_and_const_arguments() {
    let src = r#"pub enum E[T, const n: Nat] {
    C((T, Arr[u8, n + 1])),
    Empty,
}
pub fn main() -> i64 {
    let e: E[u16, 2] = E::C((9, Arr::from_static("abc")));
    match e {
        E::C((x, a)) => x as i64 + a.len() as i64,
        E::Empty => 0,
    }
}
"#;
    assert_eq!(run("generic_payload", src), (0, "12".to_string()));
    assert_eq!(native_run("generic_payload", src), 12);
    let ir = llvm_ir("generic_payload", src);
    assert!(ir.contains("call ptr @lat_alloc(i64 3)"), "{ir}");
    assert!(ir.contains("store i16"), "{ir}");
    assert!(ir.contains("load i16"), "{ir}");
    assert!(!ir.contains("lat_E__C"), "{ir}");
}

#[test]
fn generic_enum_payloads_are_independent_per_instantiation() {
    let src = r#"pub fn main() -> i64 {
    let x: Option[u8] = Some(7);
    let y: Option[u16] = Some(9);
    let a = match x { Some(v) => v as i64, None => 0 };
    let b = match y { Some(v) => v as i64, None => 0 };
    a + b
}
"#;
    assert_eq!(run("generic_instantiations", src), (0, "16".to_string()));
    assert_eq!(native_run("generic_instantiations", src), 16);
}

#[test]
fn nested_short_circuit_patterns_have_valid_native_phi_edges() {
    let src = r#"pub enum E {
    Empty,
    Pair { a: u8, b: char, c: u16 },
}
pub fn score(e: E) -> i64 {
    match e {
        E::Pair { a, b, c } => {
            if a == 7 && b == 'A' && c == 9 { 1 } else { 0 }
        }
        E::Empty => 0,
    }
}
pub fn both(a: bool, b: bool) -> bool { a && b }
pub fn either(a: bool, b: bool) -> bool { a || b }
pub fn main() -> i64 {
    score(E::Pair { a: 7, b: 'A', c: 9 })
        + score(E::Pair { a: 7, b: 'B', c: 9 })
        + (if both(true, true) { 1 } else { 0 })
        + (if both(true, false) { 2 } else { 0 })
        + (if either(false, true) { 4 } else { 0 })
        + (if either(false, false) { 8 } else { 0 })
}
"#;
    assert_eq!(run("short_circuit", src), (0, "6".to_string()));
    // Building and running the native artifact checks the phi predecessors
    // and incoming types, not just the VM's interpretation of the Core graph.
    assert_eq!(native_run("short_circuit", src), 6);
}

#[test]
fn unresolved_enum_payload_layout_is_an_erasure_error() {
    let src = r#"pub enum E[T] {
    C(T),
    Empty,
}
pub fn f[T](e: E[T]) -> i64 {
    match e {
        E::C(x) => 1,
        E::Empty => 0,
    }
}
pub fn main() -> i64 { 0 }
"#;
    // `check` stops before LIR erasure; the missing monomorphisation is a
    // backend invariant violation, not a surface type error.
    let dir = lattice_tool::scratch::base().join(format!("lat-variants-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("unresolved_payload_check.lat");
    std::fs::write(&path, src).unwrap();
    let check = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(&["check", path.to_str().unwrap()], &[], None)
            .into_output()
    });
    assert_eq!(check.status.code(), Some(0), "{check:?}");

    let (status, output) = run("unresolved_payload", src);
    assert_eq!(status, 1, "{output}");
    assert!(output.contains("E5006/LIR_INVALID"), "{output}");
    assert!(output.contains("no closed erased layout"), "{output}");

    let (build, ir) = build_llvm_ir("unresolved_payload_build", src);
    assert_eq!(build.status.code(), Some(1), "{}", output_text(&build));
    let build_output = output_text(&build);
    assert!(build_output.contains("E5006/LIR_INVALID"), "{build_output}");
    assert!(
        build_output.contains("no closed erased layout"),
        "{build_output}"
    );
    assert!(!ir.exists(), "invalid LLVM IR must not be emitted");
}

#[test]
fn unresolved_enum_constructor_layout_is_an_erasure_error() {
    let src = r#"pub enum E[T] {
    C(T),
    Empty,
}
pub fn make[T](x: T) -> E[T] {
    E::C(x)
}
pub fn main() -> i64 { 0 }
"#;
    let (status, output) = run("unresolved_constructor", src);
    assert_eq!(status, 1, "{output}");
    assert!(output.contains("E5006/LIR_INVALID"), "{output}");
    assert!(output.contains("enum constructor"), "{output}");
    assert!(output.contains("no closed erased layout"), "{output}");

    let (build, ir) = build_llvm_ir("unresolved_constructor_build", src);
    assert_eq!(build.status.code(), Some(1), "{}", output_text(&build));
    let build_output = output_text(&build);
    assert!(build_output.contains("E5006/LIR_INVALID"), "{build_output}");
    assert!(
        build_output.contains("no closed erased layout"),
        "{build_output}"
    );
    assert!(!ir.exists(), "invalid LLVM IR must not be emitted");
}

#[test]
fn closed_generic_enum_function_remains_executable() {
    let src = r#"pub enum E[T] {
    C(T),
    Empty,
}
pub fn score[T](e: E[T]) -> i64 {
    match e {
        E::C(x) => 1,
        E::Empty => 0,
    }
}
pub fn main() -> i64 {
    let a: E[u64] = E::C(7);
    let b: E[u64] = E::Empty;
    score(a) + score(b)
}
"#;
    assert_eq!(run("closed_generic_enum", src), (0, "1".to_string()));
    assert_eq!(native_run("closed_generic_enum_native", src), 1);
    let ir = llvm_ir("closed_generic_enum_ir", src);
    assert!(ir.contains("define i64 @lat_score_"), "{ir}");
    assert!(!ir.contains("define i64 @lat_score("), "{ir}");
}

#[test]
fn native_result_main_uses_caller_owned_status() {
    let cases = [
        (
            "result_ok",
            "pub fn main() -> Result[f64, u32] { Ok(1.5) }",
            0,
        ),
        (
            "result_err",
            "pub fn main() -> Result[f64, u32] { Err(7) }",
            7,
        ),
        (
            "result_bool_err",
            "pub fn main() -> Result[f64, bool] { Err(true) }",
            1,
        ),
        (
            "result_float_err",
            "pub fn main() -> Result[f64, f64] { Err(2.5) }",
            1,
        ),
    ];
    for (name, src, expected) in cases {
        assert_eq!(native_run(name, src), expected, "{name}");
    }

    // This also exercises an internal function returning a Result aggregate,
    // not just the literal construction in `main`.
    let helper = r#"
pub type ResultU64U32 = Result[u64, u32];

fn choose(flag: bool) -> ResultU64U32 {
  if flag { Ok(9) } else { Err(7) }
}
pub fn main() -> ResultU64U32 {
  let r = choose(true);
  match r { Ok(v) => Ok(v + 1), Err(e) => Err(e) }
}
"#;
    assert_eq!(native_run("result_helper", helper), 0);
    assert_eq!(
        native_run(
            "result_helper_err",
            &helper.replace("choose(true)", "choose(false)")
        ),
        7
    );
}
