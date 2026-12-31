//! Source-level `par` semantics (§4.6.5): valued joins, erased lane fields,
//! diagnostics, and deterministic replay. These tests assert values and
//! diagnostics, not merely that a command exited successfully.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn both(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn scratch(test: &str, source: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-par-{}-{test}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("program.lat");
    std::fs::write(&path, source).unwrap();
    path
}

fn check(path: &Path) -> Output {
    lat(&["check", path.to_str().unwrap()])
}

fn run(path: &Path) -> Output {
    lat(&["run", path.to_str().unwrap()])
}

fn native(path: &Path) -> Output {
    let executable = path.with_extension("native");
    let build = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        executable.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{}", both(&build));
    Command::new(executable)
        .output()
        .expect("run native program")
}

fn llvm_ir(path: &Path) -> String {
    let output = path.with_extension("ll");
    let build = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        output.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{}", both(&build));
    std::fs::read_to_string(output).expect("read emitted LLVM IR")
}

const VALUED: &str = r#"
pub fn main() -> u64 {
  let (a, b) = par {
    let a = 20;
    || let b = 22;
  };
  a + b
}
"#;

const SINGLE: &str = r#"
pub fn main() -> u64 {
  let a = par { let a = 42; };
  a
}
"#;

#[test]
fn valued_par_has_the_same_result_in_vm_and_native_code() {
    for (test, source, expected) in [
        ("valued", VALUED, 42),
        (
            "valued-lane-order",
            r#"
pub fn main() -> u64 {
  let (a, b) = par { let a = 20; || let b = 22; };
  a * 10 + b
}
"#,
            222,
        ),
    ] {
        let path = scratch(test, source);
        let vm = run(&path);
        assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
        assert_eq!(
            String::from_utf8_lossy(&vm.stdout).trim(),
            expected.to_string()
        );

        let native = native(&path);
        // A native `main() -> u64` returns its value as the process status.
        assert_eq!(native.status.code(), Some(expected), "{}", both(&native));
    }
}

#[test]
fn par_lane_facts_survive_renamed_destination_pattern() {
    let path = scratch(
        "valued-renamed",
        r#"
pub fn main() -> u64 {
  let (left, right) = par {
    let a = 20;
    || let b = 22;
  };
  left + right
}
"#,
    );
    let checked = check(&path);
    assert_eq!(checked.status.code(), Some(0), "{}", both(&checked));
    let vm = run(&path);
    assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
    assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");
}

#[test]
fn par_explicit_contract_facts_survive_destination_patterns() {
    let source = r#"
pub fn triple() -> (u64, u64, u64)
  ensures ret.0 == 20 && ret.1 == 22 && ret.2 == 0
  eff() cost(time <= 4, work <= 4, mem = 0)
{ (20, 22, 0) }
pub fn main() -> u64
  eff() cost(time <= 2Ki, work <= 2Ki, mem = 0)
{
  let (x, y, z) = triple();
  let (a, b) = par { let a = x + y; || let b = z; };
  a + b
}
"#;
    let path = scratch("explicit-contract-par", source);
    let checked = check(&path);
    assert_eq!(checked.status.code(), Some(0), "{}", both(&checked));
    let vm = run(&path);
    assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
    assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");
    let native = native(&path);
    assert_eq!(native.status.code(), Some(42), "{}", both(&native));

    // The same facts must not hide a real overflow in the parent expression.
    let overflow = scratch(
        "explicit-contract-par-overflow",
        &source.replace("  a + b\n}", "  a + b + 18446744073709551615\n}"),
    );
    // Operational overflow is a checked trap, not a contractual rejection
    // (§3.3/H-1). The facts must not turn it into a wrapped result.
    let accepted = check(&overflow);
    assert_eq!(accepted.status.code(), Some(0), "{}", both(&accepted));
    let trapped = run(&overflow);
    assert_ne!(trapped.status.code(), Some(0), "{}", both(&trapped));
    assert!(
        both(&trapped).contains("checked arithmetic"),
        "{}",
        both(&trapped)
    );
}

#[test]
fn unit_lanes_do_not_shift_runtime_tuple_fields() {
    for (test, source) in [
        (
            "unit-first",
            r#"
pub fn main() -> u64 {
  let (a, b) = par { let a = (); || let b = 42; };
  b
}
"#,
        ),
        (
            "unit-last",
            r#"
pub fn main() -> u64 {
  let (a, b) = par { let a = 20; || let b = (); };
  a + 22
}
"#,
        ),
    ] {
        let path = scratch(test, source);
        let vm = run(&path);
        assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
        assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");
        let native = native(&path);
        assert_eq!(native.status.code(), Some(42), "{}", both(&native));
    }
}

#[test]
fn statement_par_discards_only_unit_results() {
    let valued = scratch(
        "discard-valued",
        r#"
pub fn main() -> u64 {
  par { let a = 20; || let b = 22; };
  42
}
"#,
    );
    let rejected = check(&valued);
    assert_eq!(rejected.status.code(), Some(1), "{}", both(&rejected));
    assert!(
        both(&rejected).contains("E7002/USELESS_VALUE"),
        "{}",
        both(&rejected)
    );

    let unit = scratch(
        "discard-unit",
        r#"
pub fn main() -> u64 {
  par { let a = (); || let b = (); };
  42
}
"#,
    );
    let accepted = run(&unit);
    assert_eq!(accepted.status.code(), Some(0), "{}", both(&accepted));
    assert_eq!(String::from_utf8_lossy(&accepted.stdout).trim(), "42");
}

#[test]
fn duplicate_names_and_overlapping_linear_footprints_are_rejected() {
    let duplicate = scratch(
        "duplicate",
        r#"
pub fn main() -> u64 {
  let (a, b) = par { let a = 20; || let a = 22; };
  42
}
"#,
    );
    let rejected = check(&duplicate);
    assert_eq!(rejected.status.code(), Some(1), "{}", both(&rejected));
    assert!(
        both(&rejected).contains("E1004/PAR_DUPLICATE"),
        "{}",
        both(&rejected)
    );

    let alias = scratch(
        "alias",
        r#"
fn f(x: own u64) -> u64 {
  let (a, b) = par { let a = x; || let b = x; };
  a + b
}
pub fn main() -> u64 { 42 }
"#,
    );
    let rejected = check(&alias);
    assert_eq!(rejected.status.code(), Some(1), "{}", both(&rejected));
    assert!(
        both(&rejected).contains("E3003/PAR_ALIAS"),
        "{}",
        both(&rejected)
    );
}

#[test]
fn single_lane_unwraps_and_unit_join_has_no_runtime_result() {
    for (test, source) in [
        ("single-value", SINGLE),
        (
            "single-unit-statement",
            r#"
pub fn main() -> u64 {
  par { let a = (); };
  42
}
"#,
        ),
        (
            "single-unit-value",
            r#"
pub fn main() -> u64 {
  let a = par { let a = (); };
  42
}
"#,
        ),
    ] {
        let path = scratch(test, source);
        let vm = run(&path);
        assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
        assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");
        let native = native(&path);
        assert_eq!(native.status.code(), Some(42), "{}", both(&native));
    }
}

#[test]
fn copy_arguments_and_disjoint_linear_footprints_are_not_aliases() {
    let copy_calls = scratch(
        "copy-calls",
        r#"
fn add(x: u64, y: u64) -> u64 { x + y }
pub fn main() -> u64 {
  let x = 20;
  let (a, b) = par { let a = add(x, 1); || let b = add(x, 2); };
  a + b
}
"#,
    );
    let vm = run(&copy_calls);
    assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
    assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "43");
    let native_copy_calls = native(&copy_calls);
    assert_eq!(
        native_copy_calls.status.code(),
        Some(43),
        "{}",
        both(&native_copy_calls)
    );

    let disjoint = scratch(
        "disjoint-linear",
        r#"
pub fn f(x: own u64, y: own u64) -> (own u64, own u64) {
  let (a, b) = par { let a = x; || let b = y; };
  (a, b)
}
pub fn main() -> u64 { 42 }
"#,
    );
    let accepted = check(&disjoint);
    assert_eq!(accepted.status.code(), Some(0), "{}", both(&accepted));

    // Owned scalar occurrences do not make u64 linear, but their tuple return
    // still has a multi-value ABI. Exercise every return and require valid IR.
    let tuple = lat(&[
        "run",
        disjoint.to_str().unwrap(),
        "--entry",
        "f",
        "--arg",
        "20",
        "--arg",
        "22",
    ]);
    assert_eq!(tuple.status.code(), Some(0), "{}", both(&tuple));
    assert_eq!(String::from_utf8_lossy(&tuple.stdout).trim(), "20, 22");
    let native = native(&disjoint);
    assert_eq!(native.status.code(), Some(42), "{}", both(&native));
}

#[test]
fn multi_value_calls_preserve_all_returns_in_vm_and_native_code() {
    for (test, source) in [
        (
            "multi-return-call",
            r#"
fn pair(x: u64, y: u64) -> (u64, u64) {
  let (a, b) = par { let a = x; || let b = y; };
  (a, b)
}
pub fn main() -> u64 {
  let x = 20;
  let y = 22;
  let (a, b) = pair(x, y);
  a + b
}
"#,
        ),
        (
            "multi-return-multiple-regions",
            r#"
fn pair(x: u64, y: u64, flag: bool) -> (u64, u64) {
  if flag {
    let (a, b) = par { let a = x; || let b = y; };
    return (a, b);
  }
  let (a, b) = par { let a = y; || let b = x; };
  (a, b)
}
pub fn main() -> u64 {
  let (a, b) = pair(20, 22, true);
  a + b
}
"#,
        ),
    ] {
        let path = scratch(test, source);
        let vm = run(&path);
        assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
        assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");
        let native = native(&path);
        assert_eq!(native.status.code(), Some(42), "{}", both(&native));
    }
}

#[test]
fn exported_multi_value_returns_use_caller_owned_c_storage() {
    let path = scratch(
        "export-multi-return",
        r#"
#[export("pair")]
fn pair(x: u64, y: u64) -> (u64, u64) {
  (x, y)
}
pub fn main() -> u64 { 42 }
"#,
    );
    let checked = check(&path);
    assert_eq!(checked.status.code(), Some(0), "{}", both(&checked));

    let header = path.with_extension("h");
    let output = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "--emit-header",
        header.to_str().unwrap(),
        "-o",
        path.with_extension("ll").to_str().unwrap(),
    ]);
    assert_eq!(output.status.code(), Some(0), "{}", both(&output));
    let ir = std::fs::read_to_string(path.with_extension("ll")).unwrap();
    assert!(
        ir.contains("define void @pair(i64 %v0, i64 %v1, ptr %lat.ret)"),
        "{ir}"
    );
    assert!(ir.contains("store i64 %v3, ptr %lat.ret.slot1_0"), "{ir}");
    assert!(ir.contains("store i64 %v4, ptr %lat.ret.slot1_1"), "{ir}");
    let header = std::fs::read_to_string(header).unwrap();
    assert!(header.contains("typedef struct pair_result"), "{header}");
    assert!(
        header.contains("void pair(uint64_t a0, uint64_t a1, pair_result *out);"),
        "{header}"
    );
    assert!(!header.contains("rejected export"), "{header}");
}

#[test]
fn shared_and_mutable_borrows_have_distinct_footprint_modes() {
    for (test, source) in [
        (
            "shared-twice",
            r#"
pub fn main() -> u64 {
  let x = 1;
  let (a, b) = par { let a = &x; || let b = &x; };
  42
}
"#,
        ),
        (
            "disjoint-mut",
            r#"
pub fn main() -> u64 {
  let x = 1;
  let y = 2;
  let (a, b) = par { let a = &mut x; || let b = &mut y; };
  42
}
"#,
        ),
    ] {
        let path = scratch(test, source);
        let vm = run(&path);
        assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
        assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");
        let native = native(&path);
        assert_eq!(native.status.code(), Some(42), "{}", both(&native));
    }

    for (test, source) in [
        (
            "shared-mut-alias",
            r#"
pub fn main() -> u64 {
  let x = 1;
  let (a, b) = par { let a = &x; || let b = &mut x; };
  42
}
"#,
        ),
        (
            "mut-alias",
            r#"
pub fn main() -> u64 {
  let x = 1;
  let (a, b) = par { let a = &mut x; || let b = &mut x; };
  42
}
"#,
        ),
    ] {
        let path = scratch(test, source);
        let rejected = check(&path);
        assert_eq!(rejected.status.code(), Some(1), "{}", both(&rejected));
        assert!(
            both(&rejected).contains("E3003/PAR_ALIAS"),
            "{}",
            both(&rejected)
        );
    }

    let shared_owner = scratch(
        "shared-owner",
        r#"
pub fn f(x: own u64) -> own u64 {
  let (a, b) = par { let a = &x; || let b = &x; };
  x
}
pub fn main() -> u64 { 42 }
"#,
    );
    let accepted = check(&shared_owner);
    assert_eq!(accepted.status.code(), Some(0), "{}", both(&accepted));
}

#[test]
fn scalar_borrow_calls_keep_the_same_vm_and_native_abi() {
    for (test, source) in [
        (
            "borrow-call",
            r#"
fn take(x: &u64) -> u64 { 1 }
pub fn main() -> u64 {
  let a = 7;
  take(&a) + 41
}
"#,
        ),
        (
            "unit-borrow-component",
            r#"
fn take(x: &u64) -> u64 { 1 }
pub fn main() -> u64 {
  let x = 7;
  let (a, b) = par { let a = (); || let b = &x; };
  take(b) + 41
}
"#,
        ),
        (
            "mutable-reborrow-call",
            r#"
fn take(x: &mut u64) -> u64 { 1 }
pub fn main() -> u64 {
  let x = 7;
  let r = &mut x;
  take(r) + take(r) + 40
}
"#,
        ),
    ] {
        let path = scratch(test, source);
        let vm = run(&path);
        assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
        assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");
        let native = native(&path);
        assert_eq!(native.status.code(), Some(42), "{}", both(&native));
    }

    let moved = scratch(
        "mutable-borrow-move",
        r#"
fn take(x: &mut u64) -> u64 { 1 }
pub fn main() -> u64 {
  let x = 7;
  let r = &mut x;
  let s = r;
  take(s) + take(r)
}
"#,
    );
    let rejected = check(&moved);
    assert_eq!(rejected.status.code(), Some(1), "{}", both(&rejected));
    assert!(
        both(&rejected).contains("E3001/DOUBLE_CONSUME"),
        "{}",
        both(&rejected)
    );
}

#[test]
fn erased_return_components_preserve_export_and_call_shape() {
    // One non-erased result is the §7.1 boundary, even when the source tuple
    // also contains a zero-sized token. Both the callee and its caller must
    // retain the surviving field's aggregate shape in VM and LLVM.
    let path = scratch(
        "erased-return-call",
        r#"
#[export("erased_pair")]
fn erased_pair() -> ((), u64) { ((), 42) }
pub fn main() -> u64 {
  let (unit, value) = erased_pair();
  value
}
"#,
    );
    let checked = check(&path);
    assert_eq!(checked.status.code(), Some(0), "{}", both(&checked));
    let vm = run(&path);
    assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
    assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");
    let native = native(&path);
    assert_eq!(native.status.code(), Some(42), "{}", both(&native));

    let capability = scratch(
        "erased-return-export",
        r#"
#[export("cap_pair")]
fn cap_pair(cap: Cap) -> (Cap, u64) { (cap, 42) }
pub fn main() -> u64 { 42 }
"#,
    );
    let checked = check(&capability);
    assert_eq!(checked.status.code(), Some(0), "{}", both(&checked));
    let built = lat(&[
        "build",
        capability.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        capability.with_extension("ll").to_str().unwrap(),
    ]);
    assert_eq!(built.status.code(), Some(0), "{}", both(&built));
}

#[test]
fn erased_call_components_keep_aggregate_shape_in_vm_and_native_code() {
    for (test, source, signature) in [
        (
            "cap-first-call",
            r#"
fn f(cap: Cap) -> (Cap, u64) { (cap, 42) }
pub fn main(cap: Cap) -> (Cap, u64) {
  let (c, x) = f(cap);
  (c, x)
}
"#,
            "fn f() -> u64",
        ),
        (
            "cap-middle-call",
            r#"
fn f(cap: Cap) -> (u64, Cap, u64) { (20, cap, 22) }
pub fn main(cap: Cap) -> (Cap, u64) {
  let (x, c, y) = f(cap);
  (c, x + y)
}
"#,
            "fn f() -> u64, u64",
        ),
        (
            "unit-positions-call",
            r#"
fn f() -> (u64, (), u64, (), u64) { (20, (), 22, (), 0) }
pub fn main() -> u64 {
  let (x, a, y, b, z) = f();
  x + y + z
}
"#,
            "fn f() -> u64, u64, u64",
        ),
    ] {
        let path = scratch(test, source);
        let core = lat(&["view", path.to_str().unwrap(), "--core"]);
        assert_eq!(core.status.code(), Some(0), "{}", both(&core));
        let core_text = String::from_utf8_lossy(&core.stdout);
        assert!(core_text.contains("call (Call)"), "{core_text}");
        assert!(core_text.contains("field (Field)"), "{core_text}");

        let lir = lat(&["view", path.to_str().unwrap(), "--lir"]);
        assert_eq!(lir.status.code(), Some(0), "{}", both(&lir));
        let lir_text = String::from_utf8_lossy(&lir.stdout);
        assert!(lir_text.contains(signature), "{lir_text}");

        let vm = run(&path);
        assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
        assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "42");

        let ir = llvm_ir(&path);
        assert!(ir.contains("multi-return"), "{ir}");
        assert!(!ir.contains("ret ptr %v"), "{ir}");
        let native = native(&path);
        assert_eq!(native.status.code(), Some(42), "{}", both(&native));
    }
}

#[test]
fn valued_par_replays_a_deterministic_schedule_trace() {
    for (test, source, payload) in [
        ("replay-multi", VALUED, "par:2"),
        ("replay-single", SINGLE, "par:1"),
    ] {
        let path = scratch(test, source);
        let trace = path.with_extension("latr");
        // Produce the trace through the actual VM, not by manufacturing the
        // expected Schedule record in the test. This is the end-to-end replay
        // evidence needed by §16 suites 23–24.
        let file = lattice_expand::parse_file(source);
        assert!(file.diagnostics.is_empty(), "{:?}", file.diagnostics);
        let expansion =
            lattice_expand::expand_module(&file.items, &lattice_expand::ExpandConfig::default());
        assert!(
            expansion.diagnostics.is_empty(),
            "{:?}",
            expansion.diagnostics
        );
        let core = lattice_ast::core::CoreProgram {
            functions: expansion.lowered.funcs.clone(),
        };
        let (lir, _) =
            lattice_lir::erase::erase_program(&core, &lattice_lir::erase::EraseOptions::default());
        let recorder = std::sync::Arc::new(lattice_runtime::recorder::Recorder::new(7));
        let mut machine = lattice_vm::machine::Machine::new(&lir).with_trace(recorder.clone());
        let outcome = machine.run("main", Vec::new()).expect("VM run");
        assert_eq!(outcome.rets.len(), 1);
        assert_eq!(recorder.len(), 1);
        let payload_hash = lattice_ast::hash::hash_str(payload).to_string();
        assert_eq!(recorder.records()[0].payload_hash, payload_hash);
        recorder.close();
        let encoded = String::from_utf8(recorder.encode()).unwrap();
        std::fs::write(&trace, &encoded).unwrap();
        let output = lat(&["replay", path.to_str().unwrap(), trace.to_str().unwrap()]);
        assert_eq!(output.status.code(), Some(0), "{}", both(&output));
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("replay identical over 1 records"),
            "{}",
            both(&output)
        );

        let bad_trace = path.with_extension("bad.latr");
        std::fs::write(&bad_trace, encoded.replacen(&payload_hash, "00", 1)).unwrap();
        let rejected = lat(&[
            "replay",
            path.to_str().unwrap(),
            bad_trace.to_str().unwrap(),
        ]);
        assert_eq!(rejected.status.code(), Some(1), "{}", both(&rejected));
        assert!(
            both(&rejected).contains("replay diverges"),
            "{}",
            both(&rejected)
        );
    }
}

#[test]
fn fixed_array_par_map_and_reduce_match_vm_and_native_code() {
    for (test, source, expected) in [
        (
            "fixed-par-map",
            r#"
fn twice(x: u8) -> u8 { x * 2 }
fn main() -> u8 {
  let xs: Arr[u8, 4] = Arr::from_static("abcd");
  let ys = par_map(xs, twice);
  ys[1]
}
"#,
            196,
        ),
        (
            "fixed-par-reduce",
            r#"
#[diff(associative = "add")]
fn add(a: u8, b: u8) -> u8 { a + b }
fn main() -> u8 {
  let xs: Arr[u8, 4] = Arr::from_static("0123");
  par_reduce(xs, 0, add)
}
"#,
            198,
        ),
    ] {
        let path = scratch(test, source);
        let vm = run(&path);
        assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
        assert_eq!(
            String::from_utf8_lossy(&vm.stdout).trim(),
            expected.to_string()
        );
        let native = native(&path);
        assert_eq!(native.status.code(), Some(expected), "{}", both(&native));
    }
}

#[test]
fn exported_par_map_does_not_return_a_callee_local_array() {
    let path = scratch(
        "exported-par-map-storage",
        r#"
fn twice(x: u8) -> u8 { x * 2 }
#[export("mapped")]
fn mapped(xs: Arr[u8, 4]) -> Arr[u8, 4] { par_map(xs, twice) }
fn main() -> u8 { 0 }
"#,
    );
    let ir = llvm_ir(&path);
    assert!(ir.contains("call ptr @lat_alloc(i64 4)"), "{ir}");
    let mapped = ir.split("; mapped").nth(1).unwrap_or(&ir);
    assert!(!mapped.contains("alloca i8, i64 4"), "{mapped}");
}

#[test]
fn exported_par_map_preserves_wide_element_type_and_allocation_length() {
    let path = scratch(
        "exported-par-map-u64",
        r#"
fn twice64(x: u64) -> u64 { x * 2 }
#[export("mapped64")]
fn mapped64(xs: Arr[u64, 4]) -> Arr[u64, 4] { par_map(xs, twice64) }
fn main() -> u8 { 0 }
"#,
    );
    let ir = llvm_ir(&path);
    assert!(ir.contains("call ptr @lat_alloc(i64 32)"), "{ir}");
    assert!(ir.contains("load i64"), "{ir}");
    assert!(ir.contains("store i64"), "{ir}");
    assert!(ir.contains("align 8"), "{ir}");
    assert!(!ir.contains("load i8"), "{ir}");
    let mapped = ir.split("; mapped64").nth(1).unwrap_or(&ir);
    assert!(!mapped.contains("alloca i8, i64 32"), "{mapped}");
}

#[test]
fn strict_fixed_array_par_probe_is_reachable_in_vm_and_native_code() {
    let path = scratch(
        "strict-fixed-par-probe",
        r#"
#[diff(associative = "add")]
fn add(a: u8, b: u8) -> u8 { a + b }
fn bump(x: u8) -> u8 { x + 1 }
fn main() -> u8 {
  let xs: Arr[u8, 4] = Arr::from_static("0123");
  let ys = par_map(xs, bump);
  par_reduce(ys, 0, add)
}
"#,
    );
    let checked = lat(&["check", path.to_str().unwrap(), "--json"]);
    assert_eq!(checked.status.code(), Some(0), "{}", both(&checked));
    assert_eq!(String::from_utf8_lossy(&checked.stdout).trim(), "[]");
    let vm = run(&path);
    assert_eq!(vm.status.code(), Some(0), "{}", both(&vm));
    assert_eq!(String::from_utf8_lossy(&vm.stdout).trim(), "202");
    let native = native(&path);
    assert_eq!(native.status.code(), Some(202), "{}", both(&native));
}

#[test]
fn exported_c_struct_result_is_copied_by_value() {
    let path = scratch(
        "export-mixed-result",
        r#"
#[repr("C")]
pub struct P { x: u64, y: u64 }
#[export("mixed")]
fn mixed(x: u64) -> (P, u64) {
  (P { x: x, y: x + 1 }, x + 2)
}
pub fn main() -> u64 { 42 }
"#,
    );
    let header = path.with_extension("h");
    let archive = path.with_extension("a");
    let built = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "c-lib",
        "--emit-header",
        header.to_str().unwrap(),
        "-o",
        archive.to_str().unwrap(),
    ]);
    assert_eq!(built.status.code(), Some(0), "{}", both(&built));
    let header_text = std::fs::read_to_string(&header).unwrap();
    assert!(header_text.contains("P ret0;"), "{header_text}");
    assert!(
        header_text.contains("void mixed(uint64_t a0, mixed_result *out);"),
        "{header_text}"
    );

    let caller = path.with_extension("c");
    let binary = path.with_extension("caller");
    std::fs::write(
        &caller,
        format!(
            "#include \"{}\"\n#include <stdio.h>\nint main(void) {{ mixed_result r = {{0}}; mixed(20, &r); printf(\"%llu %llu %llu\\n\", (unsigned long long)r.ret0.x, (unsigned long long)r.ret0.y, (unsigned long long)r.ret1); return r.ret0.x == 20 && r.ret0.y == 21 && r.ret1 == 22 ? 0 : 1; }}\n",
            header.display()
        ),
    )
    .unwrap();
    let compiled = Command::new("clang")
        .arg(&caller)
        .arg(&archive)
        .arg("-o")
        .arg(&binary)
        .output()
        .expect("compile C export caller");
    assert_eq!(compiled.status.code(), Some(0), "{compiled:?}");
    let executed = Command::new(&binary).output().expect("run C export caller");
    assert_eq!(executed.status.code(), Some(0), "{executed:?}");
    assert_eq!(String::from_utf8_lossy(&executed.stdout).trim(), "20 21 22");
}

const MULTI_PAR: &str = "pub fn main() -> u64\n  eff() cost(time <= 100, work <= 100, mem = 0) {\n    let (a, b) = par { let a = 20; || let b = 22; };\n    let (c, d, e) = par { let c = 1; || let d = 2; || let e = 3; };\n    let (f, g) = par { let f = 10; || let g = 32; };\n    a + b + c + d + e + f + g\n  }\n";

/// A `clang` wrapper adding one sanitizer flag to every invocation, the way
/// `LAT_CLANG` lets a caller choose the C driver (§11.2).
fn sanitizer_clang(dir: &Path, flag: &str) -> PathBuf {
    let wrapper = dir.join(format!("clang-{}", flag.trim_start_matches('-')));
    std::fs::write(&wrapper, format!("#!/bin/sh\nexec clang {flag} \"$@\"\n")).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    wrapper
}

/// Is `flag` a working sanitizer on this host? The probe is a deliberately
/// racy (TSan) or leaky (ASan) C program: a flag that links but does not
/// instrument — or cannot link its runtime at all (zig cc cannot link ASan:
/// `__asan_init` stays undefined) — must not be mistaken for a clean run.
/// Returns the wrapper when the probe actually fires.
fn active_sanitizer(dir: &Path, flag: &str, needle: &str, source: &str) -> Option<PathBuf> {
    let wrapper = sanitizer_clang(dir, flag);
    let src = dir.join("probe.c");
    std::fs::write(&src, source).unwrap();
    let bin = dir.join("probe-bin");
    let built = Command::new(&wrapper)
        .args([
            "-pthread",
            src.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .ok()?;
    if !built.status.success() {
        return None;
    }
    let ran = Command::new(bin).output().ok()?;
    both(&ran).contains(needle).then_some(wrapper)
}

const RACY_C: &str = r#"
#include <pthread.h>
static int x;
static void* f(void* p) { for (int i = 0; i < 100000; i++) x++; return 0; }
int main() { pthread_t a, b; pthread_create(&a, 0, f, 0); pthread_create(&b, 0, f, 0);
  pthread_join(a, 0); pthread_join(b, 0); return x > 0 ? 0 : 1; }
"#;

const LEAKY_C: &str = r#"
#include <stdlib.h>
int main() { void* p = malloc(64); (void)p; return 0; }
"#;

#[test]
fn native_par_runs_clean_under_the_sanitizers() {
    // Suites 23–24 evidence, measured part (D-02): the native leg of a
    // multi-lane valued `par` program, built with each sanitizer this host's
    // clang can really link and run, keeps its result and reports nothing.
    // Honest boundary: lanes are sequential in emitted code today (no
    // threads are spawned), so this proves the emitted code and harness
    // clean, not an 8-thread stress — that claim stays open in D-02/D-54.
    let path = scratch("sanitized-par", MULTI_PAR);
    let dir = path.parent().unwrap().to_path_buf();
    for (flag, needle, source) in [
        ("-fsanitize=thread", "ThreadSanitizer", RACY_C),
        ("-fsanitize=address", "AddressSanitizer", LEAKY_C),
    ] {
        let Some(clang) = active_sanitizer(&dir, flag, needle, source) else {
            eprintln!("{flag}: sanitizer not active on this host; skipping its run");
            continue;
        };
        let exe = dir.join(format!("prog-{}", flag.trim_start_matches("-fsanitize=")));
        let build = Command::new(BIN)
            .env("LAT_CLANG", &clang)
            .args([
                "build",
                path.to_str().unwrap(),
                "--target",
                "llvm",
                "-o",
                exe.to_str().unwrap(),
            ])
            .output()
            .expect("run lat");
        assert_eq!(build.status.code(), Some(0), "{flag}: {}", both(&build));
        let ran = Command::new(&exe)
            .output()
            .expect("run sanitized native program");
        assert_eq!(ran.status.code(), Some(90), "{flag}: {}", both(&ran));
        assert!(
            !both(&ran).contains(needle),
            "{flag} reported on clean code: {}",
            both(&ran)
        );
    }
}
