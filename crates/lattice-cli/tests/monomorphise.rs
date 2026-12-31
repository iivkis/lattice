//! Generic functions and const-generic types are instantiated before LIR.

use std::path::PathBuf;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-monomorphise-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    path
}

fn lat(args: &[&str]) -> std::process::Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn both(output: &std::process::Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn one_const_generic_function_has_two_closed_instances() {
    let path = scratch(
        "two_instances",
        r#"pub fn first[const n: u64](a: &Arr[u8, n]) -> u8
  requires n > 0
  eff() cost(work <= 4)
{ a[0] }
pub fn main() -> u16 {
  let a = Arr::from_static("abcd");
  let b = Arr::from_static("xyz");
  let x = first(&a);
  let y = first(&b);
  (x as u16) + (y as u16)
}
"#,
    );
    let check = lat(&["check", path.to_str().unwrap(), "--json"]);
    assert_eq!(check.status.code(), Some(0), "{}", both(&check));
    let ir = path.with_extension("ll");
    let build = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{}", both(&build));
    let ir = std::fs::read_to_string(ir).unwrap();
    assert_eq!(ir.matches("define i8 @lat_first_").count(), 2, "{ir}");
    let run = lat(&["run", path.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", both(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "217");
}

#[test]
fn a_type_parameter_is_substituted_in_the_instance_signature() {
    let path = scratch(
        "type_parameter",
        r#"pub fn id[T](x: T) -> T
  eff() cost(work <= 1)
{ x }
pub fn main() -> u64 {
  let x = id(7);
  x + 1
}
"#,
    );
    let run = lat(&["run", path.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", both(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "8");
}

/// D-30: the standard library spells the const generic implicitly —
/// `Arr[u32, n]` with `n` never declared in `[...]` (and a like-named
/// `usize` value parameter beside it). The call site must substitute it
/// from the actual argument (`Arr[u32, 4]` there, `Arr[u32, 3]` here)
/// instead of refusing `Arr[u32, 4]` against the raw `Arr[u32, n]`.
#[test]
fn an_implicit_const_generic_is_substituted_at_the_call_site() {
    let path = scratch(
        "implicit_const_generic",
        r#"pub fn linear_search(a: Arr[u32, n], key: u32, n: usize) -> usize eff() cost(time <= 6 * (n + 1), work <= 6 * (n + 1), mem = 0) {
    fold(i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
        if i < n {
            if a[i] == key {
                done i;
            } else {
                next i = i + 1;
            }
        } else {
            done n;
        }
    }
}
pub fn main() -> u64 {
  let a: Arr[u32, 4] = [30, 10, 40, 20];
  let b: Arr[u32, 3] = [7, 8, 9];
  let p = linear_search(a, 40, 4);
  let q = linear_search(b, 9, 3);
  (p as u64) * 10 + (q as u64)
}
"#,
    );
    let check = lat(&["check", path.to_str().unwrap(), "--json"]);
    assert_eq!(check.status.code(), Some(0), "{}", both(&check));
    let ir = path.with_extension("ll");
    let build = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{}", both(&build));
    let ir = std::fs::read_to_string(ir).unwrap();
    assert_eq!(
        ir.matches("define i64 @lat_linear_search_").count(),
        2,
        "{ir}"
    );
    let run = lat(&["run", path.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", both(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "22");
}

/// D-30 nested form: a generic caller (`selection_sort`) calls another
/// generic callee (`swap_at`) with its own still-open `n`. Instantiating
/// the caller must rewrite the inner call to the callee's closed instance
/// — leaving the bare `swap_at` target made the VM trap
/// `no such function` and the LLVM link dangling.
#[test]
fn a_generic_caller_instantiates_its_generic_callee() {
    let path = scratch(
        "generic_calls_generic",
        r#"pub fn swap_at(a: own Arr[u32, n], i: usize, j: usize, n: usize) -> Arr[u32, n] requires i < n requires j < n eff() cost(time <= 4, work <= 4, mem = 0) {
    let vi = a[i];
    let vj = a[j];
    a.with(i, vj).with(j, vi)
}
pub fn selection_sort(a: Arr[u32, n], n: usize) -> Arr[u32, n] eff() cost(time <= 16 * (n + 1) * (n + 1), work <= 16 * (n + 1) * (n + 1), mem = 0) {
    fold(i = 0, arr = a) meas(n - i, LINEAR) inv(i <= n) init by lia {
        if i < n {
            let(arr2, k) = fold(j = i, m = i, b = arr) meas(n - j, LINEAR) inv(j <= n && m < n) init by lia {
                if j < n {
                    if b[j] < b[m] { next j = j + 1, m = j, b = b; } else { next j = j + 1, m = m, b = b; }
                } else { done(b, m); }
            };
            next i = i + 1, arr = swap_at(arr2, i, k, n);
        } else { done arr; }
    }
}
pub fn main() -> u64 {
  let a: Arr[u32, 4] = [30, 10, 40, 20];
  let s = selection_sort(a, 4);
  (s[0] as u64) * 1000 + (s[3] as u64)
}
"#,
    );
    let run = lat(&["run", path.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", both(&run));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "10040");
    let ir = path.with_extension("ll");
    let build = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{}", both(&build));
    let ir = std::fs::read_to_string(ir).unwrap();
    assert!(ir.contains("@lat_swap_at_"), "{ir}");
    assert!(!ir.contains("@lat_swap_at("), "bare call left: {ir}");
}

#[test]
fn an_uninstantiated_template_is_not_emitted_as_invalid_lir() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus/d28/const_len.lat")
        .canonicalize()
        .unwrap();
    let ir = path.with_extension("test.ll");
    let build = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{}", both(&build));
    let ir = std::fs::read_to_string(ir).unwrap();
    assert!(!ir.contains("define") || !ir.contains("@lat_first"), "{ir}");
    let _ = std::fs::remove_file(ir);
}
