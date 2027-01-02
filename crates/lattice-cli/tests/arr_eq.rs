//! Elementwise equality of concrete-size arrays (`docs/SIMULATION_TESTING.md`
//! M1 groundwork): `==`/`!=` on `Arr[T, N]` and the `.eq()` method compare
//! element by element instead of emitting one aggregate `Cmp`, which used
//! to compare handles — equal contents read as unequal on the VM, and
//! aggregates generally disagreed between VM and native.
//!
//! Pinned on all three executors (VM run, native exit code, and
//! `lat test --backend all`):
//!
//! * the operator on integer and float arrays, equal and unequal in the
//!   first, middle and last positions (a prefix-only comparison would
//!   pass the middle case and fail the others);
//! * derived `Eq` on a struct with an array field, through `.eq()` —
//!   the shape derived implementations generate;
//! * a field compared through a hand-written `impl Eq` on its column.
//!
//! And the refusal: equality over a symbolic size (`Arr[T, N]` in a
//! generic signature) is `ARR_EQ_SYMBOLIC`, not a guessed answer.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-arr-eq-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// VM prints the returned value; native returns it as the exit code;
/// `lat test --backend all` runs the `#[test]` twin on vm+jit+native.
fn all_legs(name: &str, src: &str) {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "VM run failed: {}", text(&o));
    assert_eq!(
        String::from_utf8_lossy(&o.stdout).trim(),
        "42",
        "VM printed where the program returns 42"
    );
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
        "native build failed: {}",
        text(&o)
    );
    let out = Command::new(&exe).output().expect("run native program");
    assert_eq!(out.status.code(), Some(42), "native disagrees with the VM");
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "all"]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "backend-all test failed: {}",
        text(&o)
    );
    assert!(
        text(&o).contains("passed, 0 failed"),
        "backend-all summary: {}",
        text(&o)
    );
}

fn rejected(name: &str, src: &str, subcode: &str) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_ne!(o.status.code(), Some(0), "check unexpectedly accepted");
    assert!(
        text(&o).contains(subcode),
        "expected {subcode} in: {}",
        text(&o)
    );
}

const OPERATOR: &str = r#"fn checks() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
    let a: Arr[u64, 3] = [1u64, 2u64, 3u64];
    let b: Arr[u64, 3] = [1u64, 2u64, 3u64];
    let first: Arr[u64, 3] = [9u64, 2u64, 3u64];
    let middle: Arr[u64, 3] = [1u64, 9u64, 3u64];
    let last: Arr[u64, 3] = [1u64, 2u64, 9u64];
    let x: Arr[f64, 2] = [1.5, 2.25];
    let y: Arr[f64, 2] = [1.5, 2.25];
    a == b && a != first && a != middle && a != last && x == y
}

fn main() -> i32 {
    if checks() {
        42i32
    } else {
        7i32
    }
}

#[test]
fn operator_is_elementwise() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
    checks()
}
"#;

const DERIVE: &str = r#"#[derive(Eq)]
struct Wrap { a: Arr[u64, 2], b: u64 }

fn checks() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
    let p = Wrap { a: [1u64, 2u64], b: 3u64 };
    let q = Wrap { a: [1u64, 2u64], b: 3u64 };
    let in_array = Wrap { a: [1u64, 9u64], b: 3u64 };
    let in_scalar = Wrap { a: [1u64, 2u64], b: 9u64 };
    p.eq(&q) && !p.eq(&in_array) && !p.eq(&in_scalar)
}

fn main() -> i32 {
    if checks() {
        42i32
    } else {
        7i32
    }
}

#[test]
fn derived_eq_sees_array_fields() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
    checks()
}
"#;

const FIELD: &str = r#"field Heat1D[const N: u64] {
    temp: f64,
    edge: Tor,
    nbr: Nbr1,
}
impl Eq for Heat1D[4] {
    fn eq(&self, other: &Heat1D[4]) -> bool
        eff() cost(time <= 64, work <= 64, mem = 0)
    {
        self.temp.eq(&other.temp)
    }
}
fn checks() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
    let a: Heat1D[4] = Heat1D { temp: [1.0, 2.0, 3.0, 4.0] };
    let b: Heat1D[4] = Heat1D { temp: [1.0, 2.0, 3.0, 4.0] };
    let c: Heat1D[4] = Heat1D { temp: [1.0, 2.0, 3.0, 9.0] };
    a.eq(&b) && !a.eq(&c)
}

fn main() -> i32 {
    if checks() {
        42i32
    } else {
        7i32
    }
}

#[test]
fn field_columns_compare() -> bool
  eff() cost(time <= 8192, work <= 8192, mem <= 8192)
{
    checks()
}
"#;

#[test]
fn array_equality_is_elementwise_on_all_executors() {
    all_legs("operator", OPERATOR);
}

#[test]
fn derived_eq_sees_array_fields_on_all_executors() {
    all_legs("derive", DERIVE);
}

#[test]
fn field_columns_compare_on_all_executors() {
    all_legs("field", FIELD);
}

#[test]
fn symbolic_size_equality_is_refused() {
    rejected(
        "symbolic",
        "fn same_arr[T: Copy, const N: u64](a: Arr[T, N], b: Arr[T, N]) -> bool\n  eff() cost(time <= 8192, work <= 8192, mem = 0)\n{\n    a == b\n}\nfn main() -> i32 {\n    0i32\n}\n",
        "ARR_EQ_SYMBOLIC",
    );
}
