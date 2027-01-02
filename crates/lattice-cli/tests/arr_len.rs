//! `len()` of a generic `Arr[T, n]` is the element count (DEVIATIONS
//! D-136; SPEC §11.1 L5).
//!
//! Lowering folds `len()` only when the bound is a literal. A
//! const-generic bound reached erasure still as `Op::Len`, and every
//! executor answered with the allocation's *byte* length: `len()` on a
//! generic `Arr[f64, 4]` read back 32, on VM, JIT and native alike —
//! the executors agreed, so differential execution could not see it.
//! Erasure now completes the L5 fold for a closed `Arr`/`Bytes`
//! operand (L6 makes the bound closed there), the same place L1–L6 are
//! invariants.
//!
//! The third program is the shape that found it: a periodic boundary
//! read `data[len() - 1]`, which read element 31 of a 4-element array.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-arr-len-{}", std::process::id()));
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

fn run_vm(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "VM run failed: {}", text(&o));
    String::from_utf8_lossy(&o.stdout).trim().to_string()
}

fn run_native(name: &str, src: &str) -> i64 {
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
        "native build failed: {}",
        text(&o)
    );
    let out = Command::new(&exe).output().expect("run native program");
    out.status.code().unwrap_or(-1) as i64
}

fn both_legs(name: &str, src: &str) {
    let vm = run_vm(name, src);
    assert_eq!(vm, "42", "VM printed {vm} where the program returns 42");
    let native = run_native(name, src);
    assert_eq!(native, 42, "native returned {native} where 42 was expected");
}

const LEN_BORROW_GENERIC: &str = r#"pub fn get_len[const n: Nat](data: &Arr[f64, n]) -> u64
    eff() cost(time <= 8, work <= 8, mem = 0)
{ data.len() }
pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem = 0)
{
    let data: Arr[f64, 4] = [10.0, 20.0, 30.0, 40.0];
    if get_len(&data) == 4u64 { 42i64 } else { -1i64 }
}
"#;

#[test]
fn generic_len_through_a_borrow_is_the_element_count() {
    both_legs("len_borrow_generic", LEN_BORROW_GENERIC);
}

const LEN_VALUE_GENERIC: &str = r#"pub fn get_len[const n: Nat](data: Arr[f64, n]) -> u64
    eff() cost(time <= 8, work <= 8, mem = 0)
{ data.len() }
pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem = 0)
{
    let data: Arr[f64, 4] = [10.0, 20.0, 30.0, 40.0];
    if get_len(data) == 4u64 { 42i64 } else { -1i64 }
}
"#;

#[test]
fn generic_len_through_a_value_is_the_element_count() {
    both_legs("len_value_generic", LEN_VALUE_GENERIC);
}

/// The shape that found D-136 while prototyping the simulation field
/// library: a periodic (torus) left neighbour read through `len() - 1`.
/// Before the fix this read element 31 of a 4-element array on the VM
/// (trapped) and drifted on native.
const LEN_WRAP_READ: &str = r#"pub fn left_wrap[const n: Nat](data: &Arr[f64, n], i: u64) -> f64
    requires i < n && n > 0u64
    eff() cost(time <= 32, work <= 32, mem = 0)
{
    let len = data.len();
    if i > 0u64 { data[i - 1u64] } else { data[len - 1u64] }
}
pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem = 0)
{
    let data: Arr[f64, 4] = [10.0, 20.0, 30.0, 40.0];
    let l = left_wrap(&data, 0u64);
    let m = left_wrap(&data, 2u64);
    if l == 40.0 && m == 20.0 { 42i64 } else { -1i64 }
}
"#;

#[test]
fn a_wrap_read_through_len_reads_the_last_element() {
    both_legs("len_wrap_read", LEN_WRAP_READ);
}
