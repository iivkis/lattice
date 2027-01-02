//! A `Fin`/`Nat` value threaded through a block parameter (DEVIATIONS
//! D-134, D-135).
//!
//! D-134: an index-style `Fin[5]` result read as the right operand of `&&`
//! after a call printed the `else` answer on every executor. Lowering was
//! correct; erasure typed region parameters with `lir_ty`, which erases
//! `Fin`/`Nat` to nothing, so the comparison that read the parameter was
//! dropped and the join argument with it — the parameter arrived
//! default-initialized. Region parameters are runtime occurrences by
//! construction, so erasure now types them (and filters terminator
//! arguments) with `stored_lir_ty`, which maps `Fin`/`Nat` to `u64`.
//!
//! D-135: a dead `if` between branches made the native emitter take a
//! buffer pointer where the condition `i1` belonged (`br i1 %v0`), and
//! clang rejected the IR. Same root cause: once the `Fin` parameter carried
//! its real type, the phi types downstream agreed again.
//!
//! Each program is asked of the VM (`lat run` prints the returned value)
//! and of the native executable (its exit code is the returned value).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-fin-thread-{}", std::process::id()));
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
        "native build failed (D-135 shape): {}",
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

/// D-134, minimal: without the `&&` the same comparison answers 42; with it
/// the `Fin` parameter threaded into the right-operand region arrived as 0.
const FIN_AFTER_AND: &str = r#"pub fn small() -> Fin[5]
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  3u64
}
pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let n = small();
  if true && n == 3u64 { 42i64 } else { -1i64 }
}
"#;

#[test]
fn a_fin_read_after_and_keeps_its_value() {
    both_legs("fin_after_and", FIN_AFTER_AND);
}

/// D-134 as recorded: an array index read as the left `&&` operand after a
/// `&mut` call, with the `Fin` comparison on the right. Both legs used to
/// answer -1; let-binding the conjuncts (the recorded workaround) answered 42.
const FIN_AFTER_MUT_CALL: &str = r#"pub fn put(buf: &mut Arr[u8, 4], i: u64, v: u8)
  requires i < 4u64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  buf[i] = v;
}
pub fn small() -> Fin[5]
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  3u64
}
pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)
{
  let mut buf: Arr[u8, 4] = [0u8, 0u8, 0u8, 0u8];
  put(&mut buf, 1u64, 65u8);
  let n = small();
  if buf[1] == 65u8 && n == 3u64 { 42i64 } else { -1i64 }
}
"#;

#[test]
fn a_fin_after_a_mut_call_with_an_index_read_keeps_its_value() {
    both_legs("fin_after_mut_call", FIN_AFTER_MUT_CALL);
}

/// D-135 as recorded: a dead `if` whose branch only discards a value sits
/// between the `match` arms and the final branch. The VM and JIT answered
/// 42; the native emitter produced `br i1 %v0` with `%v0` a buffer pointer
/// and clang rejected the module before it ever ran.
const DEAD_IF_BETWEEN_BRANCHES: &str = r#"use std::text::encode_utf8;
pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)
{
  let mut buf: Arr[u8, 4] = [0u8, 0u8, 0u8, 0u8];
  let n1 = encode_utf8('a', &mut buf);
  let b0 = buf[0];
  let c2 = char::from_u32(0xE9u32);
  let ok2 = match c2 {
    Some(ch) => {
      let n = encode_utf8(ch, &mut buf);
      n == 2u64 && buf[0] == 0xC3u8 && buf[1] == 0xA9u8
    }
    None => false,
  };
  let c3 = char::from_u32(0x20ACu32);
  let ok3 = match c3 {
    Some(ch) => {
      let n = encode_utf8(ch, &mut buf);
      n == 3u64 && buf[0] == 0xE2u8 && buf[1] == 0x82u8 && buf[2] == 0xACu8
    }
    None => false,
  };
  if n1 == 1u64 { let _ = b0; }
  if ok2 && ok3 { 42i64 } else { -1i64 }
}
"#;

#[test]
fn a_dead_if_between_branches_keeps_the_next_branch_on_native() {
    both_legs("dead_if_between", DEAD_IF_BETWEEN_BRANCHES);
}
