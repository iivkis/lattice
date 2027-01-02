//! A literal return value reaches the caller — D-23.
//!
//! Terminators carry SSA values only, and the tail-expression path collected
//! them with `value_list`, which turned every non-unit literal into `vec![]`.
//! `fn seven() -> u64 { 7 }` therefore lowered to an empty `ret`: the VM printed
//! nothing and the backend emitted `ret void` from a function declared `-> i64`.
//! The value is now materialised as a ghost-const, exactly like a literal
//! operand of an arithmetic operation.
//!
//! These tests pin the value (VM) and the emitted signature (backend), because
//! the two can only disagree about a dropped return value silently.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-returns-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run_with_args(name: &str, src: &str, entry: &str, args: &[&str]) -> String {
    let p = scratch(name, src);
    let mut argv = vec!["run", p.to_str().unwrap(), "--entry", entry];
    for arg in args {
        argv.push("--arg");
        argv.push(arg);
    }
    let o = lat(&argv);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    stdout(&o).trim().to_string()
}

fn run(name: &str, src: &str, entry: &str) -> String {
    run_with_args(name, src, entry, &[])
}

const CONSTANTS: &str = r#"
pub fn seven() -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  7
}

pub fn via_return() -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  return 9;
}

pub fn nothing() -> ()
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  ()
}

pub fn pick(n: u64) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  if n > 0 { 1 } else { 2 }
}
"#;

#[test]
fn a_literal_tail_expression_is_returned() {
    assert_eq!(run("seven", CONSTANTS, "seven"), "7");
}

#[test]
fn an_explicit_return_of_a_literal_is_returned() {
    assert_eq!(run("via_return", CONSTANTS, "via_return"), "9");
}

#[test]
fn a_unit_return_stays_empty() {
    assert_eq!(run("nothing", CONSTANTS, "nothing"), "");
}

#[test]
fn a_literal_in_a_branch_is_returned() {
    assert_eq!(run_with_args("pick", CONSTANTS, "pick", &["0"]), "2");
}

#[test]
fn the_returned_value_is_in_the_ir() {
    let p = scratch("ir", CONSTANTS);
    let out = p.with_extension("ll");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let ir = std::fs::read_to_string(&out).unwrap();
    // A function declared to return `i64` must not return `void`.
    assert!(
        !ir.contains("define i64 @lat_seven() {\nR1:\n  ret void"),
        "{ir}"
    );
    assert!(ir.contains("define i64 @lat_seven()"), "{ir}");
    let body = ir
        .split("define i64 @lat_seven()")
        .nth(1)
        .and_then(|rest| rest.split('}').next())
        .unwrap_or_default();
    assert!(body.contains("ret i64"), "seven returns nothing:\n{body}");
}
