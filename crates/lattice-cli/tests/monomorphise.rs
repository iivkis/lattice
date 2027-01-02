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
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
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
