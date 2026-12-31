//! Phase C of D-01.6: `Fnv1a64` and the `Hash` impls for the scalar widths,
//! `bool`, `char` and `String` in `core::hash`, plus `String::as_bytes`.
//!
//! The expected numbers are the FNV-1a folds computed independently
//! (hash basis `14695981039346656037`, prime `1099511628211`, one
//! `write_u64`/`write_i64` step per scalar — signed values sign-extended
//! to `u64` — and one byte step per `String` byte), reduced mod 100000.
//! Measured on both executors: the VM runs the program, the native binary
//! is built and run, and the printed lines must be identical.

use std::path::PathBuf;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-hashstd-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn vm(name: &str, src: &str) -> String {
    let path = scratch(name).join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    let o = Command::new(BIN)
        .args(["run", "--entry", "main"])
        .arg(&path)
        .output()
        .expect("lat run");
    assert!(
        o.status.success(),
        "vm {name} failed: {}",
        String::from_utf8_lossy(&o.stdout)
    );
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn native(name: &str, src: &str) -> String {
    let path = scratch(name).join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    let bin = scratch(name).join(format!("{name}.native"));
    let build = Command::new(BIN)
        .arg("build")
        .arg(&path)
        .args(["--target", "llvm", "-o"])
        .arg(&bin)
        .output()
        .expect("lat build");
    assert!(
        build.status.success(),
        "native build {name} failed: {}",
        String::from_utf8_lossy(&build.stdout)
    );
    let o = Command::new(&bin).output().expect("run native artifact");
    assert!(o.status.success(), "native {name} failed");
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn both(name: &str, src: &str, expected: &str) {
    let v = vm(name, src);
    let n = native(name, src);
    assert_eq!(v, format!("{expected}0\n"), "vm {name}");
    assert_eq!(n, expected, "native {name}");
}

const HEADER: &str = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 65536, work <= 65536, mem <= 256)
{
"#;

#[test]
fn scalar_hash_matches_fnv1a() {
    let src = format!(
        "use core::hash::{{Hash, Hasher, Fnv1a64}};\n\n{HEADER}  let mut s = Fnv1a64::new();\n  let a = 41u64;\n  let b = true;\n  let c = 'a';\n  let d = -7i64;\n  a.hash(&mut s);\n  b.hash(&mut s);\n  c.hash(&mut s);\n  d.hash(&mut s);\n  println!(\"{{}}\", s.finish() % 100000u64);\n  s.free();\n  0\n}}\n"
    );
    both("scalars", &src, "24761\n");
}

#[test]
fn string_hash_and_as_bytes() {
    let src = format!(
        "use core::hash::{{Hash, Hasher, Fnv1a64}};\n\n{HEADER}  let mut s = Fnv1a64::new();\n  let t = String::from_str(\"abc\");\n  t.hash(&mut s);\n  println!(\"{{}}\", s.finish() % 100000u64);\n  s.free();\n  println!(\"{{}}\", t.as_bytes().len());\n  0\n}}\n"
    );
    both("string", &src, "33931\n3\n");
}

#[test]
fn width_hash_matches_fnv1a() {
    let src = format!(
        "use core::hash::{{Hash, Hasher, Fnv1a64}};\n\n{HEADER}  let mut s = Fnv1a64::new();\n  let a = 200u8;\n  let b = 60000u16;\n  let c = -5i32;\n  let d = false;\n  a.hash(&mut s);\n  b.hash(&mut s);\n  c.hash(&mut s);\n  d.hash(&mut s);\n  println!(\"{{}}\", s.finish() % 100000u64);\n  s.free();\n  0\n}}\n"
    );
    both("widths", &src, "83390\n");
}
