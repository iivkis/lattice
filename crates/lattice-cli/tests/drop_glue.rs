//! Element drop glue of §12.2 (DEVIATIONS D-01.2).
//!
//! A `Vec[T]` of elements the runtime cannot release — a nominal type with a
//! `Free` impl — is drained by a *program*, not by a runtime entry point: the
//! expansion injects `__lat_drop_vec`, which walks the vector and calls
//! `T::free` on each element, and the lowering calls it before the runtime frees
//! the block. The runtime therefore needs no function values, and both executors
//! inherit the same two steps in the same order.
//!
//! The tests here pin the parts that can be observed: the value both executors
//! answer, the `Free` call in the emitted IR, the leak that a missing `free`
//! still is, and the two refusals (no `Free`, nested owned container).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-glue-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn run(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lattice_tool::driver::with_driver(BIN, |d| d.run(&["run", p.to_str().unwrap()], &[], None).into_output());
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}{}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    stdout(&o).trim().to_string()
}

fn check(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lattice_tool::driver::with_driver(BIN, |d| d.run(&["check", p.to_str().unwrap()], &[], None).into_output());
    format!("{}{}", stdout(&o), String::from_utf8_lossy(&o.stderr))
}

fn native(name: &str, src: &str) -> i64 {
    let p = scratch(name, src);
    let exe = p.with_extension("native");
    let o = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &[
                "build",
                p.to_str().unwrap(),
                "--target",
                "llvm",
                "-o",
                exe.to_str().unwrap(),
            ],
            &[],
            None,
        )
        .into_output()
    });
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}{}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    Command::new(exe)
        .status()
        .expect("run native program")
        .code()
        .unwrap() as i64
}

fn llvm_ir(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let out = p.with_extension("ll");
    let _ = std::fs::remove_file(&out);
    let o = lattice_tool::driver::with_driver(BIN, |d| {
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
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    std::fs::read_to_string(&out).expect("read ir")
}

const BAG: &str = r#"
#[derive(Free)]
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut v: own Vec[own Bag] = Vec::new();
  let mut a = Bag { name: String::new() };
  a.name.push_str("hello");
  v.push(a);
  let mut b = Bag { name: String::new() };
  b.name.push_str("xy");
  v.push(b);
  let n = v.len() as i64;
  let popped = match v.pop() {
    Some(x) => x,
    None => Bag { name: String::new() },
  };
  let m = popped.name.len() as i64;
  popped.free();
  v.free();
  n * 10 + m
}
"#;

/// `Vec[own Bag]::free` releases each element through `Bag::free` and then the
/// block: two elements, one taken out by `pop`, the second drained by `free`.
#[test]
fn a_vector_of_nominal_elements_is_drained() {
    assert_eq!(run("drain", BAG), "22");
    assert_eq!(native("drain", BAG), 22);
}

/// The drain is a real call into the element's generated `Free`, visible in the
/// emitted IR: the runtime is not asked to invent drop glue it cannot express.
#[test]
fn the_drain_calls_the_elements_free() {
    let ir = llvm_ir("drain_ir", BAG);
    let helper = ir
        .lines()
        .position(|line| line.contains("define") && line.contains("__lat_drop_vec"))
        .unwrap_or_else(|| panic!("no __lat_drop_vec in IR:\n{ir}"));
    let body: String = ir
        .lines()
        .skip(helper)
        .take_while(|line| !line.starts_with('}'))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        body.contains("lat_Bag__free"),
        "the drain never calls the element's Free:\n{body}"
    );
}

/// `clear` keeps the block and releases what the elements own: the vector is
/// still usable afterwards.
#[test]
fn clear_frees_the_elements_and_keeps_the_block() {
    let src = r#"
#[derive(Free)]
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut v: own Vec[own Bag] = Vec::new();
  v.push(Bag { name: String::new() });
  v.push(Bag { name: String::new() });
  v.clear();
  let n = v.len() as i64;
  v.free();
  n + 5
}
"#;
    assert_eq!(run("clear", src), "5");
    assert_eq!(native("clear", src), 5);
}

/// A vector that is never freed is still a leak, element glue or not.
#[test]
fn an_unfreed_vector_is_a_leak() {
    let src = r#"
#[derive(Free)]
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut v: own Vec[own Bag] = Vec::new();
  v.push(Bag { name: String::new() });
  v.len() as i64
}
"#;
    let out = check("leak", src);
    assert!(out.contains("E3003/LEAK"), "{out}");
}

/// An element with no `Free` at all is refused at the declaration: the runtime
/// owns nothing for it, so admitting it would leak silently.
#[test]
fn an_element_without_free_is_refused() {
    let src = r#"
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut v: own Vec[own Bag] = Vec::new();
  v.push(Bag { name: String::new() });
  v.clear();
  v.free();
  0
}
"#;
    let out = check("no_free", src);
    assert!(out.contains("E5005/VEC_ELEMENT"), "{out}");
    assert!(out.contains("#[derive(Free)]"), "{out}");
}

/// `Vec[Vec[Bag]]` is refused rather than leaked: releasing an inner container
/// needs `Free` on the container itself, which this build cannot instantiate.
#[test]
fn a_nested_owned_container_is_refused() {
    let src = r#"
#[derive(Free)]
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut outer: own Vec[own Vec[own Bag]] = Vec::new();
  let mut inner: own Vec[own Bag] = Vec::new();
  inner.push(Bag { name: String::new() });
  outer.push(inner);
  outer.free();
  0
}
"#;
    let out = check("nested", src);
    assert!(out.contains("E5005/VEC_ELEMENT"), "{out}");
    assert!(out.contains("container of containers"), "{out}");
}

/// `Box[own Bag]::free` frees the element through the live block and then the
/// block, so the element's string is released exactly once. Native is not
/// asserted: `Box[aggregate]` traps there for the reason D-01.3 records.
#[test]
fn a_box_of_a_nominal_element_is_released() {
    let src = r#"
#[derive(Free)]
pub struct Bag { name: own String }

pub fn main() -> i64 {
  let mut b: own Box[own Bag] = Box::new(Bag { name: String::new() });
  let name = b.get();
  name.name.push_str("abc");
  let n = name.name.len() as i64;
  b.free();
  n
}
"#;
    assert_eq!(run("box", src), "3");
    // The element is released through the live block and the block after it:
    // freeing the block first would free the memory the element's `Free` reads.
    let ir = llvm_ir("box_ir", src);
    let element = ir
        .find("call void @lat_Bag__free")
        .expect("no element free");
    let block = ir.find("call void @lat_vec_free").expect("no block free");
    assert!(
        element < block,
        "the block is freed before its element:\n{ir}"
    );
}
