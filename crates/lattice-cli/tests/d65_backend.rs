//! D-65: what a native target can and cannot execute.
//!
//! Two independent gaps were reported together. (1) A string literal erased to
//! `LirTy::Ptr` with no object behind it, so the emitter fell through to
//! `add ptr 0, 0` — not IR — and every native program with a literal failed in
//! clang. The literal is now a real module-level object with the hosted
//! runtime's allocation header, so `len` and the pointer are ordinary
//! operations. (2) `__lat_derive_*` is a VM-side reflective walker; a native
//! target used to emit a call to an undefined symbol, and clang answered with
//! `use of undefined value '@lat___lat_derive_…'`. That is a fail-stop, but the
//! diagnostic came from the C compiler about a mangled name. It is now the
//! backend's own `E5005/DERIVE_RUNTIME`, which names the derive operation.
//!
//! Both halves are pinned here, and the VM half of the derive contract is
//! asserted too: refusing a traversal natively must not change what `lat run`
//! does.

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
    let dir = lattice_tool::scratch::base().join(format!("lat-d65-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    stdout(&o).trim().to_string()
}

/// `Ok(ir)` or the diagnostics of a refused `--target llvm-ir` build.
fn llvm_ir(name: &str, src: &str) -> Result<String, String> {
    let p = scratch(name, src);
    let ir = p.with_extension("ll");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir.to_str().unwrap(),
    ]);
    if o.status.code() == Some(0) {
        Ok(std::fs::read_to_string(&ir).expect("read IR"))
    } else {
        Err(stdout(&o))
    }
}

/// The literal case D-65 reported: `let text = "abc"; text.len()`.
#[test]
fn a_string_literal_is_a_real_object_in_the_ir() {
    let src = r#"
pub fn main() -> i64 {
  let text = "abc";
  text.len() as i64
}
"#;
    let ir = llvm_ir("literal", src).expect("literal must reach the backend");
    assert_eq!(run("literal", src), "3", "the VM answer is the byte length");
    // One object per distinct payload, with the header the runtime reads, and a
    // payload pointer at the documented offset.
    assert!(
        ir.contains("@lat_str_0 = private unnamed_addr constant"),
        "{ir}"
    );
    assert!(
        ir.contains("i64 3, i64 1279349843"),
        "the header carries the byte length and the static magic: {ir}"
    );
    assert!(
        ir.contains("getelementptr inbounds i8, ptr @lat_str_0, i64 64"),
        "{ir}"
    );
    // `str` is a length-carrying view (D-01.5): the literal's byte count rides
    // with the pointer, so `len` reads the pair instead of the object header.
    assert!(
        ir.contains("%litpair0 = insertvalue { ptr, i64 } undef, ptr %litdata0, 0"),
        "{ir}"
    );
    assert!(
        ir.contains("%v0 = insertvalue { ptr, i64 } %litpair0, i64 3, 1"),
        "the literal's own length is part of the value: {ir}"
    );
    assert!(
        ir.contains("%v1 = extractvalue { ptr, i64 } %v0, 1"),
        "the length comes from the view, not from a header lookup: {ir}"
    );
    assert!(!ir.contains("call i64 @lat_alloc_len"), "{ir}");
    // The old failure mode was a pointer-shaped constant with no object.
    assert!(!ir.contains("add ptr"), "{ir}");
}

/// Identical payloads share one object, and an empty literal still has a header.
#[test]
fn literals_are_interned_by_payload() {
    let src = r#"
pub fn main() -> i64 {
  let a = "same";
  let b = "same";
  let c = "";
  (a.len() as i64) * 10 + (b.len() as i64) + (c.len() as i64)
}
"#;
    let ir = llvm_ir("interned", src).expect("interned literals must build");
    assert_eq!(run("interned", src), "44", "4 * 10 + 4 + 0");
    for id in 0..2 {
        assert!(
            ir.contains(&format!("@lat_str_{id} = private unnamed_addr constant")),
            "object {id} is declared once: {ir}"
        );
    }
    // Two distinct payloads share one object per payload — not one per use site.
    assert!(!ir.contains("@lat_str_2"), "{ir}");
}

/// An `own` binding initialized from a literal is what made a static object
/// dangerous: the erasure emits `lat_free` on it. The object lives in read-only
/// storage for the whole run and is shared by every use of the same payload, so
/// there is nothing to release — the runtime treats it as a no-op rather than
/// handing a static address to the allocator, and the VM agrees.
#[test]
fn an_owned_literal_can_be_freed() {
    let src = r#"
pub fn main() -> i64 {
  let owned: own str = "abc";
  let n = owned.len();
  owned.free();
  n as i64
}
"#;
    // An owned literal is a view over the module's static bytes, so `free` has
    // nothing to release (D-01.5).  The IR states that instead of handing a
    // `{ ptr, i64 }` view to the allocator's `free`.
    let ir = llvm_ir("owned_literal", src).expect("an owned literal must build");
    assert!(ir.contains("; free of a view: nothing to release"), "{ir}");
    assert!(!ir.contains("call void @lat_free"), "{ir}");
    // The view still knows its own length after the no-op `free`.
    assert_eq!(run("owned_literal", src), "3");
}

/// A derived traversal has no native runtime: the backend says so itself.
#[test]
fn a_derived_traversal_is_refused_natively_with_its_own_diagnostic() {
    let src = r#"
use std::fmt;

#[derive(Debug)]
pub struct Outer { a: i64 }

pub fn main() -> i64 {
  let text = try fmt::to_string(&Outer { a: 1 }) else |e| { return -1; };
  let code = if text.as_str() == "Outer { a: 1 }" { 1i64 } else { 0i64 };
  text.free();
  code
}
"#;
    let refusal = llvm_ir("derived", src).expect_err("native derive has no runtime");
    assert!(
        refusal.contains("E5005/DERIVE_RUNTIME"),
        "the backend names the gap: {refusal}"
    );
    assert!(
        refusal.contains("Debug::fmt_debug"),
        "the operation is named, not a mangled symbol: {refusal}"
    );
    assert!(refusal.contains("lat run"), "{refusal}");
    // A clang transcript is not the diagnostic: the module is never written.
    assert!(!refusal.contains("use of undefined value"), "{refusal}");
    // Same program, same answer, in the executor that does have the walker.
    assert_eq!(run("derived", src), "1");
}

/// The rejection is about the traversal, not about `#[derive]`: the field-walk
/// derives keep compiling for native targets.
#[test]
fn field_walk_derives_still_reach_the_backend() {
    let src = r#"
#[derive(Clone, Eq, Ord)]
pub struct P[T] { x: T }

pub fn main() -> i64 {
  let c = P[i64] { x: 7 }.clone();
  let same = P[i64] { x: 3 }.eq(&P[i64] { x: 3 });
  let diff = P[i64] { x: 3 }.eq(&P[i64] { x: 4 });
  let p = P[i64] { x: 1 };
  let q = P[i64] { x: 2 };
  let code = match p.cmp(&q) {
    Ordering::Less => 1,
    Ordering::Equal => 2,
    Ordering::Greater => 3,
  };
  if same && !diff { c.x + code } else { 0 }
}
"#;
    llvm_ir("field_walk", src)
        .expect("Clone/Eq/Ord are field walks and have no runtime dependency");
    assert_eq!(run("field_walk", src), "8", "7 + Less");
}
