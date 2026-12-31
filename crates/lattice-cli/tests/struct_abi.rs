//! Struct field access and the C aggregate boundary (DEVIATIONS D-31).
//!
//! The recorded defect was a field access lowering to a call to an
//! undeclared symbol (`call i64 @lat_Slot__base()`), which clang refused.
//! Field offsets fixed that for IR; what remained was the native side:
//! a nested aggregate field used to emit `load ptr` + dereference (the
//! inner struct's first word read as an address — a native segfault on
//! `o.inner.x`), and the entry ABI for struct parameters/results was
//! unverified. These pins hold the shapes measured 2026-12-30: nested
//! reads, construction from a field, a call result's field, borrowed
//! write-through, field borrows vs reference-field reads (the
//! `Field.address` distinction), and the c-shared boundary from a real
//! C caller (flat, padded, nested, and slice-view fields).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-struct-abi-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("program.lat");
    std::fs::write(&path, src).unwrap();
    path
}

fn stdout(output: &Output) -> String {
    let mut text = String::from_utf8_lossy(&output.stdout).to_string();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    text
}

const HEADER: &str =
    "pub struct Inner { x: u64, y: u64 }\npub struct Outer { inner: Inner, tag: u64 }\n";

/// A program whose `main` returns 0 exactly when its assertion holds.
fn prog(body: &str) -> String {
    format!("{HEADER}pub fn main() -> i64 {{\n{body}\n}}\n")
}

fn run_ok(name: &str, src: &str) {
    let path = scratch(name, src);
    let output = lat(&["run", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert_eq!(text.trim(), "0", "{text}");
}

/// The same program, built natively: the exit code is `main`'s return value.
fn native_ok(name: &str, src: &str) {
    use lattice_llvm::toolchain::Toolchain;
    if !Toolchain::detect().can_build_native() {
        return;
    }
    let path = scratch(name, src);
    let bin = path.with_extension("");
    let output = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        bin.to_str().unwrap(),
    ]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let output = Command::new(&bin).output().expect("run native binary");
    assert_eq!(output.status.code(), Some(0), "native exit");
}

#[test]
fn nested_field_access_agrees() {
    let cases: &[(&str, &str)] = &[
        (
            "nested-read",
            "    let o = Outer { inner: Inner { x: 3, y: 4 }, tag: 5 };\n    if o.inner.x + o.inner.y + o.tag == 12 { 0 } else { 1 }",
        ),
        (
            "construct-from-field",
            "    let o = Outer { inner: Inner { x: 3, y: 4 }, tag: 5 };\n    let o2 = Outer { inner: o.inner, tag: 9 };\n    if o2.inner.y + o2.tag == 13 { 0 } else { 1 }",
        ),
        (
            "owned-place-update",
            "    let mut o = Outer { inner: Inner { x: 3, y: 4 }, tag: 5 };\n    o.inner.x = 42;\n    if o.inner.x + o.inner.y == 46 { 0 } else { 1 }",
        ),
    ];
    for (name, body) in cases {
        run_ok(name, &prog(body));
        native_ok(name, &prog(body));
    }
}

#[test]
fn borrowed_write_through_and_call_result_field_agree() {
    let borrowed = format!(
        "{HEADER}pub fn bump(o: &mut Outer) {{ o.inner.x = o.inner.x + 1; }}\npub fn main() -> i64 {{\n    let mut o = Outer {{ inner: Inner {{ x: 3, y: 4 }}, tag: 5 }};\n    bump(&mut o);\n    if o.inner.x + o.tag == 9 {{ 0 }} else {{ 1 }}\n}}\n"
    );
    run_ok("borrowed-write-through", &borrowed);
    native_ok("borrowed-write-through", &borrowed);

    let call_result = format!(
        "{HEADER}pub fn mk(v: u64) -> Inner {{ Inner {{ x: v, y: v + 1 }} }}\npub fn main() -> i64 {{\n    if mk(41).x == 41 {{ 0 }} else {{ 1 }}\n}}\n"
    );
    run_ok("call-result-field", &call_result);
    native_ok("call-result-field", &call_result);
}

/// A borrow of a field and a value read of a reference-typed field erase
/// to the same `Ptr` result type; erasure marks the borrow
/// (`LirInstr::Field.address`) so the emitter takes the field's storage
/// address instead of loading a stored word — and loads the word for the
/// value read. Both directions are pinned here because the two shapes
/// are indistinguishable in the result type alone (D-31 successor fix,
/// 2026-12-30). The mutable struct-field borrow on a `#[repr("C")]`
/// aggregate is pinned in `places.rs`; on a value aggregate the
/// frontend rejects it (`E2007/THROUGH_BORROW`, D-79).
#[test]
fn field_borrow_and_reference_field_read_agree() {
    let cases: &[(&str, &str)] = &[
        (
            "immutable-field-borrow",
            "pub struct Inner { x: u64, y: u64 }\npub struct Outer { inner: Inner, tag: u64 }\npub fn get(i: &Inner) -> u64 { i.x }\npub fn main() -> i64 {\n    let o = Outer { inner: Inner { x: 41, y: 1 }, tag: 1 };\n    if get(&o.inner) + o.tag == 42 { 0 } else { 1 }\n}\n",
        ),
        (
            "reference-field-value-read",
            "pub struct Inner { n: u64 }\npub struct S { p: &Inner, tag: u64 }\npub fn main() -> i64 {\n    let i = Inner { n: 41u64 };\n    let s = S { p: &i, tag: 1u64 };\n    if s.p.n + s.tag == 42 { 0 } else { 1 }\n}\n",
        ),
        (
            "mutable-array-field-borrow",
            "#[repr(\"C\")]\npub struct Inner { n: u64 }\n#[repr(\"C\")]\npub struct Holder { items: Arr[Inner, 2], tag: u64 }\npub fn bump(a: &mut Arr[Inner, 2]) -> u64 { a[1].n += 10u64; a[1].n }\npub fn main() -> i64 {\n    let mut h = Holder { items: [Inner { n: 3u64 }, Inner { n: 4u64 }], tag: 1u64 };\n    bump(&mut h.items);\n    if h.items[1].n == 14 && h.tag == 1 { 0 } else { 1 }\n}\n",
        ),
    ];
    for (name, src) in cases {
        run_ok(name, src);
        native_ok(name, src);
    }
}

/// A C compiler that actually compiles, probed the way `bind_preflight`
/// probes: `clang` in a bare sandbox is often the `zig cc` wrapper, which
/// must not be mistaken for a working frontend.
fn frontend() -> Option<String> {
    static FOUND: OnceLock<Option<String>> = OnceLock::new();
    FOUND
        .get_or_init(|| {
            let dir = lattice_tool::scratch::base()
                .join(format!("lat-struct-abi-probe-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            let probe = dir.join("probe.c");
            std::fs::write(&probe, "int main(void) { return 0; }\n").unwrap();
            let mut found = None;
            for name in ["cc", "gcc", "clang"] {
                let works = Command::new(name)
                    .arg("-fsyntax-only")
                    .arg(&probe)
                    .output()
                    .map(|o| o.status.success())
                    .unwrap_or(false);
                if works {
                    found = Some(name.to_string());
                    break;
                }
            }
            let _ = std::fs::remove_dir_all(&dir);
            found
        })
        .clone()
}

const BOUNDARY: &str = r#"pub struct Slot { base: u64, at: u64 }
pub fn get(s: Slot) -> u64 { s.base + s.at }
pub fn make(x: u64) -> Slot { Slot { base: x, at: x + 1 } }
pub struct Padded { a: u8, b: u64 }
pub fn getb(p: Padded) -> u64 { p.b }
pub fn geta(p: Padded) -> u64 { p.a as u64 }
pub struct Inner { x: u64, y: u64 }
pub struct Outer { inner: Inner, tag: u64 }
pub fn getsum(o: Outer) -> u64 { o.inner.x + o.inner.y + o.tag }
pub struct FinSlot {
  arr: &Arr[u64, 4],
  at: Fin[4],
}
pub fn fget(s: FinSlot) -> u64
  requires s.at < 4
  ensures true
  eff() cost(work <= 4)
{
  s.arr[s.at]
}
pub fn main() -> i64 { 0 }
"#;

const BOUNDARY_C: &str = r#"#include <stdint.h>
#include <stdio.h>
struct Slot { uint64_t base; uint64_t at; };
struct Padded { uint8_t a; uint64_t b; };
struct Inner { uint64_t x; uint64_t y; };
struct Outer { struct Inner inner; uint64_t tag; };
struct FinSlot { uint64_t *arr; uint64_t at; };
uint64_t lat_get(struct Slot *s);
void lat_make(struct Slot *ret, uint64_t x);
uint64_t lat_getb(struct Padded *p);
uint64_t lat_geta(struct Padded *p);
uint64_t lat_getsum(struct Outer *o);
uint64_t lat_fget(struct FinSlot *s);
int main(void) {
    struct Slot s = {10, 20};
    struct Slot made;
    lat_make(&made, 10);
    struct Padded p; p.a = 200; p.b = 123456789;
    struct Outer o = {{3, 4}, 5};
    uint64_t arr[4] = {5, 6, 7, 8};
    struct FinSlot fs = {arr, 2};
    int ok = lat_get(&s) == 30
        && made.base == 10 && made.at == 11
        && lat_getb(&p) == 123456789 && lat_geta(&p) == 200
        && lat_getsum(&o) == 12
        && lat_fget(&fs) == 7;
    printf("boundary ok=%d\n", ok);
    return ok ? 0 : 1;
}
"#;

#[test]
fn c_shared_boundary_matches_the_declared_layout() {
    use lattice_llvm::toolchain::Toolchain;
    let Some(cc) = frontend() else { return };
    if !Toolchain::detect().can_build_native() {
        return;
    }
    let dir =
        lattice_tool::scratch::base().join(format!("lat-struct-abi-c-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("boundary.lat");
    std::fs::write(&src, BOUNDARY).unwrap();
    let so = dir.join("boundary.so");
    let output = lat(&[
        "build",
        src.to_str().unwrap(),
        "--target",
        "c-shared",
        "-o",
        so.to_str().unwrap(),
    ]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let c_src = dir.join("call.c");
    std::fs::write(&c_src, BOUNDARY_C).unwrap();
    let exe: PathBuf = dir.join("call");
    let output = Command::new(&cc)
        .arg(&c_src)
        .arg(&so)
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("run C compiler");
    let text = stdout(&output);
    assert!(output.status.success(), "{text}");
    let output = Command::new(&exe).output().expect("run C harness");
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let _: &Path = &exe; // the harness binary stays in the scratch dir for inspection
}
