//! `core::hash::fnv1a32` — the first §12.1 pure algorithm that is a *hash*
//! (DEVIATIONS D-01.6, D-111).
//!
//! The vectors are the published FNV-1a 32-bit answers for `""`, `"a"`, `"abc"`
//! and the pangram, so a wrong mask, a wrong offset basis or a wrong prime shows
//! up as a different number rather than as a passing `lat check`.
//!
//! What makes the function possible now is the checked-arithmetic story, not a
//! new instruction: the accumulator is masked to 32 bits after every step, so
//! `h ^ byte < 2^32` and `h * 16777619 < 2^56` — the product fits in `u64` and
//! the reduction to `2^32` is the mask rather than an overflow. A `u32`
//! implementation would have needed `wrapping_mul`, which the `u64` instances of
//! `std::numeric` provide but a `u32` one does not yet exist for (D-01.6).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-fnv-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Integration fixtures: `#[test]` roots here print to the real stdout so
    // the executors' bytes can be compared — under the default `strict`
    // profile that sys instantiation at a test root is refused
    // (`E3005/UNPROVIDED`, TESTABILITY §2 rule 6), so the scratch project
    // declares `standard`, the announced choice (as in `tests/buffers.rs`).
    static MANIFEST: std::sync::Once = std::sync::Once::new();
    MANIFEST.call_once(|| {
        std::fs::write(
            dir.join("lat.toml"),
            "[package]\nname = \"fnv\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
    });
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

/// The empty input is the offset basis, which is the one vector that says the
/// loop runs zero times rather than one.
#[test]
fn the_empty_input_is_the_offset_basis() {
    let src = r#"use core::hash::fnv1a32;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 8)
{
  let nothing: Arr[u8, 1] = [0u8];
  if fnv1a32(&nothing[0..0]) == 2166136261u32 { 0 } else { 1 }
}
"#;
    let p = scratch("empty", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert_eq!(String::from_utf8_lossy(&o.stdout), "0\n");
}

/// The published vectors, one line each, in both executors.
#[test]
fn fnv1a32_answers_the_published_vectors() {
    let src = r#"use core::hash::fnv1a32;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 64)
{
  let a: Arr[u8, 1] = [97u8];
  let abc: Arr[u8, 3] = [97u8, 98u8, 99u8];
  let hello: Arr[u8, 5] = [104u8, 101u8, 108u8, 108u8, 111u8];
  let fox: Arr[u8, 43] = [
    84u8, 104u8, 101u8, 32u8, 113u8, 117u8, 105u8, 99u8, 107u8, 32u8, 98u8, 114u8, 111u8,
    119u8, 110u8, 32u8, 102u8, 111u8, 120u8, 32u8, 106u8, 117u8, 109u8, 112u8, 115u8, 32u8,
    111u8, 118u8, 101u8, 114u8, 32u8, 116u8, 104u8, 101u8, 32u8, 108u8, 97u8, 122u8, 121u8,
    32u8, 100u8, 111u8, 103u8];
  println!("{}", fnv1a32(&a[0..1]));
  println!("{}", fnv1a32(&abc[0..3]));
  println!("{}", fnv1a32(&hello[0..5]));
  println!("{}", fnv1a32(&fox[0..43]));
  0
}
"#;
    let p = scratch("vectors", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert_eq!(
        String::from_utf8_lossy(&o.stdout),
        "3826002220\n440920331\n1335831723\n76545936\n0\n"
    );
}

/// …and the native leg answers the same, through `--backend both`.
#[test]
fn fnv1a32_agrees_between_the_executors() {
    let src = r#"use core::hash::fnv1a32;

#[test]
fn fnv_agrees(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 64)
{
  let abc: Arr[u8, 3] = [97u8, 98u8, 99u8];
  let hello: Arr[u8, 5] = [104u8, 101u8, 108u8, 108u8, 111u8];
  fnv1a32(&abc[0..3]) == 440920331u32 && fnv1a32(&hello[0..5]) == 1335831723u32
}
"#;
    let p = scratch("both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("vm == native"), "{t}");
    assert!(!t.contains("DIVERGED"), "{t}");
}
