//! The mask bound: `x & m <= m` for a constant mask (DEVIATIONS D-114).
//!
//! `&` cannot set a bit that the mask clears, so the result is bounded by the
//! mask whatever the operand is — a fact about the operation, not about the
//! operands. It is what makes a *masked index* (`w[i & 63]`) and a narrowing cast
//! after a mask (`h & 0xFFFF_FFFF as u32`) provable without an explicit guard, and
//! the tests below pin both the acceptance and its tightness: the same shape with
//! a mask wider than the array must still be refused, and an *unmasked* value
//! must still need its own bound.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-mask-{}", std::process::id()));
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

/// A ring buffer read by a masked index: the mask is what keeps the index inside
/// the four elements, so the program is provable *and* its answer is checked
/// (each element is read twice in eight steps, so the sum is `2 * 100`).
#[test]
fn a_masked_index_is_provable_and_runs() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 512, work <= 512, mem <= 64)
{
  let w: Arr[u64, 4] = [10u64, 20u64, 30u64, 40u64];
  let total = fold (i = 0u64, acc = 0u64)
    meas(8u64 - i, LINEAR) inv(i <= 8u64) init by lia
  {
    if i < 8u64 { next i = i + 1u64, acc = acc + w[i & 3u64]; }
    else { done acc; }
  };
  println!("{}", total);
  0
}
"#;
    let p = scratch("index", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert_eq!(String::from_utf8_lossy(&o.stdout), "200\n0\n");
}

/// The mask carries to a binding: `let y = x & 0xFFFF_FFFF` bounds `y`, so the
/// narrowing cast needs no guard. `2^32 + 5` keeps exactly the `5`.
#[test]
fn a_masked_value_narrows_without_a_guard() {
    let src = r#"pub fn low32(x: u64) -> u32
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  let y = x & 4294967295u64;
  y as u32
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 16, work <= 16, mem <= 8)
{
  println!("{}", low32(4294967301u64));
  0
}
"#;
    let p = scratch("narrow", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert_eq!(String::from_utf8_lossy(&o.stdout), "5\n0\n");
}

/// …and the fact is about the mask, not a blanket acceptance: the *same* cast on
/// an unmasked value is still refused, with the source named in the model.
#[test]
fn an_unmasked_value_still_needs_its_own_bound() {
    let src = r#"pub fn low32(x: u64) -> u32
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  let y = x;
  y as u32
}
"#;
    let p = scratch("unmasked", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let t = text(&o);
    assert!(t.contains("E2002/UNPROVABLE"), "{t}");
    assert!(t.contains("narrowing cast u64 -> u32"), "{t}");
}

/// A mask wider than the array is not a bound that fits: `x & 3` into a
/// two-element array must still be refused, which is what "the fact is `<= m`"
/// means rather than "any masked index is fine".
#[test]
fn a_mask_wider_than_the_array_is_still_refused() {
    let src = r#"pub fn pick(a: Arr[u64, 2], x: u64) -> u64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  a[x & 3u64]
}
"#;
    let p = scratch("wide", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let t = text(&o);
    assert!(t.contains("E2002/UNPROVABLE"), "{t}");
    assert!(t.contains("index into"), "{t}");
}
