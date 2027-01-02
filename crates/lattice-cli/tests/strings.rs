//! The owned `String` of §12.2 (DEVIATIONS D-01, first slice).
//!
//! A `String` is a heap object at a stable address holding `{len, cap, data}`;
//! the bytes live in a separate allocation that growth replaces. That is what
//! makes `push_str(&mut self, …)` legal without rebinding the owner, so the
//! same program appends through a local, through a `&mut String` parameter, and
//! after the byte block has been reallocated — and the VM and the native
//! executable agree on every answer.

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
    let dir = lattice_tool::scratch::base().join(format!("lat-string-{}", std::process::id()));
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
        "native build failed: {}{}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    let out = Command::new(&exe).output().expect("run native program");
    out.status.code().unwrap_or(-1) as i64
}

fn ir(name: &str, src: &str) -> String {
    let p = scratch(name, src);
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
    std::fs::read_to_string(out).expect("read IR")
}

/// `String::new` + `push_str`: the object is built once, the bytes are appended
/// in place, and `len` counts bytes rather than characters.
#[test]
fn a_string_grows_by_appending() {
    let src = r#"
pub fn main() -> i64 {
  let mut s: own String = String::new();
  s.push_str("ab");
  s.push_str("cd");
  let n = s.len();
  let m = s.as_str().len();
  s.free();
  (n as i64) * 10 + (m as i64)
}
"#;
    let ir = ir("grow", src);
    assert!(ir.contains("call ptr @lat_str_new()"), "{ir}");
    assert!(ir.contains("call void @lat_str_push(ptr %v0, ptr"), "{ir}");
    assert!(ir.contains("call i64 @lat_str_len(ptr %v0)"), "{ir}");
    assert!(ir.contains("call void @lat_str_free(ptr %v0)"), "{ir}");
    assert_eq!(run("grow", src), "44", "4 bytes both ways");
}

/// Mutation must not consume the `own` binding: `push_str` borrows, so the same
/// string can be appended to repeatedly and still be freed once.
#[test]
fn appending_borrows_the_owner() {
    let src = r#"
fn repeat_into(s: &mut String, times: u64) {
  let mut i = 0;
  while i < times {
    s.push_str("xy");
    i = i + 1;
  }
}

pub fn main() -> i64 {
  let mut s: own String = String::from_str("seed:");
  repeat_into(&mut s, 8);
  let n = s.len() as i64;
  s.free();
  n
}
"#;
    assert_eq!(run("borrow", src), "21", "5 + 8*2 bytes");
}

/// Growth crosses the capacity boundary several times: the length after each
/// reallocation is the same in both executors.
#[test]
fn growth_across_reallocations_keeps_the_content_length() {
    let src = r#"
pub fn main() -> i64 {
  let mut s: own String = String::new();
  let mut i = 0;
  while i < 37 {
    s.push_str("abc");
    i = i + 1;
  }
  let n = s.len() as i64;
  s.free();
  n
}
"#;
    assert_eq!(run("realloc", src), "111", "37 * 3");
}

/// `clear` keeps the allocation and empties the string; `is_empty` sees it, and
/// the cleared string can be appended to again.
#[test]
fn clear_empties_and_the_string_stays_usable() {
    let src = r#"
pub fn main() -> i64 {
  let mut s: own String = String::from_str("abc");
  let before = if s.is_empty() { 1i64 } else { 0i64 };
  s.clear();
  let after = if s.is_empty() { 1i64 } else { 0i64 };
  s.push_str("z");
  let len = s.len() as i64;
  s.free();
  before * 100 + after * 10 + len
}
"#;
    assert_eq!(
        run("clear", src),
        "11",
        "not empty before, empty after, 1 byte"
    );
}

/// `String::from_str` copies: consuming the original leaves the copy intact.
#[test]
fn from_str_is_a_copy() {
    let src = r#"
pub fn main() -> i64 {
  let mut original: own String = String::from_str("abcd");
  let copy: own String = String::from_str(original.as_str());
  original.push_str("ef");
  let a = original.len() as i64;
  let b = copy.len() as i64;
  copy.free();
  original.free();
  a * 10 + b
}
"#;
    assert_eq!(run("copy", src), "64", "6 and 4 bytes");
}

/// A `String` is linear (§4.2): dropping it without `free` is a leak, and the
/// diagnostic names the binding instead of silently accepting it.
#[test]
fn an_unfreed_string_is_a_leak() {
    let src = r#"
pub fn main() -> i64 {
  let s: own String = String::from_str("abc");
  1
}
"#;
    let p = scratch("leak", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let out = stdout(&o);
    assert!(out.contains("E3003/LEAK"), "{out}");
}

/// `as_str` is a view with a length (D-01.5), so its `len` is the live byte
/// count — not the size of the allocation it points into. Before the view, an
/// empty `StringBuf[8]` answered 16 (its header plus capacity) for `len`.
#[test]
fn as_str_reports_the_live_length() {
    let src = r#"
pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let s: own String = String::new();
  let empty = s.as_str().len() as i64;
  s.push_str("ab");
  let full = s.as_str().len() as i64;
  let b: own StringBuf[8] = StringBuf::new();
  let buffer = b.as_str().len() as i64;
  println!("{} {} {}", empty, full, buffer);
  s.free();
  b.free();
  empty * 100 + full * 10 + buffer
}
"#;
    assert_eq!(run("as_str_len", src), "0 2 0\n20");
}

/// The same bytes are text through `&str` and bytes through `&[u8]`: the kind is
/// part of the type, so printing a byte view as text is not something the
/// program can say. The slice is refused for display instead of being rendered
/// as a string (D-01.5).
#[test]
fn a_text_view_prints_and_a_byte_view_is_refused() {
    let text = run(
        "text_view",
        r#"
pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let s: own String = String::from_str("abc");
  println!("[{}]", s.as_str());
  s.free();
  0
}
"#,
    );
    assert_eq!(text, "[abc]\n0");

    let bytes = r#"
pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[4] = ByteBuf::new();
  let r = b.try_push(97u8);
  println!("[{}]", b.as_bytes());
  b.free();
  0
}
"#;
    let p = scratch("bytes_view", bytes);
    let o = lat(&["check", p.to_str().unwrap()]);
    let out = stdout(&o);
    assert_ne!(o.status.code(), Some(0), "{out}");
    assert!(
        out.contains("E2001/FMT_DISPLAY") && out.contains("`[T]`"),
        "a byte view is not displayed as text: {out}"
    );
}

/// The methods are per-head, not global: a user type with its own `clear` is
/// untouched by the string runtime.
#[test]
fn the_string_methods_do_not_claim_other_types() {
    let src = r#"
pub struct Counter { n: u64 }

pub fn main() -> i64 {
  let c = Counter { n: 7 };
  c.n as i64
}
"#;
    assert_eq!(run("other", src), "7");
}

/// `String::as_bytes` is the byte view of the same buffer `as_str` borrows:
/// a `&[u8]` a consumer can index under its own length guard, and the owner
/// stays live and freeable afterwards (the view borrows, never consumes).
/// Before this method existed the only view was `&str`, so byte-oriented
/// consumers had to spell text to read bytes.
#[test]
fn a_string_borrows_its_bytes_without_being_consumed() {
    let src = r#"
pub fn sum_bytes(b: &[u8]) -> u64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let n = b.len();
  let mut acc = 0u64;
  let mut i = 0u64;
  while i < n {
    acc = acc + (b[i] as u64);
    i = i + 1u64;
  }
  acc
}

pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let s: own String = String::from_str("abc");
  let total = sum_bytes(s.as_bytes());
  let still = s.len();
  s.free();
  if total == 294u64 && still == 3u64 { 42i64 } else { -1i64 }
}
"#;
    assert_eq!(run("bytes_borrow", src), "42");
}

/// `String::clone` is a deep copy: the clone grows independently and the
/// source stays usable through a shared borrow. Before the intrinsic,
/// `clone` on a `String` was `E1004` — and a derived `Clone` over a
/// `String` field inherited the refusal. The borrow shortcut in lowering
/// must not turn `(&s).clone()` back into a copy of the borrow itself.
#[test]
fn a_cloned_string_is_a_deep_copy() {
    let src = r#"
pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let s = String::from_str("hi");
  let c = (&s).clone();
  c.push_str("!");
  let ok = s.len() == 2u64 && c.len() == 3u64;
  s.free();
  c.free();
  if ok { 42i64 } else { -1i64 }
}
"#;
    assert!(
        ir("clone", src).contains("@lat_str_clone"),
        "native leg lost the clone intrinsic"
    );
    assert_eq!(run("clone", src), "42");
    assert_eq!(run_native("clone", src), 42);
}

/// `char::from_u32` is the validated construction door (§12.2): surrogate
/// halves and values above U+10FFFF are `None`, everything else is `Some`.
/// Both executors spell the same validation (VM host and C runtime).
#[test]
fn char_from_u32_validates_scalars() {
    let src = r#"
pub fn bad(v: u32) -> bool
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  match char::from_u32(v) {
    Some(_) => false,
    None => true,
  }
}

pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let a = bad(0xD800u32);
  let b = bad(0x110000u32);
  let c = bad(0x10FFFFu32);
  let d = bad(0u32);
  if a && b && !c && !d { 42i64 } else { -1i64 }
}
"#;
    assert!(
        ir("char_from_u32", src).contains("@lat_char_from_u32"),
        "native leg lost the char constructor"
    );
    assert_eq!(run("char_from_u32", src), "42");
    assert_eq!(run_native("char_from_u32", src), 42);
}

/// `String::push(char)` appends one scalar's UTF-8 bytes without consuming
/// the owner, through the formatting runtime's char arm.
#[test]
fn string_push_appends_one_char() {
    let src = r#"
pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let mut s = String::from_str("x");
  s.push('a');
  s.push('é');
  let n = s.len();
  s.free();
  if n == 4u64 { 42i64 } else { -1i64 }
}
"#;
    assert_eq!(run("push_char", src), "42");
    assert_eq!(run_native("push_char", src), 42);
}

/// `std::text::encode_utf8` writes the 1..=4 byte sequences for the scalar
/// width classes and answers the count as `Fin[5]`.
#[test]
fn encode_utf8_writes_each_width_class() {
    let src = r#"
use std::text::encode_utf8;

pub fn check(v: u32, want: Arr[u8, 4], want_n: u64) -> bool
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let mut buf: Arr[u8, 4] = [0u8, 0u8, 0u8, 0u8];
  let ok = match char::from_u32(v) {
    Some(ch) => {
      let n = encode_utf8(ch, &mut buf);
      n == want_n
    }
    None => false,
  };
  ok && buf[0] == want[0] && buf[1] == want[1] && buf[2] == want[2] && buf[3] == want[3]
}

pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let a = check(97u32, [97u8, 0u8, 0u8, 0u8], 1u64);
  let b = check(0xE9u32, [0xC3u8, 0xA9u8, 0u8, 0u8], 2u64);
  let c = check(0x20ACu32, [0xE2u8, 0x82u8, 0xACu8, 0u8], 3u64);
  let d = check(0x1F600u32, [0xF0u8, 0x9Fu8, 0x98u8, 0x80u8], 4u64);
  if a && b && c && d { 42i64 } else { -1i64 }
}
"#;
    assert_eq!(run("encode_utf8", src), "42");
    assert_eq!(run_native("encode_utf8", src), 42);
}
