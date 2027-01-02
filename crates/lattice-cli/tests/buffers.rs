//! Fixed-capacity buffers (SPEC §12.2 `StringBuf`/`ByteBuf`/`DynVec`; D-01.4).
//!
//! A buffer is one allocation whose first eight bytes hold the dynamic length;
//! the declared capacity is in the type, not in the object. Two consequences are
//! pinned here: `is_empty` is a header comparison, and `clear` is a header
//! write that leaves the allocation and the `own` binding alone — a method that
//! consumed the buffer would make the next statement on it `E3001`.
//!
//! A view of the inline bytes (`as_bytes`, `as_mut_bytes`) carries the stored
//! length, so `.len()` on it answers the header and not the allocation, and an
//! index into the view is proved against that same length — which is why the
//! fixtures below check `b.len()` first: the length is dynamic, so a proof has to
//! come from a condition the program states.
//!
//! Appending is one guarded store: `try_push` writes the byte at `#len` and the
//! new length into the header, or returns `Err((value, capacity))` without
//! touching either. A view is a value with an address *and* a live count, so
//! `as_bytes`/`as_mut_bytes`/`as_slice` answer `.len()` themselves and an index
//! into a view is an index into the data. A byte buffer's view is `&[u8]` and
//! not text — the kind rides in the type since D-01.5 — and what is still
//! missing, `DynVec::get`/`get_mut` (waiting for `*x`, D-79), is stated with its
//! reason in DEVIATIONS D-01.4.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-buffers-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // These fixtures are integration tests by construction: the `#[test]`
    // roots print to the real stdout so the two executors' bytes can be
    // compared. Under the default `strict` profile that sys instantiation
    // at a test root is refused (`E3005/UNPROVIDED`, TESTABILITY §2 rule 6),
    // so the scratch project declares `standard` — the announced choice.
    static MANIFEST: std::sync::Once = std::sync::Once::new();
    MANIFEST.call_once(|| {
        std::fs::write(
            dir.join("lat.toml"),
            "[package]\nname = \"buffers\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
    });
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

/// Both buffer kinds answer `len`, `is_empty` and `clear` from the header, and
/// neither call consumes the binding: the second line prints after a `clear`.
#[test]
fn a_buffer_answers_len_is_empty_and_clear_from_its_header() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut s: own StringBuf[16] = StringBuf::new();
  let mut b: own ByteBuf[8] = ByteBuf::new();
  println!("{} {}", s.len(), s.is_empty());
  println!("{} {}", b.len(), b.is_empty());
  s.clear();
  b.clear();
  println!("{} {}", s.is_empty(), b.is_empty());
  s.free();
  b.free();
  0
}
"#;
    let p = scratch("header", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "0 true\n0 true\ntrue true\n0\n");
}

/// The same program through `#[test] --backend both`: a header write is one
/// `Write` in both executors, so the verdicts must agree and nothing may
/// `DIVERGE`.
#[test]
fn the_buffer_header_agrees_between_the_executors() {
    let src = r#"#[test]
fn buffers_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[8] = ByteBuf::new();
  let started_empty = b.is_empty();
  b.clear();
  let cleared_empty = b.is_empty();
  let length: u64 = b.len();
  b.free();
  started_empty && cleared_empty && length == 0u64
}
"#;
    let p = scratch("both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// `try_push` stores the byte and grows the header, and a full buffer answers
/// `Err` instead: the fifth byte into a `ByteBuf[4]` is not stored, and the
/// length stays at four.
#[test]
fn try_push_appends_until_the_capacity_is_reached() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[4] = ByteBuf::new();
  let mut accepted: u64 = 0u64;
  let mut refused: u64 = 0u64;
  let mut i: u64 = 0u64;
  while i < 6u64 {
    match b.try_push(65u8) {
      Ok(_) => { accepted = accepted + 1u64; }
      Err(_) => { refused = refused + 1u64; }
    }
    i = i + 1u64;
  }
  println!("{} {} {}", accepted, refused, b.len());
  b.free();
  0
}
"#;
    let p = scratch("try_push", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "4 2 4\n0\n");
}

/// The same append loop through `#[test] --backend both`: the guard and the
/// header write must be the same two instructions in both executors.
#[test]
fn try_push_agrees_between_the_executors() {
    let src = r#"#[test]
fn try_push_agrees(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[2] = ByteBuf::new();
  let first = b.try_push(65u8);
  let second = b.try_push(66u8);
  let third = b.try_push(67u8);
  let length: u64 = b.len();
  let empty = b.is_empty();
  b.free();
  let full_twice = length == 2u64 && empty == false;
  full_twice && is_ok(first) && is_ok(second) && is_err(third)
}

fn is_ok[T, E](r: Result[T, E]) -> bool { match r { Ok(_) => true, Err(_) => false } }
fn is_err[T, E](r: Result[T, E]) -> bool { match r { Ok(_) => false, Err(_) => true } }
"#;
    let p = scratch("try_push_both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// `as_bytes` and `as_mut_bytes` are views of the bytes after the header, and
/// their length is the stored one: three bytes pushed, `view.len() == 3`.
#[test]
fn a_view_of_the_bytes_carries_the_stored_length() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[8] = ByteBuf::new();
  let mut i: u64 = 0u64;
  while i < 3u64 {
    match b.try_push(65u8) {
      Ok(_) => {}
      Err(_) => {}
    }
    i = i + 1u64;
  }
  let v = b.as_bytes();
  let w = b.as_mut_bytes();
  println!("{} {} {}", v.len(), w.len(), b.len());
  b.free();
  0
}
"#;
    let p = scratch("as_bytes", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "3 3 3\n0\n");
}

/// The view is the same block and the same read in both executors.
#[test]
fn a_view_of_the_bytes_agrees_between_the_executors() {
    let src = r#"#[test]
fn as_bytes_agrees(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[4] = ByteBuf::new();
  let pushed = b.try_push(7u8);
  let v = b.as_bytes();
  let tail = b.as_mut_bytes();
  let one: u64 = v.len();
  let same: u64 = tail.len();
  let header: u64 = b.len();
  b.free();
  one == 1u64 && same == 1u64 && header == 1u64
}
"#;
    let p = scratch("as_bytes_both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// §12.2 `get(&self, i) -> Option[&T]`: a checked form — the guard `i < #len`
/// is a branch, so a past-the-end index answers `None` instead of trapping, and
/// the payload reaches value positions with no dereference (the borrow of a
/// `Copy` scalar *is* the scalar, DEVIATIONS D-79).
#[test]
fn dynvec_get_is_a_checked_read() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut v: own DynVec[u64, 4] = DynVec::new();
  let a = v.try_push(7u64);
  let b = v.try_push(9u64);
  let first = match v.get(0u64) { Some(x) => x, None => 0u64 };
  let second = match v.get(1u64) { Some(x) => x + 1u64, None => 0u64 };
  let past = match v.get(2u64) { Some(x) => x, None => 42u64 };
  println!("{} {} {}", first, second, past);
  v.free();
  (first + second + past) as i64
}
"#;
    let p = scratch("dynvec_get", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "7 10 42\n59\n");
}

/// The same read through both executors: the element is loaded where it lives
/// (past the length header, one stride apart), so the answers must agree and
/// nothing may `DIVERGE`.
#[test]
fn dynvec_get_agrees_between_the_executors() {
    let src = r#"#[test]
fn get_agrees(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut v: own DynVec[u32, 3] = DynVec::new();
  let a = v.try_push(5u32);
  let b = v.try_push(6u32);
  let first = match v.get(0u64) { Some(x) => x, None => 0u32 };
  let past = match v.get(2u64) { Some(x) => x, None => 99u32 };
  v.free();
  first == 5u32 && past == 99u32
}
"#;
    let p = scratch("dynvec_get_both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// `get_mut` needs a writable place through the returned `&mut T`, which is the
/// place discipline D-82 still defers for an element: refused with that reason
/// instead of handing out a `&mut` nothing can write.
#[test]
fn get_mut_is_refused_with_its_reason() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut v: own DynVec[u64, 4] = DynVec::new();
  let a = v.try_push(7u64);
  let m = v.get_mut(0u64);
  v.free();
  0
}
"#;
    let p = scratch("dynvec_get_mut", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_ne!(o.status.code(), Some(0), "{text}");
    assert!(
        text.contains("E2001/TYPE_MISMATCH") && text.contains("D-82"),
        "{text}"
    );
}

/// §12.2 gives `get` to sequences, not to a fixed buffer's storage: a buffer is
/// read as a view, and the refusal says which view.
#[test]
fn a_buffers_get_is_refused_as_not_a_sequence() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let b: own ByteBuf[4] = ByteBuf::new();
  let g = b.get(0u64);
  b.free();
  0
}
"#;
    let p = scratch("bytebuf_get", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_ne!(o.status.code(), Some(0), "{text}");
    assert!(
        text.contains("E2001/TYPE_MISMATCH") && text.contains("DynVec[T, cap]"),
        "{text}"
    );
}

/// A byte buffer is not text: `as_str` on it is refused with the reason, rather
/// than answered with a view whose kind would be a lie. The length-carrying
/// view exists now (D-01.5); what is refused is calling bytes a string.
#[test]
fn a_byte_buffer_is_not_text() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let b: own ByteBuf[8] = ByteBuf::new();
  let v = b.as_str();
  b.free();
  0
}
"#;
    let p = scratch("as_str", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_ne!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("E2001") && text.contains("D-01.5"), "{text}");
}

/// Reading through a view: the index is proved against the length the buffer
/// states, and the byte read is the one that was pushed.
#[test]
fn an_index_into_a_view_reads_the_pushed_byte() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[4] = ByteBuf::new();
  let r = b.try_push(65u8);
  if b.len() >= 1u64 {
    let v = b.as_bytes();
    println!("{}", v[0u64]);
  } else {
    println!("full");
  }
  b.free();
  0
}
"#;
    let p = scratch("view_index", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "65\n0\n");
}

/// Writing through a view lands in the buffer, and the same program is the same
/// two instructions in both executors.
#[test]
fn a_store_through_a_view_is_visible_in_the_buffer() {
    let src = r#"#[test]
fn view_store(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[4] = ByteBuf::new();
  let r = b.try_push(65u8);
  let ok = if b.len() >= 1u64 {
    let w = b.as_mut_bytes();
    w[0u64] = 66u8;
    let v = b.as_bytes();
    let byte = v[0u64];
    println!("{}", byte);
    byte == 66u8
  } else {
    false
  };
  b.free();
  ok
}
"#;
    let p = scratch("view_store", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// `DynVec[T, cap]` appends elements of a scalar stride: the header counts them
/// and `is_empty` reads the same header.
#[test]
fn a_dynvec_appends_and_reports_its_length() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut d: own DynVec[u32, 4] = DynVec::new();
  let a = d.try_push(11u32);
  let b = d.try_push(22u32);
  let c = d.try_push(33u32);
  println!("{} {}", d.len(), d.is_empty());
  d.free();
  0
}
"#;
    let p = scratch("dynvec", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "3 false\n0\n");
}

/// The elements sit after the padded header and are addressed by the element
/// stride: `as_slice` reads them back through both executors.
#[test]
fn a_dynvec_slice_reads_the_elements() {
    let src = r#"#[test]
fn slice_read(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut d: own DynVec[u32, 4] = DynVec::new();
  let a = d.try_push(11u32);
  let b = d.try_push(22u32);
  let c = d.try_push(33u32);
  let ok = if d.len() >= 2u64 {
    let s = d.as_slice();
    println!("{} {} {}", s[0u64], s[1u64], s.len());
    s[0u64] == 11u32 && s[1u64] == 22u32
  } else {
    false
  };
  d.free();
  ok
}
"#;
    let p = scratch("dynvec_slice", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// A `DynVec` of a struct is refused with the reason: lowering computes a stride
/// for scalars, and a struct's layout is its own deviation.
#[test]
fn a_dynvec_of_a_struct_is_refused_with_its_reason() {
    let src = r#"#[repr("C")]
pub struct Cell { n: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut d: own DynVec[Cell, 4] = DynVec::new();
  d.free();
  0
}
"#;
    let p = scratch("dynvec_struct", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_ne!(o.status.code(), Some(0), "{text}");
    assert!(
        text.contains("BUFFER_CAPACITY") && text.contains("D-01.4"),
        "{text}"
    );
}

/// `StringBuf::from_str` copies the text into a fixed capacity: the accepted
/// case reports the copied length, and a text that does not fit answers the
/// capacity instead of truncating.
#[test]
fn from_str_fills_the_buffer_or_reports_the_capacity() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let fits: Result[own StringBuf[8], u64] = StringBuf::from_str("hi");
  match fits {
    Ok(s) => { println!("ok {}", s.len()); s.free(); }
    Err(n) => { println!("full {}", n); }
  }
  let overflows: Result[own StringBuf[2], u64] = StringBuf::from_str("hello");
  match overflows {
    Ok(s) => { println!("ok {}", s.len()); s.free(); }
    Err(n) => { println!("full {}", n); }
  }
  0
}
"#;
    let p = scratch("from_str", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "ok 2\nfull 2\n0\n");
}

/// The copy and the refusal are the same in both executors.
#[test]
fn from_str_agrees_between_the_executors() {
    let src = r#"#[test]
fn from_str_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let fits: Result[own StringBuf[8], u64] = StringBuf::from_str("hey");
  let overflow: Result[own StringBuf[1], u64] = StringBuf::from_str("hey");
  let copied = match fits {
    Ok(s) => { let n: u64 = s.len(); println!("{}", n); s.free(); n }
    Err(n) => { println!("full {}", n); 0u64 }
  };
  let refused = match overflow {
    Ok(s) => { s.free(); 0u64 }
    Err(n) => { n }
  };
  copied == 3u64 && refused == 1u64
}
"#;
    let p = scratch("from_str_both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// §12.2 `Display` for a buffer is its contents, read with the stored length:
/// two pushed bytes print as `AB`, and `from_str`'s copied text prints whole —
/// which is also the first observation of those bytes.
#[test]
fn a_buffer_prints_as_its_contents() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut t: own ByteBuf[4] = ByteBuf::new();
  let a = t.try_push(65u8);
  let b = t.try_push(66u8);
  println!("[{}]", &t);
  t.free();
  let text: Result[own StringBuf[8], u64] = StringBuf::from_str("hi there");
  match text {
    Ok(s) => { println!("[{}]", &s); s.free(); }
    Err(n) => { println!("full {}", n); }
  }
  0
}
"#;
    let p = scratch("display", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "[AB]\n[hi there]\n0\n");
}

/// The same contents print identically through both executors.
#[test]
fn display_of_a_buffer_agrees_between_the_executors() {
    let src = r#"#[test]
fn display_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut t: own ByteBuf[4] = ByteBuf::new();
  let a = t.try_push(65u8);
  let b = t.try_push(66u8);
  println!("[{}]", &t);
  t.free();
  true
}
"#;
    let p = scratch("display_both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// `{:?}` on a buffer is refused with its reason instead of inventing quoting.
#[test]
fn debug_of_a_buffer_is_refused() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut t: own ByteBuf[4] = ByteBuf::new();
  println!("[{:?}]", &t);
  t.free();
  0
}
"#;
    let p = scratch("debug_buf", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_ne!(o.status.code(), Some(0), "{text}");
    assert!(
        text.contains("FMT_SPEC") && text.contains("D-01.4"),
        "{text}"
    );
}

/// An index into a view is an index into the *data*, whatever its offset: the
/// second byte written through `as_mut_bytes` lands one byte after the first,
/// not on the header. With the old index bias this case pinned the bias; now it
/// pins the address.
#[test]
fn a_view_index_is_an_index_into_the_data() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut b: own ByteBuf[4] = ByteBuf::new();
  let a = b.try_push(65u8);
  let c = b.try_push(66u8);
  if b.len() >= 2u64 {
    let w = b.as_mut_bytes();
    w[1u64] = 90u8;
    let v = b.as_bytes();
    println!("[{}] {} {}", &b, v[0u64], v[1u64]);
  } else {
    println!("short");
  }
  b.free();
  0
}
"#;
    let p = scratch("view_index_two", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "[AZ] 65 90\n0\n");
}

/// A slice view of a fixed-capacity buffer reads the inline bytes past
/// the length header, not the header word itself (D-123): `&b[0u64..n]`
/// over `[65, 66, 67]` reads `[65, 66, ...]`. Before the fix the view
/// started at the header, so both executors answered the length byte
/// (`3, 0, ...`) — the same answer `as_bytes` never gave. All three
/// buffer kinds, both executors.
#[test]
fn slice_views_read_buffer_data_not_the_header() {
    let src = r#"#[test]
fn buffer_slices_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 100000, work <= 100000, mem <= 10000)
{
  let mut b: own ByteBuf[8] = ByteBuf::new();
  match b.try_push(65u8) { Ok(_) => {} Err(_) => {} }
  match b.try_push(66u8) { Ok(_) => {} Err(_) => {} }
  match b.try_push(67u8) { Ok(_) => {} Err(_) => {} }
  let nb: u64 = b.len();
  let bs = &b[0u64..nb];
  let bb0: u8 = if bs.len() > 0u64 { bs[0u64] } else { 0u8 };
  let bb1: u8 = if bs.len() > 1u64 { bs[1u64] } else { 0u8 };
  let bl: u64 = bs.len();
  b.free();
  let mut d: own DynVec[u8, 8] = DynVec::new();
  match d.try_push(65u8) { Ok(_) => {} Err(_) => {} }
  match d.try_push(66u8) { Ok(_) => {} Err(_) => {} }
  match d.try_push(67u8) { Ok(_) => {} Err(_) => {} }
  let nd: u64 = d.len();
  let ds = &d[0u64..nd];
  let db0: u8 = if ds.len() > 0u64 { ds[0u64] } else { 0u8 };
  let db1: u8 = if ds.len() > 1u64 { ds[1u64] } else { 0u8 };
  let dl: u64 = ds.len();
  d.free();
  let made: Result[own StringBuf[8], u64] = StringBuf::from_str("ABC");
  let sb: (u8, u8, u64) = match made {
    Ok(b) => {
      let nn: u64 = b.len();
      let ss = &b[0u64..nn];
      let x0: u8 = if ss.len() > 0u64 { ss[0u64] } else { 0u8 };
      let x1: u8 = if ss.len() > 1u64 { ss[1u64] } else { 0u8 };
      let xl: u64 = ss.len();
      b.free();
      (x0, x1, xl)
    }
    Err(_) => (0u8, 0u8, 0u64),
  };
  bb0 == 65u8 && bb1 == 66u8 && bl == 3u64 && db0 == 65u8 && db1 == 66u8
    && dl == 3u64 && sb.0 == 65u8 && sb.1 == 66u8 && sb.2 == 3u64
}
"#;
    let p = scratch("slice-both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}
