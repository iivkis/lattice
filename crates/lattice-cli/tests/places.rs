//! Places and compound assignment (SPEC §3.1 `Place`/`AssignOp`, §3.4; G-06).
//!
//! §3.1 gives a statement the form `Place AssignOp Expr ";"` with
//! `Place ::= IDENT ("." IDENT | "[" Expr "]")*` and the six operators `=`,
//! `+=`, `-=`, `*=`, `/=`, `%=`. The implementation knew only `IDENT "=" Expr`:
//! every other form died in the parser with `E1002 expected an expression,
//! found '='`, so a `&mut self` method could not update its receiver through a
//! field (DEVIATIONS D-79).
//!
//! What a store does is fixed by §3.4: the value is evaluated, the root must be
//! `mut` (`E2007`), the index obligations of `p[i]` are the same as a read's
//! (§3.3), and replacing a live `own` value is `E3003/LEAK`. The place's own
//! subexpressions are evaluated **once**, which is why a compound operator is
//! not a textual copy of `p = p op e`: the index is evaluated by the place walk
//! and the same operand is handed to the arithmetic and to the store.
//!
//! A store through a *borrow* is legal exactly when both executors have the
//! owner's storage to write into: `&mut Arr`, `&mut String`, `&mut Vec`,
//! `&mut StringBuf`/`ByteBuf`, `&mut Bytes` and `&mut [T]` erase to a handle
//! (`LirTy::Ptr`), so the VM and the native backend write through the same
//! thing and the update reaches the owner. A `&mut` of a *value* aggregate (a
//! struct or an enum, carried as `Value::Agg` in the VM) still has no address on
//! the VM side, so it stays `E2007/THROUGH_BORROW` — the remainder of D-79,
//! pinned here so it cannot drift silently.

use std::path::{Path, PathBuf};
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

/// Scratch under `target/tmp` rather than `/tmp`: these tests build native
/// binaries (tens of megabytes per run), and a `cargo test` loop that leaves them
/// in `/tmp` filled a 21 GB sandbox with 126 directories and 7 GB of artifacts.
/// `CARGO_TARGET_TMPDIR` is per test binary and disappears with `cargo clean`.
fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lat-places");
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
            "[package]\nname = \"places\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
    });
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

/// The program's own output (everything before `lat run`'s entry-result line).
fn run_vm(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    let text = stdout(&o);
    let body = text.strip_suffix('\n').unwrap_or(&text);
    match body.rsplit_once('\n') {
        Some((printed, _result)) => format!("{printed}\n"),
        None => String::new(),
    }
}

fn run_native(name: &str, src: &str) -> (String, i64) {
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
        stderr(&o)
    );
    let out = Command::new(&exe).output().expect("run native program");
    (
        String::from_utf8_lossy(&out.stdout).to_string(),
        out.status.code().unwrap_or(-1) as i64,
    )
}

/// A view is the pointer it views, so it can be handed to a callee — and the
/// callee's `requires` on the view's length is provable, because a cut with
/// constant bounds has a length both executors agree on (D-82).
#[test]
fn a_slice_view_can_be_passed_where_a_slice_is_required() {
    let src = r#"#[repr("C")]
pub struct Cell { n: u64 }

pub fn total(xs: &[Cell]) -> u64
  requires xs.len() >= 2u64
  eff() cost(time <= 32, work <= 32, mem <= 32)
{
  xs[0].n + xs[1].n
}

/// The empty view is the boundary of the same rule: `lo == hi` is a length of
/// zero, which is a fact and not a trap.
pub fn empty(xs: &[Cell]) -> u64
  requires xs.len() >= 0u64
  eff() cost(time <= 8, work <= 8, mem <= 8)
{
  0u64
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let xs: Arr[Cell, 2] = [Cell { n: 4u64 }, Cell { n: 5u64 }];
  let t = total(&xs[0u64..2u64]);
  let e = empty(&xs[1u64..1u64]);
  println!("{} {}", t, e);
  0
}
"#;
    vm_and_native("slice_view_call", src, "9 0\n");
}

/// A view bound to a name knows its own length, so indexing into it is proved
/// the same way indexing into the array it views is (D-82).
#[test]
fn a_bound_slice_view_knows_its_length() {
    let src = r#"#[repr("C")]
pub struct Cell { n: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let xs: Arr[Cell, 2] = [Cell { n: 4u64 }, Cell { n: 5u64 }];
  let sub = &xs[0u64..1u64];
  let t = sub[0u64].n;
  println!("{}", t);
  0
}
"#;
    vm_and_native("slice_view_binding", src, "4\n");
}

/// A view whose upper bound is a parameter has that bound as its length, so the
/// callee's `requires` is provable exactly when the caller's own contract says
/// the range fits — and refused when it does not (D-82).
#[test]
fn a_slice_view_with_a_variable_bound_needs_its_range_required() {
    let guarded = r#"#[repr("C")]
pub struct Cell { n: u64 }

pub fn total(xs: &[Cell]) -> u64
  requires xs.len() >= 2u64
  eff() cost(time <= 32, work <= 32, mem <= 32)
{
  xs[0].n + xs[1].n
}

pub fn take(xs: &[Cell], n: u64) -> u64
  requires n >= 2u64 && n <= xs.len()
  eff() cost(time <= 32, work <= 32, mem <= 32)
{
  total(&xs[0u64..n])
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let xs: Arr[Cell, 2] = [Cell { n: 4u64 }, Cell { n: 5u64 }];
  let t = take(&xs[0u64..2u64], 2u64);
  println!("{}", t);
  0
}
"#;
    vm_and_native("slice_view_bound", guarded, "9\n");
    // The same program without the range in the contract must be refused: a
    // length that was never required is not a length that is known.
    let unguarded = guarded.replace(
        "  requires n >= 2u64 && n <= xs.len()\n",
        "  requires n >= 2u64\n",
    );
    let (code, text) = check("slice_view_bound_bad", &unguarded);
    assert_ne!(code, 0, "an unrequired range must be refused: {text}");
    assert!(
        text.contains("E2002") && text.contains("slice bounds within the array"),
        "{text}"
    );
}

/// A view's runtime length is the range it was built from, not the allocation
/// behind it: `&xs[0..2].len()` is 2 even though the array holds four bytes.
/// Before this, `len` read the whole block and answered 4 — the ghost said 2, so
/// the two disagreed without either executor noticing (D-01.4, D-82).
#[test]
fn a_view_length_is_the_range_it_was_built_from() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 32, work <= 32, mem <= 32)
{
  let xs: Arr[u8, 4] = [1u8, 2u8, 3u8, 4u8];
  let v = &xs[0u64..2u64];
  println!("{} {}", v.len(), xs.len());
  0
}
"#;
    vm_and_native("slice_view_len", src, "2 4\n");
}

/// A view whose range is not in the function that reads its length has no
/// length to read: the ABI carries a pointer, not a pointer and a length. That
/// is refused rather than answered with the allocation's size.
/// A view is a value with an address *and* a live count, so a callee can ask
/// it how long it is. A bare address could not answer: it would read the
/// allocation behind the view, which is longer than the view (D-01.4).
#[test]
fn a_view_carries_its_length_across_a_call() {
    let src = r#"fn take(xs: &[u8]) -> u64 { xs.len() }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 128, work <= 128, mem <= 64)
{
  let xs: Arr[u8, 4] = [1u8, 2u8, 3u8, 4u8];
  println!("{} {}", take(&xs[0u64..2u64]), take(&xs[1u64..4u64]));
  0
}
"#;
    vm_and_native("slice_view_len_call", src, "2 3\n");
}

/// A view of a view is the same rule applied twice: the inner view is the base,
/// so the outer one starts where *it* starts and counts its own elements. A
/// representation that kept a length beside the address could not say this.
#[test]
fn a_view_of_a_view_keeps_its_own_count() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 128, work <= 128, mem <= 64)
{
  let xs: Arr[u8, 4] = [1u8, 2u8, 3u8, 4u8];
  let v = &xs[1u64..4u64];
  let w = &v[1u64..3u64];
  println!("{} {} {}", v.len(), w.len(), w[0u64]);
  0
}
"#;
    vm_and_native("slice_view_of_view", src, "3 2 3\n");
}

/// A view's length is `hi - lo` **because** the range has to be valid, so an
/// inverted range must not reach either executor — that refusal is what makes
/// the equality sound instead of merely convenient (D-82).
#[test]
fn an_inverted_slice_range_is_rejected() {
    let src = r#"#[repr("C")]
pub struct Cell { n: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let xs: Arr[Cell, 2] = [Cell { n: 4u64 }, Cell { n: 5u64 }];
  let v = &xs[2u64..1u64];
  0
}
"#;
    let (code, text) = check("inverted_slice", src);
    assert_ne!(code, 0, "an inverted range must be refused: {text}");
    assert!(
        text.contains("E2002") && text.contains("slice start <= slice end"),
        "{text}"
    );
}

/// A view starts where its range starts. Dropping the start made every read
/// through `&xs[1..3]` land on `xs[0]` — in both executors at once, which is why
/// only a fixture with a non-zero start can see it (D-82).
#[test]
fn a_slice_view_starts_where_its_range_starts() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 32, work <= 32, mem <= 32)
{
  let xs: Arr[u8, 4] = [1u8, 2u8, 3u8, 4u8];
  let v = &xs[1u64..3u64];
  println!("{} {}", v[0u64], v[1u64]);
  0
}
"#;
    vm_and_native("slice_start", src, "2 3\n");
}

/// The address step is the element size, not one byte: a `u16` view must land on
/// the second half of the array, and the last element must still be readable.
#[test]
fn a_slice_view_scales_by_the_element_size() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 32, work <= 32, mem <= 32)
{
  let xs: Arr[u16, 4] = [10u16, 20u16, 30u16, 40u16];
  let v = &xs[2u64..4u64];
  println!("{} {}", v[0u64], v[1u64]);
  0
}
"#;
    vm_and_native("slice_stride", src, "30 40\n");
}

/// A shifted view is a real place: a store through it lands on the element the
/// range names, and the neighbours are untouched.
#[test]
fn a_store_through_a_shifted_view_lands_on_its_first_element() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 32, work <= 32, mem <= 32)
{
  let mut xs: Arr[u8, 4] = [1u8, 2u8, 3u8, 4u8];
  let v = &mut xs[1u64..3u64];
  v[0u64] = 9u8;
  println!("{} {} {} {}", xs[0u64], xs[1u64], xs[2u64], xs[3u64]);
  0
}
"#;
    vm_and_native("slice_store", src, "1 9 3 4\n");
}

/// Both executors must print the same bytes, and the refusal rule for the same
/// source must be the same too — one runtime is a bug report, not a proof.
fn vm_and_native(name: &str, src: &str, expected: &str) {
    let vm = run_vm(name, src);
    assert_eq!(vm, expected, "vm: {vm}");
    let (native, code) = run_native(name, src);
    assert_eq!(native, vm, "vm and native must print the same bytes");
    assert_eq!(code, 0);
}

fn check(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    (
        o.status.code().unwrap_or(-1),
        format!("{}{}", stdout(&o), stderr(&o)),
    )
}

/// `p.f = e` and `p.f op= e` update the value the caller reads afterwards.
#[test]
fn a_field_store_updates_the_value() {
    let src = r#"pub struct Counter { total: u64, hits: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut c = Counter { total: 0u64, hits: 0u64 };
  c.total = 10u64;
  c.total += 5u64;
  c.hits += 1u64;
  println!("{} {}", c.total, c.hits);
  0
}
"#;
    vm_and_native("field_store", src, "15 1\n");
}

/// All five compound operators, on a field and on an array element, with the
/// arithmetic obligations of the corresponding binary operator.
#[test]
fn every_compound_operator_works() {
    let src = r#"pub struct Acc { value: u64, rest: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 256)
{
  let mut a = Acc { value: 100u64, rest: 17u64 };
  a.value += 3u64;
  a.value -= 1u64;
  a.value *= 2u64;
  a.value /= 5u64;
  a.rest %= 5u64;
  let mut m = Arr::from_static("abcd");
  m[0] += 1u8;
  println!("{} {} {} {}", a.value, a.rest, m[0], m[3]);
  0
}
"#;
    vm_and_native("compound_ops", src, "40 2 98 100\n");
}

/// A chain: a field of a struct that is itself a struct, and a field that holds
/// a fixed array.
#[test]
fn a_chain_of_projections_is_a_place() {
    let nested = r#"pub struct Inner { n: u64 }

pub struct Outer { inner: Inner, k: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 128, work <= 128, mem <= 256)
{
  let mut o = Outer { inner: Inner { n: 7 }, k: 1 };
  o.inner.n = 9u64;
  o.inner.n += 2u64;
  o.k *= 3u64;
  o.k -= 1u64;
  println!("{} {}", o.inner.n, o.k);
  0
}
"#;
    vm_and_native("nested_place", nested, "11 2\n");

    let through_array = r#"pub struct Pack { bytes: Arr[u8, 4], tag: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 512)
{
  let mut p = Pack { bytes: Arr::from_static("abcd"), tag: 1u64 };
  p.bytes[0] = 90u8;
  p.bytes[3] += 2u8;
  p.tag += 4u64;
  println!("{} {} {}", p.bytes[0], p.bytes[3], p.tag);
  0
}
"#;
    vm_and_native("field_index_place", through_array, "90 102 5\n");
}

/// `p[i] = e` carries the §3.3 index obligations: an unguarded index is the
/// same `E2002/UNPROVABLE` a read of `p[i]` gets, and `requires i < 4`
/// discharges it.
#[test]
fn an_index_store_carries_the_index_obligations() {
    let unguarded = r#"pub fn set(i: u64) -> u64
  eff() cost(time <= 32, work <= 32, mem <= 64)
{
  let mut a = Arr::from_static("abcd");
  a[i] = 1u8;
  a[0] as u64
}

pub fn main() -> i64 { 0 }
"#;
    let (code, out) = check("index_store_unguarded", unguarded);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E2002/UNPROVABLE"), "{out}");
    assert!(out.contains("index into a"), "{out}");

    let guarded = r#"pub fn set(i: u64) -> u64
  requires i < 4
  eff() cost(time <= 32, work <= 32, mem <= 64)
{
  let mut a = Arr::from_static("abcd");
  a[i] = 1u8;
  a[i] as u64
}

pub fn main() -> i64 { 0 }
"#;
    let (code, out) = check("index_store_guarded", guarded);
    assert_eq!(code, 0, "{out}");
}

/// §3.4: the root of a place must be `mut`. The refusal names the rule, not the
/// parser, and it is the same for a field and an element.
#[test]
fn a_non_mut_root_is_rejected() {
    let src = r#"pub struct Counter { total: u64 }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let c = Counter { total: 0u64 };
  c.total = 10u64;
  println!("{}", c.total);
  0
}
"#;
    let (code, out) = check("immutable_root", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E2007/IMMUTABLE_PLACE"), "{out}");
    assert!(out.contains('c'), "{out}");

    let array = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let a = Arr::from_static("abcd");
  a[0] = 1u8;
  println!("{}", a[0]);
  0
}
"#;
    let (code, out) = check("immutable_array_root", array);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E2007/IMMUTABLE_PLACE"), "{out}");
}

/// Replacing a live `own` value in a field is a leak, not a silently dropped
/// allocation (§3.4). Copy values may be overwritten freely — that is the case
/// the tests above cover.
#[test]
fn replacing_a_live_own_field_is_a_leak() {
    let src = r#"pub struct Holder { text: own String }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 128)
{
  let mut h = Holder { text: String::new() };
  h.text = String::new();
  println!("{}", h.text.len());
  h.text.free();
  0
}
"#;
    let (code, out) = check("own_replace", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E3003/LEAK"), "{out}");
    assert!(out.contains("h.text"), "{out}");
}

/// A `&mut` of a *value* aggregate reaches the owner too: the VM carries the
/// struct in the callee's frame, so the exit terminator names the final value
/// and the caller writes it back into its operand. Native writes through the
/// pointer, so `--backend both` is what makes the claim testable.
#[test]
fn a_store_through_a_value_aggregate_borrow_reaches_the_owner() {
    let src = r#"pub struct Sink { total: u64 }

impl Sink {
  fn bump(&mut self) -> u64
    eff() cost(time <= 16, work <= 16, mem <= 16)
  {
    self.total += 1u64;
    self.total
  }
}

pub fn add(s: &mut Sink, by: u64) -> u64
  eff() cost(time <= 16, work <= 16, mem <= 16)
{
  s.total += by;
  s.total
}

#[test]
fn writes_are_visible(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut s = Sink { total: 0u64 };
  s.bump();
  s.bump();
  add(&mut s, 5u64);
  println!("{}", s.total);
  s.total == 7u64
}
"#;
    let p = scratch("aggregate_borrow", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// A shared borrow has no permission to write at all: the diagnostic says to
/// take the parameter as `&mut`, not to restructure the program.
#[test]
fn a_store_through_a_shared_borrow_is_refused() {
    // take the parameter as `&mut`, not to restructure the program.
    let shared = r#"pub struct Sink { total: u64 }
pub fn read(s: &Sink) -> u64
  eff() cost(time <= 16, work <= 16, mem <= 16)
{
  s.total = 1u64;
  s.total
}
pub fn main() -> i64 { 0 }
"#;
    let (code, out) = check("shared_borrow_store", shared);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E2007/THROUGH_BORROW"), "{out}");
    assert!(out.contains("is a shared borrow"), "{out}");
}

/// A `&mut` of a *projection* (`&mut h.inner`) is refused rather than
/// silently diverging: the field is a copy in the callee's frame, while native
/// writes through a pointer into the caller's struct. Measured before the
/// refusal existed: VM printed `0`, native printed `1`. The diagnostic names
/// the type and the two ways out, so the refusal is pinned here.
#[test]
fn a_store_through_a_field_borrow_is_refused() {
    let src = r#"pub struct Inner { n: u64 }
pub struct Holder { inner: Inner, tag: u64 }

pub fn bump(i: &mut Inner) -> u64
  eff() cost(time <= 16, work <= 16, mem <= 16)
{
  i.n += 1u64;
  i.n
}

#[test]
fn a_projection_borrow(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut h = Holder { inner: Inner { n: 0u64 }, tag: 7u64 };
  bump(&mut h.inner);
  h.inner.n == 1u64
}
"#;
    let p = scratch("projection_borrow", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(1), "{text}");
    assert!(text.contains("E2007/THROUGH_BORROW"), "{text}");
    assert!(text.contains("no address for `Inner`"), "{text}");
    assert!(text.contains("h.inner"), "{text}");
    // The refusal names the fix: a layout is what an aggregate needs to have an
    // address, and `repr("C")` is how it asks for one.
    assert!(text.contains("#[repr(\"C\")]"), "{text}");
}

/// A scalar element of an array has no address to borrow, and the refusal says
/// so: LIR has no instruction that forms a pointer to a sub-object, so the write
/// would stay in the callee's copy while native writes into the array. Pinned so
/// the boundary stays visible (DEVIATIONS D-79).
#[test]
fn a_scalar_element_borrow_is_refused() {
    let src = r#"pub fn poke(b: &mut u8) -> u8
  eff() cost(time <= 8, work <= 8, mem <= 8)
{
  b
}

#[test]
fn an_element_borrow(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut xs = Arr::from_static("abcd");
  poke(&mut xs[1]);
  xs[1] == 98u8
}
"#;
    let p = scratch("element_borrow", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(1), "{text}");
    assert!(text.contains("E2007/THROUGH_BORROW"), "{text}");
    assert!(text.contains("no address for `u8`"), "{text}");
    assert!(text.contains("A scalar element has no address"), "{text}");
}

/// An array literal makes an `Arr[T, n]` of aggregates constructible, and with
/// aggregate images (D-79) a `&mut` of an element is an address in both
/// executors: the element slot holds the image's address, so the callee writes
/// into the element itself and the caller sees it.
#[test]
fn a_store_through_an_element_borrow_reaches_the_owner() {
    let src = r#"#[repr("C")]
pub struct Cell { n: u64 }

pub fn bump(c: &mut Cell, by: u64) -> u64
  eff() cost(time <= 16, work <= 16, mem <= 16)
{
  c.n += by;
  c.n
}

#[test]
fn elements_are_addressable(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut xs: Arr[Cell, 3] = [Cell { n: 1u64 }, Cell { n: 2u64 }, Cell { n: 3u64 }];
  bump(&mut xs[1], 4u64);
  xs[0].n += 10u64;
  println!("{} {} {}", xs[0].n, xs[1].n, xs[2].n);
  xs[0].n == 11u64 && xs[1].n == 6u64 && xs[2].n == 3u64
}
"#;
    let p = scratch("element_borrow_reaches", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// D-82 is a decision, not a queue: a borrow of a sub-object has no consumer
/// because the language has no dereference, so an "address of a sub-object"
/// instruction would produce a value nobody can use. This test is the trigger
/// for reopening the entry — the day `*b` parses, it fails and the entry must be
/// revisited.
#[test]
fn a_subobject_borrow_has_no_way_to_be_used() {
    let src = r#"pub fn poke(b: &mut u8) -> u8
  eff() cost(time <= 8, work <= 8, mem <= 8)
{
  *b = 5u8;
  *b
}

pub fn main() -> i64 { 0 }
"#;
    let (code, out) = check("deref", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E1002"), "{out}");
    assert!(out.contains("found `*`"), "{out}");
}

/// A `&mut` of a field of a *layout-bearing* aggregate reaches the owner in
/// both executors: the VM materialises a `#[repr("C")]` aggregate as an image in
/// its arena, so `h.inner` is an address there just as it is in native code
/// (DEVIATIONS D-79, step 4).
#[test]
fn a_store_through_a_field_borrow_reaches_the_owner() {
    let src = r#"#[repr("C")]
pub struct Inner { n: u64 }
#[repr("C")]
pub struct Holder { inner: Inner, tag: u64 }

pub fn bump(i: &mut Inner) -> u64
  eff() cost(time <= 16, work <= 16, mem <= 16)
{
  i.n += 1u64;
  i.n
}

#[test]
fn nested_writes_are_visible(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut h = Holder { inner: Inner { n: 0u64 }, tag: 7u64 };
  bump(&mut h.inner);
  bump(&mut h.inner);
  println!("{} {}", h.inner.n, h.tag);
  h.inner.n == 2u64 && h.tag == 7u64
}
"#;
    let p = scratch("field_borrow", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// §3.4 through a *borrow of an addressable type*: `&mut Arr`, `&mut Vec` and
/// `&mut ByteBuf` all erase to a handle, so the VM and the native backend write
/// through the same storage and the update reaches the owner. The programs are
/// run in both executors — `--backend both` is what makes the claim testable
/// rather than asserted.
#[test]
fn a_store_through_a_borrow_of_an_addressable_type_reaches_the_owner() {
    let src = r#"pub fn put(a: &mut Arr[u8, 4]) -> u8
  eff() cost(time <= 8, work <= 8, mem <= 8)
{
  a[0] = 9u8;
  a[3] += 1u8;
  a[0]
}

#[test]
fn a_store_reaches_the_owner(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 64, work <= 64, mem <= 64)
{
  let mut xs = Arr::from_static("abcd");
  put(&mut xs);
  let mut v: own Vec[u64] = Vec::new();
  v.push(7u64);
  let mut b: own ByteBuf[8] = ByteBuf::new();
  b.clear();
  let n = v.len();
  let empty = b.is_empty();
  let ok = xs[0] == 9u8 && xs[3] == 101u8 && xs[1] == 98u8 && n == 1u64 && empty;
  v.free();
  b.free();
  println!("{} {} {}", xs[0], xs[3], n);
  ok
}
"#;
    let p = scratch("borrow_owner", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = format!("{}{}", stdout(&o), stderr(&o));
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// §3.4: `p op= e` evaluates the place's own subexpressions **once**. The index
/// here prints on every evaluation, so the count is in the output: a textual
/// desugaring into `p = p op e` would print `idx` twice (once for the read, once
/// for the store) and still leave the array at the wrong value.
#[test]
fn the_place_subexpressions_of_a_compound_store_are_evaluated_once() {
    let src = r#"pub fn report(cap: &Cap[stdio]) -> u64
  ensures ret < 4
  eff(stdio) cost(time <= 16, work <= 16, mem <= 32)
{
  println!("idx");
  1u64
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 128, work <= 128, mem <= 128)
{
  let mut a = Arr::from_static("abcd");
  a[report(cap)] += 1u8;
  println!("{}", a[1]);
  0
}
"#;
    vm_and_native("once", src, "idx\n99\n");
}

/// The differential half: a store is executed by both backends and the printed
/// bytes must agree, so `DIVERGED` must not appear.
#[test]
fn a_store_agrees_between_the_executors() {
    let src = r#"pub struct Counter { total: u64, hits: u64 }

#[test]
fn stores_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 128, work <= 128, mem <= 256)
{
  let mut c = Counter { total: 0u64, hits: 0u64 };
  c.total = 4u64;
  c.total *= 3u64;
  c.hits += 1u64;
  let mut a = Arr::from_static("abcd");
  a[2] = 90u8;
  a[3] += 1u8;
  println!("{} {} {} {}", c.total, c.hits, a[2], a[3]);
  true
}
"#;
    let p = scratch("both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(0), "{}{}", text, stderr(&o));
    assert!(text.contains("vm == native"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
}

/// §3.4 orders the two halves of a store: "`e` is evaluated first". That is
/// observable only when both sides print, so this pins the order — the value's
/// line, then the index's — and not just the count.
#[test]
fn the_value_of_a_store_is_evaluated_before_the_place_projections() {
    let src = r#"pub fn idx(cap: &Cap[stdio]) -> u64
  ensures ret < 4
  eff(stdio) cost(time <= 16, work <= 16, mem <= 32)
{
  println!("index");
  1u64
}

pub fn val(cap: &Cap[stdio]) -> u8
  eff(stdio) cost(time <= 16, work <= 16, mem <= 32)
{
  println!("value");
  97u8
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 128, work <= 128, mem <= 128)
{
  let mut a = Arr::from_static("abcd");
  a[idx(cap)] = val(cap);
  println!("{}", a[1]);
  0
}
"#;
    let p = scratch("order", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&o), "value\nindex\n97\n0\n");
}

/// The answer `lat run` reports for an entry taking no arguments.
fn answer(name: &str, src: &str) -> i64 {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    let text = stdout(&o);
    let last = text.trim().rsplit('\n').next().unwrap_or_default();
    last.trim()
        .parse()
        .unwrap_or_else(|_| panic!("no answer in {text:?}"))
}

/// D-90: `mut` is a property of the binding, not of the shape of the body that
/// assigns it. A `let mut` struct is writable in straight code, under `if`, and
/// inside `while`/`for`, where the head *carries* the binding into the body: the
/// carried binding is the same binding seen from another scope, so it inherits
/// `mut` instead of resetting it.
#[test]
fn a_mut_root_is_writable_in_every_body_shape() {
    let head = "pub struct Point { x: u64, y: u64 }\n\n";
    let shapes = [
        (
            "mut_root_straight",
            "pub fn main() -> i64 {\n  let mut p = Point { x: 0u64, y: 0u64 };\n  p.x = 3u64;\n  p.x as i64\n}\n",
        ),
        (
            "mut_root_if",
            "pub fn main() -> i64 {\n  let mut p = Point { x: 0u64, y: 0u64 };\n  if p.y == 0u64 { p.x = 3u64; }\n  p.x as i64\n}\n",
        ),
        (
            "mut_root_while",
            "pub fn main() -> i64 {\n  let mut p = Point { x: 0u64, y: 0u64 };\n  let mut i = 0u64;\n  while i < 3u64 { p.x = p.x + 1u64; i = i + 1u64; }\n  p.x as i64\n}\n",
        ),
        (
            "mut_root_for",
            "pub fn main() -> i64 {\n  let mut p = Point { x: 0u64, y: 0u64 };\n  for i in 0u64..3u64 { p.x = p.x + 1u64; }\n  p.x as i64\n}\n",
        ),
    ];
    for (name, body) in shapes {
        assert_eq!(answer(name, &format!("{head}{body}")), 3, "{name}");
    }
}

/// D-90 (the other half): the §3.4 root rule is a rule about *bindings*, so it
/// cannot depend on where the assignment sits. A bare local that is not `mut` is
/// refused in straight code, under `if`, inside `while`, and inside a `move`
/// closure — the four shapes that used to differ.
#[test]
fn a_non_mut_local_cannot_be_reassigned_in_any_body_shape() {
    let shapes = [
        (
            "non_mut_straight",
            "pub fn main() -> i64 { let x = 5u64; x = 6u64; x as i64 }\n",
        ),
        (
            "non_mut_if",
            "pub fn main(n: u64) -> i64 {\n  let x = 5u64;\n  if n > 0u64 { x = 6u64; }\n  x as i64\n}\n",
        ),
        (
            "non_mut_while",
            "pub fn main(n: u64) -> i64 {\n  let x = 5u64;\n  let mut i = 0u64;\n  while i < n { x = x + 1u64; i = i + 1u64; }\n  x as i64\n}\n",
        ),
        (
            "non_mut_closure",
            "pub fn main() -> i64 {\n  let x = 5u64;\n  let f = move |y: u64| { x = y; x };\n  f(7) as i64\n}\n",
        ),
    ];
    for (name, src) in shapes {
        let (code, out) = check(name, src);
        assert_eq!(code, 1, "{name}: {out}");
        assert!(out.contains("E2007/IMMUTABLE_PLACE"), "{name}: {out}");
    }
}

/// DEVIATIONS D-122: a `&mut` receiver threaded through a `match` before
/// the call lost its write-back on the VM — the exit terminator named the
/// function's entry parameter while the body had mutated the copy the
/// region threading captured. The threading pass (`sew.rs`) did not count
/// `Ret` writebacks as uses, so it neither captured the value for the exit
/// region nor renamed the writeback to the capture. Native wrote through
/// the pointer and was right; the VM carried the stale entry copy back.
/// Each shape below printed `-1` on the VM before the fix and `42` on the
/// native leg; all three print `42` on both now.
#[test]
fn mut_writeback_survives_a_match_before_the_call() {
    let src = r#"pub struct Counter { pub n: u64 }
impl Counter {
  fn bump(&mut self, by: u64) eff() cost(time <= 8, work <= 8, mem = 0) {
    self.n = self.n + by;
  }
}
pub fn helper(c: &mut Counter, which: u64) -> i64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  let by = match which {
    0u64 => 5u64,
    _ => 1u64,
  };
  c.bump(by);
  by as i64
}
pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 256)
{
  let mut c = Counter { n: 0u64 };
  let r = helper(&mut c, 0u64);
  println!("{}", if r == 5i64 && c.n == 5u64 { 42i64 } else { -1i64 });
  0
}
"#;
    vm_and_native("wb_match_before", src, "42\n");
}

#[test]
fn mut_writeback_survives_a_branch_around_the_call() {
    let src = r#"pub struct Counter { pub n: u64 }
impl Counter {
  fn bump(&mut self, by: u64) eff() cost(time <= 8, work <= 8, mem = 0) {
    self.n = self.n + by;
  }
}
pub fn helper(c: &mut Counter, which: u64) -> i64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  let (by, ok) = match which {
    0u64 => (5u64, true),
    _ => (1u64, false),
  };
  if ok {
    c.bump(by);
    by as i64
  } else {
    -1i64
  }
}
pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 256)
{
  let mut c = Counter { n: 0u64 };
  let r = helper(&mut c, 0u64);
  println!("{}", if r == 5i64 && c.n == 5u64 { 42i64 } else { -1i64 });
  0
}
"#;
    vm_and_native("wb_branch_around", src, "42\n");
}

#[test]
fn mut_writeback_survives_a_call_inside_a_match_arm() {
    let src = r#"pub struct Counter { pub n: u64 }
impl Counter {
  fn bump(&mut self, by: u64) eff() cost(time <= 8, work <= 8, mem = 0) {
    self.n = self.n + by;
  }
}
pub fn helper(c: &mut Counter, which: u64) -> i64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  match which {
    0u64 => { c.bump(5u64); 42i64 }
    _ => -1i64,
  }
}
pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 256)
{
  let mut c = Counter { n: 0u64 };
  let r = helper(&mut c, 0u64);
  println!("{}", if r == 42i64 && c.n == 5u64 { 42i64 } else { -1i64 });
  0
}
"#;
    vm_and_native("wb_in_arm", src, "42\n");
}

/// A `&mut` method called on a field projection mutated a *copy* of the
/// aggregate on the VM: the callee's writebacks updated the receiver slot,
/// but the parent still held the old field bytes, so the next call read the
/// pre-call value again (printed `1` on the VM, `42` native). Lowering now
/// stores the updated receiver back into its place (`Op::FieldSet` rebuild
/// + root rebind, the place-assign shape), so both legs agree.
#[test]
fn mut_method_on_a_field_projection_writes_back() {
    let src = r#"pub struct Counter { n: u64 }
impl Counter {
  fn bump(&mut self) -> u64 eff() cost(time <= 8, work <= 8, mem = 0) {
    self.n = self.n + 1u64;
    self.n
  }
}
pub struct Wrap { c: own Counter }
pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 256)
{
  let mut w = Wrap { c: Counter { n: 0u64 } };
  let a = w.c.bump();
  let b = w.c.bump();
  println!("{}", if a == 1u64 && b == 2u64 { 42i64 } else { b as i64 });
  0
}
"#;
    vm_and_native("wb_projection_direct", src, "42\n");
}

/// The same shape one level in: a `&mut self` method whose body calls a
/// `&mut` method on a field (`self.c.bump()`). This is the form
/// `Lines::next_line` takes over its reader in `std::io` — without the
/// write-back the reader's position reset between lines on the VM.
#[test]
fn mut_method_through_a_field_of_self_writes_back() {
    let src = r#"pub struct Counter { n: u64 }
impl Counter {
  fn bump(&mut self) -> u64 eff() cost(time <= 8, work <= 8, mem = 0) {
    self.n = self.n + 1u64;
    self.n
  }
}
pub struct Wrap { c: own Counter }
impl Wrap {
  fn bump(&mut self) -> u64 eff() cost(time <= 16, work <= 16, mem = 0) {
    self.c.bump()
  }
}
pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 256)
{
  let mut w = Wrap { c: Counter { n: 0u64 } };
  let a = w.bump();
  let b = w.bump();
  println!("{}", if a == 1u64 && b == 2u64 { 42i64 } else { b as i64 });
  0
}
"#;
    vm_and_native("wb_projection_self", src, "42\n");
}
