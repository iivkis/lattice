//! The owned `Vec[T]` of §12.2 (DEVIATIONS D-01.2).
//!
//! A `Vec` is a heap object at a stable address holding `{len, cap, data,
//! elem_size, kind}`; the element block is a separate allocation that growth
//! replaces. That is what makes `push(&mut self, v: own T)` work without rebinding
//! the owner, so a `&mut Vec[T]` parameter appends to the caller's vector.
//!
//! `kind` says what the elements own, which is what lets `clear`/`free` release
//! them instead of leaking: `Copy` elements own nothing, `String` and `Vec`
//! elements own an object (and a `Vec` recurses). An element of a nominal type is
//! refused — its `Free` impl lives in the program, which the runtime cannot call.
//!
//! Reading (`v[i]`) and writing (`v[i] = e`) an element both go through the same
//! runtime entry the methods use, `__lat_vec_at`/`__lat_vec_set`, because the
//! elements live in the block the handle names and not in the handle itself
//! (DEVIATIONS D-98). A write stores into the block and leaves the handle alone,
//! so it is not a rebuild of the vector and not a rebinding of the variable.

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
    let dir = lattice_tool::scratch::base().join(format!("lat-vec-{}", std::process::id()));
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

/// The same program with machine code on: `LAT_JIT=1`, and the JIT's counters
/// from `LAT_JIT_STATS=1` — a differential test whose right-hand side never
/// entered a compiled body would compare the interpreter with itself.
fn run_jit(name: &str, src: &str) -> (String, u64, u64) {
    run_jit_args(name, src, &["--arg", "5"])
}

/// The same run, with the entry arguments spelled out: a program whose `main`
/// takes no parameter cannot be handed one (`lat run` answers with a usage
/// error), and that is the form a native binary needs too.
fn run_jit_args(name: &str, src: &str, extra: &[&str]) -> (String, u64, u64) {
    let p = scratch(name, src);
    let mut argv: Vec<&str> = vec!["run", p.to_str().unwrap()];
    argv.extend_from_slice(extra);
    let o = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(&argv, &[("LAT_JIT", "1"), ("LAT_JIT_STATS", "1")], None)
            .into_output()
    });
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let err = String::from_utf8_lossy(&o.stderr).to_string();
    // `entries` counts body entries in the chain; `compiled` counts the regions
    // the generator actually emitted machine code for. A region the generator
    // refuses still runs in the interpreted chain, so a test that means "machine
    // code ran" has to look at both.
    let count = |word: &str| {
        err.split_whitespace()
            .position(|w| w == word)
            .and_then(|at| err.split_whitespace().nth(at + 1))
            .and_then(|n| n.parse().ok())
            .unwrap_or(0)
    };
    (
        stdout(&o).trim().to_string(),
        count("entries"),
        count("compiled"),
    )
}

/// The stack slot a scalar element is copied through is allocated **once**, in
/// the function's entry region (DEVIATIONS D-91).
///
/// Emitted at its own site, the `alloca` would be re-executed on every iteration
/// of a loop, so the stack would grow by the element size per element and a long
/// loop would die by SIGSEGV — the shape that killed `-O0` builds. Both slots a
/// vector element travels through are pinned here: `push`/`v[i] = e` spill the
/// value to be copied in, `remove` spills to be copied out.
#[test]
fn the_element_slots_are_allocated_once() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(1u64);
  v.push(2u64);
  if 0u64 < v.len() {
    v[0] = 9u64;
  }
  let mut out = 0u64;
  if 0u64 < v.len() {
    out = match v.remove(0) {
      Some(x) => x,
      None => 0u64,
    };
  }
  v.free();
  out as i64
}
"#;
    let text = ir("element-slot", src);
    let body = text
        .split("define ")
        .find(|f| f.starts_with("i64 @lat_main"))
        .expect("main is emitted");
    let at = |needle: &str| {
        body.lines()
            .position(|line| line.contains(needle))
            .unwrap_or_else(|| panic!("no `{needle}` in {body}"))
    };
    let entry = body
        .lines()
        .position(|line| line.trim_start().starts_with("br "))
        .expect("the entry region branches");
    assert!(
        at("; element address") < entry,
        "the element slot is defined in the entry region, not in a loop: {body}"
    );
    assert!(
        at("; removed element") < entry,
        "the removed-element slot is defined in the entry region: {body}"
    );
    assert_eq!(run("element-slot", src), "9", "the removed element");
}

/// A long loop of element writes does not grow the stack: a million writes under a
/// half-megabyte stack answer the same thing as the VM (DEVIATIONS D-91).
#[test]
fn a_long_write_loop_does_not_grow_the_stack() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  let mut i = 0u64;
  while i < 1000u64 {
    v.push(i);
    i = i + 1u64;
  }
  let mut k = 0u64;
  while k < 1000000u64 {
    if 0u64 < v.len() {
      v[0] = k;
    }
    k = k + 1u64;
  }
  let mut out = 0u64;
  if 0u64 < v.len() {
    out = v[0];
  }
  v.free();
  out as i64
}
"#;
    let p = scratch("element-slot-long", src);
    let exe = p.with_extension("native");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    // A per-iteration slot would need eight megabytes of stack for this loop; a
    // half-megabyte limit turns that into a segfault instead of a slow test.
    let run = Command::new("sh")
        .arg("-c")
        .arg(format!("ulimit -s 512; exec '{}'", exe.display()))
        .output()
        .expect("run the native program under a small stack");
    assert_eq!(
        run.status.code(),
        Some(999_999 % 256),
        "stderr: {}",
        String::from_utf8_lossy(&run.stderr)
    );
}

/// An element read in compiled code answers what the interpreter answers.
///
/// A walk calls `__lat_vec_at` (and `__lat_vec_len` for the bound) once per
/// element per vector, so the compiled path answers both straight from the
/// register file instead of dispatching through the interpreter's `Call` arm
/// (`Machine::jit_call`). That shortcut is only safe if it is the *same* read:
/// the bound, the trap and the value all come from `vecbuf::element_at`. This
/// test is what says so, on a program whose loop is a body — the counters must
/// show the body was entered, or the two sides would be the same executor twice.
#[test]
fn a_compiled_walk_reads_what_the_interpreter_reads() {
    let src = r#"
pub fn main(n: u64, cap: &Cap[stdio]) -> () eff(stdio) {
    let mut xs: own Vec[u64] = Vec::new();
    let mut i = 0u64;
    while i < n {
        xs.push(i * 3u64);
        i = i + 1u64;
    }
    let mut sum = 0u64;
    let mut hits = 0u64;
    let mut k = 0u64;
    while k < n {
        if k < xs.len() {
            let v = xs[k];
            if v == k * 3u64 {
                sum = sum + v;
                hits = hits + 1u64;
            }
        }
        k = k + 1u64;
    }
    xs.free();
    println!("{} {} {}", sum, hits, n);
}
"#;
    let plain = {
        let p = scratch("walk-vm", src);
        let o = lat(&["run", p.to_str().unwrap(), "--arg", "5"]);
        assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
        stdout(&o).trim().to_string()
    };
    let (compiled, entries, regions) = run_jit("walk-jit", src);
    assert!(
        entries > 0 && regions > 0,
        "no machine code ran, so this test compared nothing: {compiled:?} vs {plain:?}"
    );
    assert_eq!(compiled, plain, "compiled and interpreted walks disagree");
}

/// A compiled build loop appends what the interpreted one appends.
///
/// `push` answers `()`, and for a long time that was enough for the planner to
/// refuse every region of the builder: a loop whose body ends in a call with no
/// result could not be a body, so the document was built in the interpreter while
/// the walk over it ran in machine code (`docs/BENCH.md` §2.23). A void call is
/// now a plan op with no destination (`lattice_jit::NO_VALUE`), and the arithmetic
/// next to it — `%` and `/` — is emitted as `div`, guarded on a zero divisor. This
/// test is the two executors on one build-and-walk program: the same elements, in
/// the same order, and a body that was really entered.
#[test]
fn a_compiled_build_loop_pushes_what_the_interpreter_pushes() {
    let src = r#"
pub fn main(n: u64, cap: &Cap[stdio]) -> () eff(stdio) {
    let mut tag: own Vec[u64] = Vec::new();
    let mut parent: own Vec[u64] = Vec::new();
    let mut depth: own Vec[u64] = Vec::new();
    let mut i = 0u64;
    while i < n {
        tag.push(i % 5u64);
        parent.push(i / 4u64);
        depth.push(i % 8u64);
        i = i + 1u64;
    }
    let mut acc = 0u64;
    let mut k = 0u64;
    while k < n {
        if k < tag.len() && k < parent.len() && k < depth.len() {
            acc = acc + tag[k] * 100u64 + parent[k] * 10u64 + depth[k];
        }
        k = k + 1u64;
    }
    tag.free();
    parent.free();
    depth.free();
    println!("{} {}", acc, n);
}
"#;
    let plain = {
        let p = scratch("build-vm", src);
        let o = lat(&["run", p.to_str().unwrap(), "--arg", "5"]);
        assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
        stdout(&o).trim().to_string()
    };
    let (compiled, entries, regions) = run_jit("build-jit", src);
    assert!(
        entries > 0 && regions > 0,
        "no machine code ran, so this test compared nothing: {compiled:?} vs {plain:?}"
    );
    assert_eq!(compiled, plain, "compiled and interpreted builds disagree");
}

fn check(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    stdout(&o)
}

fn native(name: &str, src: &str) -> i64 {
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
        "{}{}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    // A native exit status is eight bits, so the VM answer is compared modulo
    // 256: the two executors can be held to the same number without a channel.
    Command::new(exe)
        .status()
        .expect("run native program")
        .code()
        .unwrap() as i64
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

/// `Vec::new` + `push`: one object, elements appended in place, `len` counts them.
#[test]
fn a_vector_grows_by_appending() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(10u64);
  v.push(32u64);
  let n = v.len() as i64;
  v.clear();
  let m = v.len() as i64;
  v.free();
  n * 10 + m
}
"#;
    let ir = ir("grow", src);
    assert!(ir.contains("call ptr @lat_vec_new()"), "{ir}");
    // A scalar element is spilled to a stack slot: `push` copies bytes.
    assert!(ir.contains("alloca i8, i64 8, align 8"), "{ir}");
    assert!(ir.contains("call void @lat_vec_push(ptr %v0, ptr"), "{ir}");
    assert!(ir.contains("call i64 @lat_vec_len(ptr %v0)"), "{ir}");
    assert!(ir.contains("call void @lat_vec_free(ptr %v0)"), "{ir}");
    assert_eq!(run("grow", src), "20", "2 elements, then cleared");
}

/// Appending through a `&mut Vec[T]` parameter must not consume the binding and
/// must add to the caller's vector.
#[test]
fn appending_through_a_mut_parameter() {
    let src = r#"
fn fill(v: &mut Vec[u64], n: u64) {
  let mut i = 0;
  while i < n {
    v.push(i);
    i = i + 1;
  }
}

pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  fill(&mut v, 25);
  let n = v.len() as i64;
  v.free();
  n
}
"#;
    assert_eq!(run("borrow", src), "25");
}

/// Growth crosses the capacity boundary (8 elements) several times; the length
/// after each reallocation is the same in both executors.
#[test]
fn growth_across_reallocations() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  let mut i = 0;
  while i < 37 {
    v.push(i * 2);
    i = i + 1;
  }
  let n = v.len() as i64;
  v.free();
  n
}
"#;
    assert_eq!(run("realloc", src), "37");
}

/// An aggregate element is copied as bytes natively and kept as a value in the
/// VM: a `Copy` struct is a legal element in both.
#[test]
fn copy_aggregate_elements() {
    let src = r#"
pub struct Pair { a: u64, b: u64 }

pub fn main() -> i64 {
  let mut v: own Vec[Pair] = Vec::new();
  v.push(Pair { a: 1, b: 2 });
  v.push(Pair { a: 3, b: 4 });
  let n = v.len() as i64;
  v.free();
  n
}
"#;
    let ir = ir("aggregate", src);
    assert!(ir.contains("call void @lat_vec_push(ptr %v0, ptr"), "{ir}");
    assert_eq!(run("aggregate", src), "2");
}

/// `clear` empties the vector and keeps it usable for a refill.
#[test]
fn clear_then_refill() {
    let src = r#"
fn fill(v: &mut Vec[u64], n: u64) {
  let mut i = 0;
  while i < n {
    v.push(i);
    i = i + 1;
  }
}

pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  fill(&mut v, 5);
  let before = if v.is_empty() { 0i64 } else { 1i64 };
  v.clear();
  let after = if v.is_empty() { 1i64 } else { 0i64 };
  fill(&mut v, 3);
  let len = v.len() as i64;
  v.free();
  before * 100 + after * 10 + len
}
"#;
    assert_eq!(
        run("clear", src),
        "113",
        "not empty, empty, then 3 elements"
    );
}

/// A `Vec` is linear: dropping it without `free` is a leak.
#[test]
fn an_unfreed_vector_is_a_leak() {
    let src = r#"
pub fn main() -> i64 {
  let v: own Vec[u64] = Vec::new();
  1
}
"#;
    let out = check("leak", src);
    assert!(out.contains("E3003/LEAK"), "{out}");
}

/// A nominal element's drop glue is its own `Free` impl, which lives in the
/// program: the vector runtime cannot call it, so the element is refused with a
/// diagnostic that names the gap rather than leaking the elements.
#[test]
fn a_nominal_element_without_glue_is_refused() {
    let src = r#"
pub struct Bag { name: String }

pub fn main() -> i64 {
  let mut v: own Vec[own Bag] = Vec::new();
  v.free();
  0
}
"#;
    let out = check("drop_glue", src);
    assert!(out.contains("E5005/VEC_ELEMENT"), "{out}");
    assert!(out.contains("D-01.2"), "{out}");
}

/// `String` is an owning element: the vector carries the element kind, so a
/// `push` stores the handle (not the object's first field), `pop` moves it out,
/// and `free` releases every element through the runtime.
#[test]
fn owning_string_elements_round_trip() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[own String] = Vec::new();
  let mut a = String::new();
  a.push_str("hello");
  v.push(a);
  let mut b = String::new();
  b.push_str("world!");
  v.push(b);
  let n = v.len() as i64;
  let popped = match v.pop() {
    Some(s) => s,
    None => String::new(),
  };
  let len = popped.len() as i64;
  popped.free();
  v.free();
  n * 10 + len
}
"#;
    let text = ir("owning", src);
    assert!(text.contains("call void @lat_vec_kind(ptr"), "{text}");
    assert!(text.contains("call void @lat_vec_free(ptr"), "{text}");
    // A pointer element is spilled to a slot, so `push` copies the handle.
    assert!(text.contains("store ptr %v"), "{text}");
    assert_eq!(
        run("owning", src),
        "26",
        "two elements, the last one six bytes"
    );
    // The native runtime releases the same elements: same answer, same order.
    assert_eq!(native("owning", src), 26);
}

/// A `Vec` element recurses: the nested vector's own kind says what it owns, so
/// `Vec[Vec[String]]` is released at both levels.
#[test]
fn owning_vector_elements_nest() {
    let src = r#"
pub fn main() -> i64 {
  let mut outer: own Vec[own Vec[own String]] = Vec::new();
  let mut inner: own Vec[own String] = Vec::new();
  let mut s = String::new();
  s.push_str("abc");
  inner.push(s);
  outer.push(inner);
  let mut empty: own Vec[own String] = Vec::new();
  outer.push(empty);
  let n = outer.len() as i64;
  outer.free();
  n
}
"#;
    assert_eq!(run("nested", src), "2", "two nested vectors");
    assert_eq!(native("nested", src), 2);
}

/// `get` copies the element and a copy of a handle frees the resource twice, so
/// an owning element is refused there and moved out with `pop`/`remove` instead.
#[test]
fn get_on_an_owning_element_is_refused() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[own String] = Vec::new();
  let mut a = String::new();
  a.push_str("x");
  v.push(a);
  let first = v.get(0);
  v.free();
  match first {
    Some(x) => x.len() as i64,
    None => 0,
  }
}
"#;
    let out = check("get_owning", src);
    assert!(out.contains("E5005/VEC_ELEMENT"), "{out}");
    assert!(out.contains("pop"), "{out}");
}

/// `Vec::new` with no element type to infer from is reported, not guessed.
#[test]
fn an_untyped_vec_new_is_reported() {
    let src = r#"
pub fn main() -> i64 {
  let v = Vec::new();
  v.free();
  0
}
"#;
    let out = check("untyped", src);
    assert!(out.contains("VEC_ELEMENT"), "{out}");
}

/// `get(&self, i) -> Option[&T]` selects an element and answers `None` past the
/// end. The read is emitted inline, guarded by the length, so an out-of-range
/// index never touches the block.
#[test]
fn get_selects_an_element_or_none() {
    // Each selection is asserted against its expected element and the answer is
    // a constant: D-68 makes a chain of checked arithmetic on opaque values
    // expensive to verify, and a comparison is a stricter check anyway.
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(7u64);
  v.push(9u64);
  let first = v.get(0);
  let second = v.get(1);
  let past = v.get(2);
  v.free();
  let mut ok = match first { Some(x) => x == 7u64, None => false };
  ok = ok && match second { Some(x) => x == 9u64, None => false };
  ok = ok && match past { Some(x) => x == 0u64, None => true };
  if ok { 26 } else { 99 }
}
"#;
    let text = ir("get", src);
    assert!(!text.contains("call i64 @lat_vec_at"), "{text}");
    assert!(text.contains("inttoptr i64"), "{text}");
    assert!(text.contains("mul i64 %v"), "{text}");
    let vm: i64 = run("get", src).parse().unwrap();
    assert_eq!(vm, 26);
    assert_eq!(native("get", src), vm, "the two executors agree");
}

/// `v[i]` reads an element where the bounds obligation was discharged by the
/// enclosing guard (DEVIATIONS D-98).
///
/// Until D-98 the read lowered to a raw `Op::Read` at the *handle*, which is the
/// object `{len, cap, data, elem_size, kind}` — so `v[8]` read the header, `v[9]`
/// left the object's 64 bytes and trapped, and both executors were wrong in the
/// same way, which is why no differential test saw it. The read is now the same
/// runtime builtin `Vec::get` answers with, and the two executors agree on the
/// elements, the trap and the answer.
#[test]
fn index_reads_an_element_through_the_runtime() {
    let src = r#"
pub fn main(n: u64) -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  let mut i = 0u64;
  while i < n {
    v.push(i * 10u64);
    i = i + 1u64;
  }
  let mut k = 0u64;
  let mut acc = 0u64;
  while k < n {
    if k < v.len() {
      acc = acc + v[k];
    }
    k = k + 1u64;
  }
  v.free();
  acc as i64
}
"#;
    let p = scratch("index_lir", src);
    let o = lat(&["view", "--lir", p.to_str().unwrap()]);
    let lir = stdout(&o);
    assert!(
        lir.contains("__lat_vec_at"),
        "the element read is the runtime's: {lir}"
    );
    assert!(
        !lir.contains("Load {"),
        "and it is not a raw load at the handle: {lir}"
    );
    let p = scratch("index10", src);
    let o = lat(&["run", p.to_str().unwrap(), "--arg", "10"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "450", "0+10+…+90");
    let q = scratch("index9", src);
    let o = lat(&["run", q.to_str().unwrap(), "--arg", "9"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(
        stdout(&o).trim(),
        "360",
        "nine elements, and the block grew twice"
    );
}

/// `v[i] = e` stores through the handle (DEVIATIONS D-98 step 2).
///
/// The write is the runtime's element store, not a rebuild of an aggregate: the
/// object keeps its address, the binding is not rebound, and a store made through
/// a `&mut Vec[u64]` parameter is what the caller reads afterwards. That last part
/// is what separates the two designs — a rebuild-and-rebind write would have
/// updated the callee's copy of the handle and dropped the element.
///
/// The three executors must agree. The store is a `Call`, so the compiled path
/// reaches the same runtime entry the interpreter does; the counters say a body
/// was really entered, or the compiled side would be the interpreter twice.
#[test]
fn index_assignment_stores_through_the_handle() {
    let src = r#"
fn fill(v: &mut Vec[u64], n: u64) {
  let mut i = 0u64;
  while i < n {
    v.push(i * 10u64);
    i = i + 1u64;
  }
}

fn bump_first(v: &mut Vec[u64]) {
  if 0u64 < v.len() {
    v[0] = v[0] + 1000u64;
  }
}

pub fn main() -> i64 {
  let n = 5u64;
  let mut v: own Vec[u64] = Vec::new();
  fill(&mut v, n);
  bump_first(&mut v);
  let mut k = 0u64;
  while k < n {
    if k < v.len() {
      v[k] = v[k] + 100u64;
    }
    k = k + 1u64;
  }
  let mut acc = 0u64;
  let mut j = 0u64;
  while j < n {
    if j < v.len() {
      acc = acc + v[j];
    }
    j = j + 1u64;
  }
  v.free();
  acc as i64
}
"#;
    let p = scratch("set-lir", src);
    let o = lat(&["view", "--lir", p.to_str().unwrap()]);
    let lir = stdout(&o);
    assert!(
        lir.contains("__lat_vec_set"),
        "the element write is the runtime's: {lir}"
    );
    assert_eq!(
        lir.matches("__lat_vec_set").count(),
        2,
        "one store per assignment, and no rebuild around it: {lir}"
    );
    // A scalar element is spilled to a slot: `set` copies bytes, so the operand
    // is an address rather than the number itself.
    let text = ir("set-ir", src);
    assert!(
        text.contains("call void @lat_vec_set(ptr"),
        "the runtime entry is called: {text}"
    );
    assert!(text.contains("element address"), "{text}");

    // 0,10,20,30,40 → the first becomes 1000, then all five take +100.
    let answer = "1600";
    assert_eq!(run("set-vm", src), answer, "interpreted");
    let (compiled, entries, regions) = run_jit_args("set-jit", src, &[]);
    assert!(
        entries > 0 && regions > 0,
        "no machine code ran, so this test compared nothing: {compiled:?}"
    );
    assert_eq!(compiled, answer, "compiled and interpreted writes disagree");
    assert_eq!(native("set", src), 1600 % 256, "native agrees");
}

/// An aggregate `Copy` element is written in place too.
///
/// An aggregate's LIR value *is* its memory, so the store hands the runtime the
/// address it already has — no spill, unlike a scalar element. The element is
/// copied as bytes, which is what "`Copy` element" means on both executors.
#[test]
fn an_aggregate_element_is_written_in_place() {
    let src = r#"
pub struct Pair { a: u64, b: u64 }

pub fn main() -> i64 {
  let mut v: own Vec[Pair] = Vec::new();
  v.push(Pair { a: 1, b: 2 });
  v.push(Pair { a: 3, b: 4 });
  if 0u64 < v.len() {
    v[0] = Pair { a: 10, b: 20 };
  }
  let mut out = 0u64;
  if 0u64 < v.len() {
    let p = v[0];
    out = p.a * 100u64 + p.b;
  }
  v.free();
  out as i64
}
"#;
    let text = ir("set-pair", src);
    assert!(
        text.contains("call void @lat_vec_set(ptr"),
        "the aggregate is stored through the runtime: {text}"
    );
    // 16 bytes per `Pair`: the width comes from the static element type.
    assert!(text.contains("i64 16)"), "{text}");
    assert_eq!(run("set-pair", src), "1020");
    assert_eq!(native("set-pair", src), 1020 % 256, "native agrees");
}

/// A write carries the same bounds obligation a read does (DEVIATIONS D-98).
///
/// The obligation is discharged by the enclosing guard, exactly as for `v[i]`:
/// the runtime's check is a fail-stop for a hand-written LIR, and the program is
/// the one that has to know the index is inside the element block.
#[test]
fn an_element_write_carries_the_bounds_obligation() {
    let src = r#"
pub fn main(n: u64) -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(1u64);
  v[n] = 9u64;
  v.free();
  0
}
"#;
    let out = check("set-unproved", src);
    assert!(out.contains("UNPROVABLE"), "{out}");
    assert!(
        out.contains("index into v"),
        "the obligation names the index: {out}"
    );
}

/// Replacing an element that owns a value is refused (DEVIATIONS D-98).
///
/// The store would have to release the old element first, and the runtime can
/// only release `String`/`Vec` elements of a vector it is freeing — not an
/// element whose replacement the program decided on. Refused at lowering, with
/// the way out: `remove`, then `insert`/`push`.
#[test]
fn replacing_an_owning_element_is_refused() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[String] = Vec::new();
  v.push("a");
  v[0] = "b";
  v.free();
  0
}
"#;
    let out = check("set-owning", src);
    assert!(out.contains("VEC_ELEMENT"), "{out}");
    assert!(
        out.contains("owns a value"),
        "the refusal names the reason: {out}"
    );
}

/// `v[i] op= e` is not lowered through the generic place path, which would
/// rebuild the vector: the refusal names the rewrite.
#[test]
fn a_compound_element_assignment_is_refused() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(1u64);
  v[0] += 2u64;
  v.free();
  0
}
"#;
    let out = check("set-compound", src);
    assert!(out.contains("VEC_ELEMENT"), "{out}");
    assert!(out.contains("`v[0] += e`"), "the operator is named: {out}");
    assert!(
        out.contains("write `v[0] = v[0] + e` instead"),
        "the rewrite is named: {out}"
    );
}

/// `pop(&mut self) -> Option[T]` takes the last element, in order, and reports
/// `None` once the vector is empty — not a trap.
#[test]
fn pop_takes_elements_until_empty() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(3u64);
  v.push(4u64);
  let a = v.pop();
  let b = v.pop();
  let c = v.pop();
  let n = v.len();
  v.free();
  let mut ok = match a { Some(x) => x == 4u64, None => false };
  ok = ok && match b { Some(x) => x == 3u64, None => false };
  ok = ok && match c { Some(x) => x == 0u64, None => true };
  ok = ok && n == 0u64;
  if ok { 26 } else { 99 }
}
"#;
    let text = ir("pop", src);
    assert!(text.contains("call void @lat_vec_shrink"), "{text}");
    let vm: i64 = run("pop", src).parse().unwrap();
    assert_eq!(vm, 26);
    assert_eq!(native("pop", src), vm);
}

/// An aggregate element comes back by address, which is what an aggregate LIR
/// value is: `get` hands out the same value `push` took in.
#[test]
fn get_returns_an_aggregate_element() {
    let src = r#"
pub struct Pair { a: u64, b: u64 }

pub fn main() -> i64 {
  let mut v: own Vec[Pair] = Vec::new();
  v.push(Pair { a: 5, b: 6 });
  v.push(Pair { a: 8, b: 9 });
  let second = match v.get(1) { Some(p) => (p.a * 10 + p.b) as i64, None => -1 };
  let past = match v.get(9) { Some(p) => p.a as i64, None => -2 };
  v.free();
  second * 10 - past
}
"#;
    let text = ir("get_aggregate", src);
    assert!(!text.contains("call ptr @lat_vec_at"), "{text}");
    let vm: i64 = run("get_aggregate", src).parse().unwrap();
    assert_eq!(vm, 89 * 10 + 2);
    assert_eq!(native("get_aggregate", src), vm % 256);
}

/// `get`/`pop` borrow the vector: a caller keeps ownership across both and
/// frees once, exactly as `push` and `len` allow.
#[test]
fn get_and_pop_do_not_consume_the_vector() {
    let src = r#"
fn peek(v: &Vec[u64]) -> u64 {
  match v.get(0) { Some(x) => x, None => 0u64 }
}

fn drain_one(v: &mut Vec[u64]) -> u64 {
  match v.pop() { Some(x) => x, None => 0u64 }
}

pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(2u64);
  v.push(3u64);
  let head = peek(&v);
  let tail = drain_one(&mut v);
  let n = v.len() as i64;
  v.free();
  (head * 100 + tail * 10) as i64 - n
}
"#;
    // Neither `get` nor `pop` consumes the receiver, so no `E3001` (use after
    // move) and exactly one `free` for one `new`: no `E3003` leak either.
    let out = check("borrowed", src);
    assert!(!out.contains("E3001"), "{out}");
    assert!(!out.contains("E3003"), "{out}");
    let vm: i64 = run("borrowed", src).parse().unwrap();
    assert_eq!(vm, 2 * 100 + 3 * 10 - 1);
    assert_eq!(native("borrowed", src), vm % 256);
}

/// `remove(&mut self, i) -> Option[T]` takes the element at an index and closes
/// the gap: the survivors keep their order, in the VM and in the block natively.
#[test]
fn remove_closes_the_gap() {
    let src = r#"
pub struct Pair { a: u64, b: u64 }

pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(1u64);
  v.push(4u64);
  v.push(7u64);
  v.push(10u64);
  let first = v.remove(0);
  let middle = v.remove(1);
  let past = v.remove(9);
  let n = v.len();
  let head = v.get(0);
  let tail = v.get(1);
  v.free();
  let mut ok = match first { Some(x) => x == 1u64, None => false };
  ok = ok && match middle { Some(x) => x == 7u64, None => false };
  ok = ok && match past { Some(x) => x == 0u64, None => true };
  ok = ok && match head { Some(x) => x == 4u64, None => false };
  ok = ok && match tail { Some(x) => x == 10u64, None => false };
  ok = ok && n == 2u64;

  let mut pairs: own Vec[Pair] = Vec::new();
  pairs.push(Pair { a: 1, b: 1 });
  pairs.push(Pair { a: 2, b: 2 });
  pairs.push(Pair { a: 3, b: 3 });
  let gone = pairs.remove(0);
  let shifted = pairs.get(0);
  let left = pairs.len();
  pairs.free();
  ok = ok && match gone { Some(p) => p.a == 1u64 && p.b == 1u64, None => false };
  ok = ok && match shifted { Some(p) => p.a == 2u64 && p.b == 2u64, None => false };
  ok = ok && left == 2u64;
  if ok { 42 } else { 99 }
}
"#;
    let text = ir("remove", src);
    assert!(text.contains("call void @lat_vec_remove"), "{text}");
    assert!(
        !text.contains("memmove"),
        "the shift is in the runtime:\n{text}"
    );
    let vm: i64 = run("remove", src).parse().unwrap();
    assert_eq!(vm, 42);
    assert_eq!(native("remove", src), vm, "the two executors agree");
}

/// The element width is written once, from the static element type: a `Vec[u64]`
/// gets `__lat_vec_lane` (packed eight-byte lanes in the arena) and a
/// `Vec[String]` gets `__lat_vec_kind` instead, because an owning element cannot
/// be a lane (DEVIATIONS D-98 step 3).
#[test]
fn the_element_width_is_written_from_the_element_type() {
    let src = r#"
pub fn main(n: u64) -> i64 {
  let mut lanes: own Vec[u64] = Vec::new();
  let mut owners: own Vec[String] = Vec::new();
  let mut i = 0u64;
  while i < n {
    lanes.push(i);
    owners.push("hi");
    i = i + 1u64;
  }
  let a = lanes.len();
  let b = owners.len();
  lanes.free();
  owners.free();
  (a + b) as i64
}
"#;
    let p = scratch("lane_lir", src);
    let o = lat(&["view", "--lir", p.to_str().unwrap()]);
    let lir = stdout(&o);
    assert!(
        lir.contains(r#"target: "__lat_vec_lane""#),
        "a lane vector is declared: {lir}"
    );
    assert!(
        lir.contains(r#"target: "__lat_vec_kind""#),
        "an owning vector keeps the kind: {lir}"
    );
    assert_eq!(
        lir.matches(r#"target: "__lat_vec_lane""#).count(),
        1,
        "one width per vector, not per element: {lir}"
    );
    let p = scratch("lane_counts", src);
    let o = lat(&["run", p.to_str().unwrap(), "--arg", "3"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "6");
}

/// Twenty thousand lanes round-trip through the block: growth across twelve
/// reallocations, a walk over `v[i]`, and `pop` to empty. The VM and the block
/// natively must agree element for element — a lane written at the wrong offset
/// shows up as a wrong total, not as a trap.
#[test]
fn a_long_vector_keeps_its_lanes_in_order() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  let mut i = 0u64;
  while i < 20000u64 {
    v.push(i * 2u64);
    i = i + 1u64;
  }
  let mut k = 0u64;
  let mut walk = 0u64;
  while k < 20000u64 {
    if k < v.len() {
      walk = walk + v[k];
    }
    k = k + 1u64;
  }
  let mut drained = 0u64;
  let mut alive = true;
  while alive {
    match v.pop() {
      Some(x) => { drained = drained + x; }
      None => { alive = false; }
    }
  }
  let n = v.len();
  v.free();
  let expected = 19999u64 * 20000u64;
  let ok = walk == expected && drained == expected && n == 0u64;
  if ok { 42 } else { 99 }
}
"#;
    let vm: i64 = run("long_lanes", src).parse().unwrap();
    assert_eq!(vm, 42, "0+2+…+39 998 in push order and in pop order");
    assert_eq!(
        native("long_lanes", src),
        vm,
        "the two executors agree on twenty thousand lanes"
    );
    // The machine-code side of the same three shapes is covered by
    // `a_compiled_walk_reads_what_the_interpreter_reads` and
    // `a_compiled_build_loop_pushes_what_the_interpreter_pushes`, which take
    // their size from `--arg`; this one is about the block at scale.
}

/// Growth past the arena's first buffer, read back in the same run.
///
/// The arena's buffer starts at 1 MiB and moves when it grows, and a compiled
/// region reads the address from the state at every element for exactly this
/// reason (`docs/JIT.md` §6.1). 200 000 lanes need a 2 MiB element block, so the
/// walk reads elements the arena allocated after it had already moved once — an
/// inline read that cached the old address would read the buffer that moved.
#[test]
fn lanes_stay_readable_after_the_arena_moved() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  let mut i = 0u64;
  while i < 200000u64 {
    v.push(i);
    i = i + 1u64;
  }
  let mut k = 0u64;
  let mut sum = 0u64;
  while k < 200000u64 {
    if k < v.len() {
      sum = sum + v[k];
    }
    k = k + 1u64;
  }
  let ok = sum == 19999900000u64;
  v.free();
  if ok { 42 } else { 99 }
}
"#;
    let vm: i64 = run("moved", src).parse().unwrap();
    assert_eq!(vm, 42, "0+1+…+199 999 in push order");
    let p = scratch("moved_jit", src);
    let o = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &["run", p.to_str().unwrap()],
            &[("LAT_JIT", "1"), ("LAT_JIT_STATS", "1")],
            None,
        )
        .into_output()
    });
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let err = String::from_utf8_lossy(&o.stderr).to_string();
    assert_eq!(
        stdout(&o).trim(),
        "42",
        "the compiled walk reads the same lanes: {err}"
    );
    // Two loops, both machine code: a test whose walk fell back to the
    // interpreter would compare the interpreter with itself.
    assert!(err.contains("compiled 2"), "both loops compiled: {err}");
    assert_eq!(native("moved", src), vm, "and the block natively agrees");
}

/// A slice view of a vector reads the element block, not the handle's
/// header words (D-123): `&v[0u64..n]` over `[65, 66, 67]` reads
/// `[65, 66, 67]`, on the packed `u64` lanes and on the table-backed
/// bytes alike (the VM materialises the latter's block for the view),
/// and a sub-range behind its guard reads where it starts. Before the
/// fix both legs answered `[3, 0, 0]` — the length word and its zero
/// padding.
#[test]
fn slice_view_reads_vector_data_not_the_header() {
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 100000)
{
    let mut v: own Vec[u8] = Vec::new();
    v.push(65u8);
    v.push(66u8);
    v.push(67u8);
    let n: u64 = v.len();
    let s = &v[0u64..n];
    let b0: u8 = if s.len() > 0u64 { s[0u64] } else { 0u8 };
    let b1: u8 = if s.len() > 1u64 { s[1u64] } else { 0u8 };
    let b2: u8 = if s.len() > 2u64 { s[2u64] } else { 0u8 };
    let l: u64 = s.len();
    let sub: i64 = if n > 1u64 {
        let t = &v[1u64..n];
        let t0: u8 = if t.len() > 0u64 { t[0u64] } else { 0u8 };
        if t0 == 66u8 { 1i64 } else { 0i64 }
    } else {
        0i64
    };
    v.free();
    let mut w: own Vec[u64] = Vec::new();
    w.push(65u64);
    w.push(66u64);
    let m: u64 = w.len();
    let ws = &w[0u64..m];
    let w0: u64 = if ws.len() > 0u64 { ws[0u64] } else { 0u64 };
    let w1: u64 = if ws.len() > 1u64 { ws[1u64] } else { 0u64 };
    w.free();
    if b0 == 65u8 && b1 == 66u8 && b2 == 67u8 && l == 3u64 && sub == 1i64
        && w0 == 65u64 && w1 == 66u64
    {
        42i64
    } else {
        -1i64
    }
}
"#;
    assert_eq!(run("slice-data", src), "42", "VM reads the element block");
    assert_eq!(
        native("slice-data", src),
        42,
        "native reads the element block"
    );
    let (jit, _, _) = run_jit_args("slice-data", src, &[]);
    assert_eq!(jit, "42", "JIT reads the element block");
}

/// A slice of a vector of owned strings reads the elements the table
/// holds (the VM materialises their handles into a block for the view;
/// the native view aliases the element block): the lengths behind the
/// handles are the strings' own.
#[test]
fn slice_view_of_owned_string_elements() {
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 100000)
{
    let mut v: own Vec[own String] = Vec::new();
    v.push(String::from_str("aa"));
    v.push(String::from_str("bbb"));
    let n: u64 = v.len();
    let s = &v[0u64..n];
    let l0: u64 = if s.len() > 0u64 { s[0u64].as_str().len() } else { 0u64 };
    let l1: u64 = if s.len() > 1u64 { s[1u64].as_str().len() } else { 0u64 };
    v.free();
    if l0 == 2u64 && l1 == 3u64 { 42i64 } else { -1i64 }
}
"#;
    assert_eq!(run("slice-strings", src), "42", "VM reads the elements");
    assert_eq!(
        native("slice-strings", src),
        42,
        "native reads the elements"
    );
}

/// A slice of an owned `String` reads its byte block (the view is the
/// `as_str` view sub-ranged, D-123), on both executors.
#[test]
fn slice_view_of_a_string_reads_its_bytes() {
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 100000)
{
    let s0: own String = String::from_str("ABC");
    let n: u64 = s0.len();
    let s = &s0[0u64..n];
    let b0: u8 = if s.len() > 0u64 { s[0u64] } else { 0u8 };
    let b1: u8 = if s.len() > 1u64 { s[1u64] } else { 0u8 };
    let l: u64 = s.len();
    s0.free();
    if b0 == 65u8 && b1 == 66u8 && l == 3u64 { 42i64 } else { -1i64 }
}
"#;
    assert_eq!(run("slice-string", src), "42", "VM reads the bytes");
    assert_eq!(native("slice-string", src), 42, "native reads the bytes");
}

/// The consumer the D-123 bypasses existed for: `std::text::validate`
/// over a slice taken straight from a `Vec[u8]` (not `as_bytes` on a
/// buffer, not a direct-index walk) validates the elements.
#[test]
fn validate_reads_a_vec_slice() {
    let src = r#"use std::text::validate;

pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 100000)
{
    let mut v: own Vec[u8] = Vec::new();
    v.push(0xC3u8);
    v.push(0xA9u8);
    v.push(0x61u8);
    let n: u64 = v.len();
    let r: i64 = match validate(&v[0u64..n]) {
        Ok(t) => {
            if t.len() == 3u64 { 42i64 } else { -1i64 }
        }
        Err(_) => -2i64,
    };
    v.free();
    r
}
"#;
    assert_eq!(
        run("slice-validate", src),
        "42",
        "VM validates the elements"
    );
    assert_eq!(
        native("slice-validate", src),
        42,
        "native validates the elements"
    );
}

/// `&[u8] as &str` is a reinterpretation, not a cast: it is refused at
/// lowering with the validated crossing named, instead of the erased
/// empty view it used to produce (D-123). The reverse direction is
/// refused the same way.
#[test]
fn byte_text_casts_are_refused() {
    let to_text = r#"pub fn main() -> i64
  eff() cost(time <= 1000, work <= 1000, mem <= 1000)
{
    let mut b: own ByteBuf[8] = ByteBuf::new();
    match b.try_push(65u8) { Ok(_) => {} Err(_) => {} }
    let t = b.as_bytes() as &str;
    let l: u64 = t.len();
    b.free();
    l as i64
}
"#;
    let text = check("cast-to-text", to_text);
    assert!(text.contains("REJECT"), "{text}");
    assert!(
        text.contains("reinterprets between bytes and text"),
        "{text}"
    );
    assert!(text.contains("str::from_utf8"), "{text}");
    let to_bytes = r#"pub fn main() -> i64
  eff() cost(time <= 1000, work <= 1000, mem <= 1000)
{
    let t = "hi";
    let b = t as &[u8];
    b.len() as i64
}
"#;
    let text = check("cast-to-bytes", to_bytes);
    assert!(text.contains("REJECT"), "{text}");
    assert!(
        text.contains("reinterprets between bytes and text"),
        "{text}"
    );
}
