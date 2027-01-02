//! The library layers must keep checking (SPEC §12).
//!
//! These tests run the binary over `stdlib/` the same way a user would: a
//! library file that stops parsing, expanding or proving is a failure here,
//! not a note in a document.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .expect("workspace root")
        .to_path_buf()
}

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn library_files(layer: &str) -> Vec<PathBuf> {
    let dir = workspace().join("stdlib").join(layer);
    let mut out: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("stdlib/{layer}: {e}"))
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "lat").unwrap_or(false))
        .collect();
    out.sort();
    out
}

#[test]
fn every_core_file_checks() {
    let files = library_files("core");
    assert!(
        files.len() >= 4,
        "expected the core layer, found {}",
        files.len()
    );
    for f in files {
        let o = lat(&["check", f.to_str().unwrap()]);
        assert_eq!(o.status.code(), Some(0), "{}:\n{}", f.display(), stdout(&o));
    }
}

#[test]
fn every_std_file_checks() {
    let files = library_files("std");
    assert!(
        files.len() >= 3,
        "expected the std layer, found {}",
        files.len()
    );
    for f in files {
        let o = lat(&["check", f.to_str().unwrap()]);
        assert_eq!(o.status.code(), Some(0), "{}:\n{}", f.display(), stdout(&o));
    }
}

#[test]
fn the_std_layer_contains_the_loop_algorithms() {
    // §12.2 names search/sort/numeric. These are the items whose *termination*
    // is proved by the fold measure, so their presence is the regression guard
    // for the obligation work: if the measure lowering regresses, this fails
    // with a rejection rather than silently shipping a comment-less loop.
    let search = workspace().join("stdlib/std/search.lat");
    let o = lat(&["check", search.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let src = std::fs::read_to_string(&search).unwrap();
    assert!(src.contains("binary_search"), "{src}");
    assert!(src.contains("HALF"), "the halving loop declares its decay");

    let sort = workspace().join("stdlib/std/sort.lat");
    let src = std::fs::read_to_string(&sort).unwrap();
    assert!(src.contains("selection_sort"), "{src}");
}

#[test]
fn bounded_numeric_tables_match_reference_values() {
    let file = workspace().join("stdlib/std/numeric.lat");
    let path = file.to_str().unwrap();
    let check = |entry: &str, n: u32, expected: &str| {
        let arg = n.to_string();
        let o = lat(&["run", path, "--entry", entry, "--arg", &arg]);
        assert_eq!(o.status.code(), Some(0), "{entry}({n}): {}", stdout(&o));
        assert_eq!(stdout(&o).trim(), expected, "{entry}({n})");
    };

    let powers = [
        (0, "1"),
        (1, "10"),
        (2, "100"),
        (3, "1000"),
        (4, "10000"),
        (5, "100000"),
        (6, "1000000"),
        (7, "10000000"),
        (8, "100000000"),
        (9, "1000000000"),
        (10, "10000000000"),
        (11, "100000000000"),
        (12, "1000000000000"),
        (13, "10000000000000"),
        (14, "100000000000000"),
        (15, "1000000000000000"),
        (16, "10000000000000000"),
        (17, "100000000000000000"),
        (18, "1000000000000000000"),
        (19, "10000000000000000000"),
    ];
    for (n, expected) in powers {
        check("pow10", n, expected);
    }

    let factorials = [
        (0, "1"),
        (1, "1"),
        (2, "2"),
        (3, "6"),
        (4, "24"),
        (5, "120"),
        (6, "720"),
        (7, "5040"),
        (8, "40320"),
        (9, "362880"),
        (10, "3628800"),
        (11, "39916800"),
        (12, "479001600"),
    ];
    for (n, expected) in factorials {
        check("factorial", n, expected);
    }
}

#[test]
fn the_core_layer_is_documented() {
    // §13: every public item is discoverable. `lat doc` is the human face of
    // that; the JSON face is `check --json` plus the module sources.
    let option = workspace().join("stdlib/core/option.lat");
    let o = lat(&["doc", option.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let md = stdout(&o);
    assert!(
        md.contains("`enum Option`") || md.contains("`type Option`") || md.contains("Option"),
        "{md}"
    );
    assert!(md.contains("A value that may be absent."), "{md}");
}

#[test]
fn the_library_has_no_warnings_from_the_verifier() {
    // A library item must be a policy root: a public declaration that the
    // quality gates would reject as dead code is not publishable.
    for layer in ["core", "std"] {
        for f in library_files(layer) {
            let o = lat(&["check", f.to_str().unwrap(), "--json"]);
            assert_eq!(stdout(&o).trim(), "[]", "{}", f.display());
        }
    }
}

#[test]
fn fixed_buffers_initialize_and_read_their_runtime_length_header() {
    let dir = lattice_tool::scratch::base().join(format!("lat-buffers-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("new_len.lat");
    let ir = dir.join("new_len.ll");
    std::fs::write(
        &source,
        r#"pub fn main() -> u64 {
  let s: own StringBuf[16] = StringBuf::new();
  let b: own ByteBuf[4] = ByteBuf::new();
  let n = s.len() + b.len();
  s.free();
  b.free();
  n
}
"#,
    )
    .unwrap();
    let run = lat(&["run", "--entry", "main", source.to_str().unwrap()]);
    assert_eq!(run.status.code(), Some(0), "{}", stdout(&run));
    assert_eq!(stdout(&run).trim(), "0");

    let build = lat(&[
        "build",
        source.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir.to_str().unwrap(),
    ]);
    assert_eq!(build.status.code(), Some(0), "{}", stdout(&build));
    let ir = std::fs::read_to_string(ir).unwrap();
    assert!(ir.contains("call ptr @lat_alloc(i64 24)"), "{ir}");
    assert!(ir.contains("call ptr @lat_alloc(i64 12)"), "{ir}");
    assert!(ir.contains("store i64"), "{ir}");
    assert!(ir.contains("load i64"), "{ir}");
    assert!(!ir.contains("lat_StringBuf__new"), "{ir}");
    assert!(!ir.contains("lat_ByteBuf__new"), "{ir}");
}

#[test]
fn buffer_construction_rejects_an_unresolved_capacity() {
    let dir = lattice_tool::scratch::base().join(format!("lat-buffers-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("symbolic_capacity.lat");
    std::fs::write(
        &source,
        r#"pub fn make[const cap: Nat]() -> own StringBuf[cap] {
  StringBuf::new()
}
pub fn main() -> u64 { 0 }
"#,
    )
    .unwrap();
    let check = lat(&["check", source.to_str().unwrap()]);
    assert_eq!(check.status.code(), Some(1));
    let diagnostic = format!(
        "{}{}",
        stdout(&check),
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(diagnostic.contains("E5006/BUFFER_CAPACITY"), "{diagnostic}");
}

#[test]
fn a_zero_divisor_is_rejected_and_a_literal_one_is_free() {
    let dir = lattice_tool::scratch::base().join(format!("lat-stdlib-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let ok = dir.join("ok.lat");
    std::fs::write(
        &ok,
        "pub fn half(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x / 2 }\n",
    )
    .unwrap();
    assert_eq!(lat(&["check", ok.to_str().unwrap()]).status.code(), Some(0));

    let zero = dir.join("zero.lat");
    std::fs::write(
        &zero,
        "pub fn boom(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x / 0 }\n",
    )
    .unwrap();
    let o = lat(&["check", zero.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        stdout(&o).contains("E4002") || stdout(&o).contains("E2002"),
        "{}",
        stdout(&o)
    );

    // A runtime divisor is an obligation with a *non-zero* goal, and the
    // counterexample names the violating value instead of an anonymous one.
    let var = dir.join("var.lat");
    std::fs::write(
        &var,
        "pub fn ratio(x: u64, d: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x / d }\n",
    )
    .unwrap();
    let o = lat(&["check", var.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1));
    let out = stdout(&o);
    assert!(out.contains("non-zero divisor"), "{out}");
    assert!(
        out.contains("d=0"),
        "the counterexample names the divisor: {out}"
    );
}

/// A single-name import (`use std::time::Instant;`) must land the same
/// items as the wide brace import. The splice used to land an inherent
/// impl one segment too deep — inside a phantom `mod Duration` created
/// beside `struct Duration` — so a program that named only `Instant`
/// (pulling `Duration` in through `elapsed`'s signature) was rejected
/// with a duplicate `Duration` and a coherence error, while a program
/// whose method keys happened to land first silently lost the struct
/// declaration altogether. Both narrow shapes run to completion here:
/// execution, not just checking, because the lost-struct shape checked.
#[test]
fn narrow_std_imports_land_each_type_once() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lat-narrow-import");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"narrowimp\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    std::fs::write(
        dir.join("src/main.lat"),
        "use std::time::Instant;\n\n\
         pub fn main(cap: &Cap[clock]) -> i64\n  \
         eff(clock) cost(time <= 512, work <= 512, mem <= 64)\n\
         {\n  \
         let t0 = Instant::now(cap);\n  \
         let e = t0.elapsed(cap);\n  \
         if e.as_secs() > 3600u64 { return -4i64; }\n  \
         42i64\n\
         }\n",
    )
    .unwrap();
    let o = lat(&["run", manifest.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "42", "narrow Instant import");

    std::fs::write(
        dir.join("src/main.lat"),
        "use std::time::Duration;\n\n\
         pub fn main() -> i64\n  \
         eff() cost(time <= 512, work <= 512, mem <= 64)\n\
         {\n  \
         let a = Duration::from_millis(1500u64);\n  \
         if a.as_millis() != 1500u64 { return -1i64; }\n  \
         if a.as_secs() > 3600u64 { return -4i64; }\n  \
         42i64\n\
         }\n",
    )
    .unwrap();
    let o = lat(&["run", manifest.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "42", "narrow Duration import");
}
