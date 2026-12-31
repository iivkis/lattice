//! End-to-end checks on the `lat` binary: exit codes, CEGSS lines and the JSON
//! contract (§13). The binary is the product, so these run it rather than call
//! the library.

use lattice_tool::json::Json;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

const BIN: &str = env!("CARGO_BIN_EXE_lat");
static SCRATCH_ID: AtomicU64 = AtomicU64::new(0);

const OK: &str = "\
pub fn add(a: u64, b: u64) -> u64
  requires a + b <= u64::MAX
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a + b
}

#[test]
pub fn t_add() -> bool
  ensures true
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  add(1, 2) == 3
}
";

fn scratch(name: &str, src: &str) -> PathBuf {
    // Tests run in parallel; each invocation needs an independent source and
    // output path rather than sharing one file through truncation and rewrite.
    let id = SCRATCH_ID.fetch_add(1, Ordering::Relaxed);
    let dir =
        lattice_tool::scratch::base().join(format!("lat-cli-{}-{name}-{id}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).expect("write source");
    path
}

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn object_fields(value: &Json) -> &[(String, Json)] {
    let Json::Obj(fields) = value else {
        panic!("expected a JSON object, got {value:?}");
    };
    fields
}

fn object_field<'a>(value: &'a Json, name: &str) -> &'a Json {
    object_fields(value)
        .iter()
        .find(|(key, _)| key == name)
        .map(|(_, value)| value)
        .unwrap_or_else(|| panic!("missing JSON field `{name}` in {value:?}"))
}

#[test]
fn check_passes_a_clean_program_silently() {
    let p = scratch("clean", OK);
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(stdout(&o).is_empty(), "{}", stdout(&o));
}

#[test]
fn check_json_emits_the_contract_array() {
    let p = scratch("clean", OK);
    let o = lat(&["check", p.to_str().unwrap(), "--json"]);
    assert_eq!(o.status.code(), Some(0));
    assert_eq!(stdout(&o).trim(), "[]");
}

#[test]
fn a_rejected_program_prints_one_cegss_line_and_exits_one() {
    let p = scratch("bad", "fn broken( {\n");
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1));
    let out = stdout(&o);
    assert!(
        out.lines().count() > 1,
        "the whole error cascade is shown: {out}"
    );
    // `--first` truncates the display, which is what it is for.
    let first = lat(&["check", p.to_str().unwrap(), "--first"]);
    assert_eq!(stdout(&first).lines().count(), 1, "{}", stdout(&first));
    assert!(out.contains("REJECT"), "{out}");
    assert!(out.contains("[E1002"), "{out}");
    assert!(out.contains(":1"), "the line number is reported: {out}");
}

#[test]
fn check_json_reports_code_span_and_message() {
    let p = scratch("bad", "fn broken( {\n");
    let o = lat(&["check", p.to_str().unwrap(), "--json"]);
    let out = stdout(&o);
    assert!(out.starts_with('['), "{out}");
    assert!(out.contains(r#""code":"E1002""#), "{out}");
    assert!(out.contains(r#""span":{"file":"#), "{out}");
    assert!(out.contains(r#""line":1"#), "{out}");
    assert!(out.contains(r#""residual":"#), "{out}");
}

#[test]
fn run_evaluates_and_prints_the_result() {
    let p = scratch("run", OK);
    let path = p.to_str().unwrap();
    let o = lat(&["run", path, "--entry", "add", "--arg", "20", "--arg", "22"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "42");
}

#[test]
fn run_needs_an_entry_when_there_is_a_choice() {
    let p = scratch("run", OK);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(2), "{}", stdout(&o));
    assert!(String::from_utf8_lossy(&o.stderr).contains("--entry"));
}

#[test]
fn test_runs_the_annotated_functions() {
    let p = scratch("run", OK);
    let o = lat(&["test", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(stdout(&o).contains("ok      t_add"), "{}", stdout(&o));
    assert!(stdout(&o).contains("1 passed, 0 failed"));
}

#[test]
fn test_suite_selection_uses_semantic_assignments() {
    let p = scratch(
        "semantic-suites",
        r#"
#[test(suite = 1)]
pub fn ownership() -> bool { true }
#[test(suite = 2)]
pub fn arithmetic() -> bool { true }
#[test(suite = 1)]
pub fn types() -> bool { true }
#[test]
pub fn plain() -> bool { true }
"#,
    );
    let path = p.to_str().unwrap();
    let one = lat(&["test", path, "--suite", "1"]);
    assert_eq!(one.status.code(), Some(0), "{}", stdout(&one));
    let out = stdout(&one);
    assert!(
        out.contains("ok      ownership") && out.contains("ok      types"),
        "{out}"
    );
    assert!(
        !out.contains("ok      arithmetic") && !out.contains("ok      plain"),
        "{out}"
    );
    assert!(out.contains("2 passed, 0 failed, 2 not selected"), "{out}");

    let all = lat(&["test", path, "--suite", "all"]);
    assert_eq!(all.status.code(), Some(0), "{}", stdout(&all));
    assert!(
        stdout(&all).contains("4 passed, 0 failed"),
        "{}",
        stdout(&all)
    );

    let invalid = scratch(
        "semantic-suite-invalid",
        "#[test(suite = 34)]\npub fn invalid() -> bool { true }\n",
    );
    let rejected = lat(&["test", invalid.to_str().unwrap()]);
    assert_eq!(rejected.status.code(), Some(1));
    assert!(
        stdout(&rejected).contains("1 to 33"),
        "{}",
        stdout(&rejected)
    );
}

#[test]
fn a_failing_test_exits_one() {
    let src = "\
#[test]
pub fn t_wrong() -> bool
  ensures true
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  1 == 2
}
";
    let p = scratch("fail", src);
    let o = lat(&["test", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(stdout(&o).contains("FAILED  t_wrong"), "{}", stdout(&o));
}

#[test]
fn test_json_emits_one_suite_result_on_success() {
    let p = scratch("test-json-success", OK);
    let o = lat(&["test", p.to_str().unwrap(), "--json"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(String::from_utf8_lossy(&o.stderr).is_empty());
    let text = stdout(&o);
    assert_eq!(text.lines().count(), 1, "{text}");
    let result = Json::parse(text.trim()).expect("valid test-suite JSON");
    let fields = object_fields(&result);
    assert_eq!(
        fields
            .iter()
            .map(|(key, _)| key.as_str())
            .collect::<Vec<_>>(),
        ["suite", "backend", "passed", "failed", "failures"]
    );
    assert_eq!(object_field(&result, "suite"), &Json::Str("all".into()));
    assert_eq!(object_field(&result, "passed"), &Json::Int(1));
    assert_eq!(object_field(&result, "failed"), &Json::Int(0));
    assert_eq!(object_field(&result, "failures"), &Json::Arr(Vec::new()));
}

#[test]
fn test_json_reports_each_failed_test_with_its_diagnostic_shape() {
    let src = r#"
#[test]
pub fn t_pass() -> bool
  ensures true
  eff() cost(time <= 4, work <= 4, mem = 0)
{ true }
#[test]
pub fn t_fail() -> bool
  ensures true
  eff() cost(time <= 4, work <= 4, mem = 0)
{ false }
"#;
    let p = scratch("test-json-failure", src);
    let o = lat(&["test", p.to_str().unwrap(), "--json"]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(String::from_utf8_lossy(&o.stderr).is_empty());
    let text = stdout(&o);
    assert_eq!(text.lines().count(), 1, "{text}");
    let result = Json::parse(text.trim()).expect("valid test-suite JSON");
    assert_eq!(object_field(&result, "passed"), &Json::Int(1));
    assert_eq!(object_field(&result, "failed"), &Json::Int(1));
    let Json::Arr(failures) = object_field(&result, "failures") else {
        panic!("failures must be an array");
    };
    assert_eq!(failures.len(), 1, "{failures:?}");
    let failure = &failures[0];
    assert_eq!(
        object_fields(failure)
            .iter()
            .map(|(key, _)| key.as_str())
            .collect::<Vec<_>>(),
        ["code", "span", "message"]
    );
    assert_eq!(object_field(failure, "code"), &Json::Str("E2001".into()));
    assert!(object_field(failure, "message")
        .compact()
        .contains("t_fail"));
    let span = object_field(failure, "span");
    assert!(object_fields(span).iter().any(|(key, _)| key == "file"));
    assert!(object_fields(span).iter().any(|(key, _)| key == "line"));
}

#[test]
fn test_json_wraps_compile_rejections_in_the_suite_result() {
    let p = scratch("test-json-reject", "fn broken( {\n");
    let o = lat(&["test", p.to_str().unwrap(), "--json"]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let text = stdout(&o);
    assert_eq!(text.lines().count(), 1, "{text}");
    let result = Json::parse(text.trim()).expect("valid test-suite JSON");
    assert_eq!(object_field(&result, "passed"), &Json::Int(0));
    assert!(matches!(object_field(&result, "failed"), Json::Int(n) if *n > 0));
    let Json::Arr(failures) = object_field(&result, "failures") else {
        panic!("failures must be an array");
    };
    let Json::Int(failed) = object_field(&result, "failed") else {
        panic!("failed must be a count");
    };
    assert_eq!(failures.len(), *failed as usize, "{failures:?}");
    assert!(!failures.is_empty(), "{failures:?}");
    assert_eq!(
        object_field(&failures[0], "code"),
        &Json::Str("E1002".into())
    );
}

#[test]
fn stats_and_mask_are_stable_json() {
    let p = scratch("clean", OK);
    let path = p.to_str().unwrap();
    let s = lat(&["stats", path, "--json"]);
    assert!(stdout(&s).contains(r#""functions":2"#), "{}", stdout(&s));
    assert!(stdout(&s).contains(r#""arith""#), "{}", stdout(&s));
    let m = lat(&["mask", path, "--stats"]);
    assert!(
        stdout(&m).contains(r#""opcode_families""#),
        "{}",
        stdout(&m)
    );
    let all = lat(&["mask", "surface", "--stats"]);
    assert!(stdout(&all).contains(r#""absent":[]"#), "{}", stdout(&all));
}

#[test]
fn view_names_regions_and_values() {
    let p = scratch("clean", OK);
    let o = lat(&["format", p.to_str().unwrap(), "--ssmf"]);
    let out = stdout(&o);
    assert!(out.contains("fn y0 add #"), "{out}");
    assert!(out.contains("-> ret"), "{out}");
    let human = lat(&["view", p.to_str().unwrap()]);
    assert!(
        stdout(&human).contains("fn add(a: u64, b: u64) -> u64"),
        "{}",
        stdout(&human)
    );
}

#[test]
fn format_is_idempotent_and_checkable() {
    let messy = "pub fn add(a:u64,b:u64)->u64 eff() cost(time <= 4, work <= 4, mem = 0){a+b}";
    let p = scratch("fmt", messy);
    let path = p.to_str().unwrap();
    let first = lat(&["format", path]);
    assert_eq!(first.status.code(), Some(0));
    let once = stdout(&first);
    // Re-format the formatted text: it must not move again.
    let p2 = scratch("fmt2", &once);
    let second = lat(&["format", p2.to_str().unwrap()]);
    assert_eq!(stdout(&second), once);
    // The original is not canonical, the formatted text is.
    assert_eq!(lat(&["format", path, "--check"]).status.code(), Some(1));
    assert_eq!(
        lat(&["format", p2.to_str().unwrap(), "--check"])
            .status
            .code(),
        Some(0)
    );
}

#[test]
fn doc_writes_markdown_for_the_module() {
    let src = "/// Adds two numbers.\npub fn add(a: u64, b: u64) -> u64\n  requires a + b <= u64::MAX\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  a + b\n}\n";
    let p = scratch("doc", src);
    let dir = p.parent().unwrap().join("docs");
    let o = lat(&["doc", p.to_str().unwrap(), "-o", dir.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let md = std::fs::read_to_string(Path::new(&dir).join("doc.md")).expect("markdown");
    assert!(md.contains("Adds two numbers."), "{md}");
}

#[test]
fn doc_on_a_directory_writes_every_module() {
    // §13 / §15.2: `lat doc <dir> -o <out>` renders the tree, mirroring
    // relative paths (this is the `std/` form).
    let base = scratch(
        "doc-dir",
        "pub fn main() -> u64 eff() cost(time <= 1, work <= 1, mem = 0) { 0 }\n",
    );
    let tree = base.parent().unwrap().join("tree");
    std::fs::create_dir_all(tree.join("sub")).unwrap();
    std::fs::write(
        tree.join("a.lat"),
        "/// Alpha docs.\npub fn alpha() -> u64\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  1\n}\n",
    )
    .unwrap();
    std::fs::write(
        tree.join("sub/b.lat"),
        "/// Beta docs.\npub fn beta() -> u64\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  2\n}\n",
    )
    .unwrap();
    let out = base.parent().unwrap().join("docs-out");
    let o = lat(&["doc", tree.to_str().unwrap(), "-o", out.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let a = std::fs::read_to_string(out.join("a.md")).expect("a.md");
    assert!(a.contains("Alpha docs."), "{a}");
    let b = std::fs::read_to_string(out.join("sub/b.md")).expect("sub/b.md");
    assert!(b.contains("Beta docs."), "{b}");
}

#[test]
fn doc_on_a_directory_needs_an_output_dir() {
    let base = scratch(
        "doc-dir-no-o",
        "pub fn main() -> u64 eff() cost(time <= 1, work <= 1, mem = 0) { 0 }\n",
    );
    let tree = base.parent().unwrap().join("tree2");
    std::fs::create_dir_all(&tree).unwrap();
    std::fs::write(
        tree.join("a.lat"),
        "pub fn alpha() -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { 1 }\n",
    )
    .unwrap();
    let o = lat(&["doc", tree.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(2), "{}", stdout(&o));
}

#[test]
fn doc_on_a_directory_stops_at_the_first_broken_module() {
    let base = scratch(
        "doc-dir-broken",
        "pub fn main() -> u64 eff() cost(time <= 1, work <= 1, mem = 0) { 0 }\n",
    );
    let tree = base.parent().unwrap().join("tree3");
    std::fs::create_dir_all(&tree).unwrap();
    std::fs::write(tree.join("bad.lat"), "pub fn broken( -> u64 { 1 }\n").unwrap();
    let out = base.parent().unwrap().join("docs-out3");
    let o = lat(&["doc", tree.to_str().unwrap(), "-o", out.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(stdout(&o).contains("E1002"), "{}", stdout(&o));
}

#[test]
fn build_emits_llvm_ir_without_a_toolchain() {
    let p = scratch("clean", OK);
    let out = p.parent().unwrap().join("out.ll");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        out.to_str().unwrap(),
        "--quiet",
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let ir = std::fs::read_to_string(&out).expect("ir file");
    assert!(ir.contains("define"), "{ir}");
}

/// One full-repo audit per test binary (D-138 item 5): the plain and `--json`
/// forms each cost ~14 s and used to be called three times across two tests.
/// The JSON carries the same `no-unsafe` / `contract-vacuity` checks plus the
/// `passed` verdict, so one invocation serves both assertions.
fn workspace_audit() -> &'static Output {
    static AUDIT: OnceLock<Output> = OnceLock::new();
    AUDIT.get_or_init(|| {
        // The workspace root is two levels above the crate manifest dir.
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .expect("workspace root")
            .to_path_buf();
        lat(&["audit-repo", "--root", root.to_str().unwrap(), "--json"])
    })
}

#[test]
fn audit_repo_passes_on_this_workspace() {
    let o = workspace_audit();
    let out = stdout(o);
    assert_eq!(o.status.code(), Some(0), "{out}");
    let j = Json::parse(&out).unwrap_or_else(|| panic!("audit JSON: {out}"));
    assert_eq!(object_field(&j, "passed"), &Json::Bool(true), "{out}");
    let checks = match object_field(&j, "checks") {
        Json::Arr(items) => items,
        other => panic!("checks array: {other:?}"),
    };
    let no_unsafe = checks
        .iter()
        .find(|c| object_field(c, "id") == &Json::Str("no-unsafe".into()))
        .unwrap_or_else(|| panic!("no no-unsafe check in {out}"));
    assert_eq!(object_field(no_unsafe, "ok"), &Json::Bool(true), "{out}");
}

/// `audit-repo` publishes how much of the contract surface says `true`.
///
/// `lat fmt --contracts` drops clauses written as `true` (their absence means
/// the same), so what is counted here is what authors actually wrote — and the share
/// that is literally `true` is the number worth watching (D-118, §4.2). It is a
/// metric, not a policy: no threshold is declared, so none is invented. What the
/// check must not do is fail silently — an unparseable library or a library with
/// no clause at all is a red line, because a zero would read like a pass.
#[test]
fn audit_repo_publishes_the_vacuous_contract_share() {
    let out = stdout(workspace_audit());
    let j = Json::parse(&out).unwrap_or_else(|| panic!("audit JSON: {out}"));
    let checks = match object_field(&j, "checks") {
        Json::Arr(items) => items,
        other => panic!("checks array: {other:?}"),
    };
    let check = checks
        .iter()
        .find(|c| object_field(c, "id") == &Json::Str("contract-vacuity".into()))
        .unwrap_or_else(|| panic!("no contract-vacuity check in {out}"));
    assert_eq!(
        object_field(check, "ok"),
        &Json::Bool(true),
        "the metric is not measurable: {check:?}"
    );
    let detail = match object_field(check, "detail") {
        Json::Str(s) => s.clone(),
        other => panic!("detail: {other:?}"),
    };
    assert!(detail.contains("`requires`"), "{detail}");
    assert!(detail.contains("`ensures`"), "{detail}");
    assert!(detail.contains("vacuous"), "{detail}");
    assert!(
        detail.chars().any(|c| c.is_ascii_digit()),
        "the share is a number: {detail}"
    );
}

#[test]
fn audit_repo_needs_a_workspace_root() {
    let empty =
        lattice_tool::scratch::base().join(format!("lat-audit-empty-{}", std::process::id()));
    std::fs::create_dir_all(&empty).unwrap();
    let o = lat(&["audit-repo", "--root", empty.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(2), "{}", stdout(&o));
}

#[test]
fn an_unknown_flag_is_a_usage_error_not_a_default() {
    let p = scratch("clean", OK);
    let o = lat(&["check", p.to_str().unwrap(), "--lenient"]);
    assert_eq!(o.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&o.stderr).contains("unknown flag"));
}

#[test]
fn run_rejects_missing_and_extra_entry_arguments() {
    let p = scratch("arity", OK);
    let path = p.to_str().unwrap();
    for args in [
        vec!["run", path, "--entry", "add", "--arg", "1"],
        vec![
            "run", path, "--entry", "add", "--arg", "1", "--arg", "2", "--arg", "3",
        ],
    ] {
        let o = lat(&args);
        assert_eq!(o.status.code(), Some(2), "{args:?}: {}", stdout(&o));
        assert!(
            String::from_utf8_lossy(&o.stderr).contains("expects 2 argument(s)"),
            "{args:?}: {}",
            String::from_utf8_lossy(&o.stderr)
        );
    }
}

#[test]
fn run_enforces_declared_integer_and_float_widths() {
    let src = r#"
pub fn id(x: i8) -> i8
  eff() cost(time <= 4, work <= 4, mem = 0)
{ x }

pub fn idu(x: u8) -> u8
  eff() cost(time <= 4, work <= 4, mem = 0)
{ x }

pub fn idf(x: f32) -> f32
  eff() cost(time <= 4, work <= 4, mem = 0)
{ x }
"#;
    let p = scratch("widths", src);
    let path = p.to_str().unwrap();
    for (entry, arg) in [("id", "255"), ("id", "-129"), ("idu", "-1"), ("idu", "256")] {
        let o = lat(&["run", path, "--entry", entry, "--arg", arg]);
        assert_eq!(o.status.code(), Some(2), "{entry} {arg}: {}", stdout(&o));
        assert!(String::from_utf8_lossy(&o.stderr).contains("out of range"));
    }
    let o = lat(&["run", path, "--entry", "id", "--arg", "127"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "127");
    let o = lat(&["run", path, "--entry", "idu", "--arg", "255"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "255");
    let o = lat(&["run", path, "--entry", "idf", "--arg", "0.1"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "0.10000000149011612");
}

#[test]
fn view_core_exposes_the_lowered_region_graph() {
    let p = scratch("view-core", OK);
    let o = lat(&["view", p.to_str().unwrap(), "--core"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let text = stdout(&o);
    assert!(text.contains("fn y0 add #"), "{text}");
    assert!(text.contains("-> ret"), "{text}");
    assert!(
        !text.contains("fn add(a: u64"),
        "the human signature is not the Core view"
    );
}

#[test]
fn source_exports_reach_the_llvm_symbol_and_c_header() {
    let p = scratch(
        "exports",
        r#"
#[export("answer")]
pub fn answer(x: u64) -> u64
  requires x < u64::MAX
  eff() cost(time <= 4, work <= 4, mem = 0)
{ x + 1 }
"#,
    );
    let header = p.with_extension("h");
    let output = p.with_extension("ll");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "--emit-header",
        header.to_str().unwrap(),
        "-o",
        output.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let ir = std::fs::read_to_string(output).unwrap();
    let header = std::fs::read_to_string(header).unwrap();
    assert!(ir.contains("define i64 @answer("), "{ir}");
    assert!(header.contains("uint64_t answer(uint64_t a0);"), "{header}");
}

#[test]
fn invalid_test_suites_are_usage_errors() {
    let src = r#"
#[test]
pub fn t_pass() -> bool
  ensures true
  eff() cost(time <= 4, work <= 4, mem = 0)
{ true }

#[test]
pub fn t_fail() -> bool
  ensures true
  eff() cost(time <= 4, work <= 4, mem = 0)
{ false }
"#;
    let p = scratch("suite-validation", src);
    for suite in ["bogus", "0", "34"] {
        let o = lat(&["test", p.to_str().unwrap(), "--suite", suite]);
        assert_eq!(o.status.code(), Some(2), "suite {suite}: {}", stdout(&o));
        assert!(!stdout(&o).contains("t_pass"), "suite {suite} ran tests");
        assert!(String::from_utf8_lossy(&o.stderr).contains("1 to 33"));
    }
}

/// D-85: an input file that does not exist is one failure with one answer.
///
/// `check`, `run`, `test`, `view`, `doc`, `hash` and `stats` always reported it
/// as `E1001/IO` with exit 1; `format`, `verify-bundle` and `replay` reported a
/// bare string, which the dispatcher read as a usage error (exit 2). The exit
/// code was decided by `msg.contains("not implemented in this build")` and by
/// "every other `Err` is usage", so a typo in a path was indistinguishable from
/// a mistyped flag. §13 makes exit 2 "the command line itself was wrong": a
/// missing file is not that.
#[test]
fn a_missing_input_file_is_one_rejection_in_every_command() {
    let dir = lattice_tool::scratch::base().join(format!("lat-cli-missing-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let missing = dir.join("nope.lat");
    let missing_bundle = dir.join("nope.latb");
    let missing_trace = dir.join("nope.latr");
    let m = missing.to_str().unwrap();
    let cases: Vec<Vec<&str>> = vec![
        vec!["check", m],
        vec!["format", m],
        vec!["doc", m],
        vec!["stats", m],
        vec!["hash", m],
        vec!["verify-bundle", missing_bundle.to_str().unwrap()],
        vec!["replay", m, missing_trace.to_str().unwrap()],
    ];
    for args in cases {
        let o = lat(&args);
        assert_eq!(o.status.code(), Some(1), "{args:?}: {}", stdout(&o));
        let text = stdout(&o);
        assert!(
            text.contains("E1001/IO"),
            "{args:?} must name the §15 code: {text}"
        );
        assert!(
            text.contains("cannot read"),
            "{args:?} must say what failed: {text}"
        );
    }
}

/// The `--json` form of the same rejection is the §13 array, not a plain line:
/// a rejection rendered without its code would make tools parse prose.
#[test]
fn an_unreadable_file_keeps_its_json_shape() {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-cli-missing-json-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let missing = dir.join("nope.lat");
    let o = lat(&["format", missing.to_str().unwrap(), "--json"]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let parsed = Json::parse(stdout(&o).trim()).expect("json input");
    let Json::Arr(entries) = parsed else {
        panic!("--json must print an array: {}", stdout(&o));
    };
    let Json::Obj(fields) = &entries[0] else {
        panic!("entry must be an object");
    };
    let code = fields
        .iter()
        .find(|(k, _)| k == "code")
        .map(|(_, v)| v.clone())
        .expect("code field");
    assert_eq!(code, Json::Str("E1001".into()));
}

/// A test run that ran nothing must not look like a pass (F4).
///
/// `lat test` on a file with no `#[test]` used to exit 0 with a note. CI reads
/// exit 0 as "the suite passed", so a file whose tests were all deleted was
/// green forever. "Nothing to run" is not "the program is correct": it is the
/// question this build cannot answer, which is exit 3 (§15.2, DIRECTION §10.3).
#[test]
fn a_test_run_with_no_tests_is_unchecked_not_green() {
    let src = "\npub fn add(a: u64, b: u64) -> u64\n  requires a + b <= u64::MAX\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  a + b\n}\n";
    let p = scratch("no-tests", src);
    let out = lat(&["test", p.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(3), "{}", stdout(&out));
    let text = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(text.contains("no #[test] functions"), "{text}");
    assert!(text.contains("nothing is verified"), "{text}");
    // `--json` must not report a clean empty suite either.
    let json = lat(&["test", p.to_str().unwrap(), "--json"]);
    assert_eq!(json.status.code(), Some(3), "{}", stdout(&json));
    assert!(
        stdout(&json).contains("nothing is verified"),
        "{}",
        stdout(&json)
    );
}

/// §7.1 surface is refused, not silently lowered (D-87, DIRECTION §10.5).
///
/// The three forms the checker used to accept and then ignore: `unsafe { }`
/// (lowered as a plain block), `unsafe fn` (checked as safe) and the region
/// methods (lowered to a `ghost` no-op). Each must name the reason and exit 1.
#[test]
fn raw_surface_is_refused_instead_of_ignored() {
    let block = "\npub fn f(xs: own Arr[u64, 4]) -> u64\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  let st = unsafe { 1 };\n  st\n}\n";
    let p = scratch("raw-unsafe-block", block);
    let out = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("E5001/RAW_ESCAPE"),
        "{}",
        stdout(&out)
    );

    let func = "\npub unsafe fn f(x: u64) -> u64\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  x\n}\n";
    let p = scratch("raw-unsafe-fn", func);
    let out = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("E5001/RAW_ESCAPE"),
        "{}",
        stdout(&out)
    );
    assert!(
        stdout(&out).contains("on a function is §7.1 surface"),
        "{}",
        stdout(&out)
    );

    let region = "\npub fn f(xs: own Arr[u64, 4]) -> u64\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  let r = xs.expose_raw();\n  0\n}\n";
    let p = scratch("raw-expose", region);
    let out = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("E5001/RAW_ESCAPE"),
        "{}",
        stdout(&out)
    );
    assert!(stdout(&out).contains("expose_raw"), "{}", stdout(&out));
}
