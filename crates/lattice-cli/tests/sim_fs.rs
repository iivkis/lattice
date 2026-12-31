//! `std::sim::fs::Mem` — the filesystem a test writes down
//! (`docs/design/TESTABILITY.md` §2a, D-119).
//!
//! The question this provider exists to answer is a plain one: *what does this
//! program do when the file says 50?* Until now the honest answer was "write a
//! file on the machine that runs the test", which makes the answer depend on the
//! filesystem, the working directory and the order the tests ran in. `Mem` is a
//! table the test passes in: a provider type chosen statically by
//! `provides(fs = mem(...))`, which materialises the table as `fs`, with no
//! `&Cap[fs]` of its own, so it cannot
//! reach the real world even if it wanted to (§4.4). A file's content is an
//! `own Vec[u8]`, so its length *is* its size and a test can read the bytes it
//! declared.
//!
//! These tests pin what could quietly rot: the answer, the bytes, the three
//! failure arms, and the seventh rule that keeps a providing root from reaching
//! the effect around the provider trait.
//!
//! D-138 item 2: the 20 cases used to start ~35 `lat` processes (each one pays
//! ~1.2 s to link the stdlib), 14.5 s wall on two cores. They now share two
//! fixtures — `sim_fs_suite.lat` (12 `#[test]` roots, the six cases over the
//! same `TABLE` merged into `t_table`) and `sim_fs_negative.lat` (four rejected
//! roots whose diagnostics are all asserted) — started once via `OnceLock`:
//! `lat check` + `lat test --backend vm` + `lat check`, ~4 s. Every case below
//! still asserts its own named test or its own diagnostic, so a regression is
//! attributed to the property that broke.

use std::process::{Command, Output};
use std::sync::OnceLock;

const BIN: &str = env!("CARGO_BIN_EXE_lat");
const SUITE: &str = include_str!("sim_fs_suite.lat");
const NEGATIVE: &str = include_str!("sim_fs_negative.lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

struct Verdicts {
    suite_check: Output,
    suite_test: Output,
    negative_check: String,
}

static VERDICTS: OnceLock<Verdicts> = OnceLock::new();

fn verdicts() -> &'static Verdicts {
    VERDICTS.get_or_init(|| {
        let dir = lattice_tool::scratch::base().join(format!("lat-simfs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let suite = dir.join("suite.lat");
        let negative = dir.join("negative.lat");
        std::fs::write(&suite, SUITE).unwrap();
        std::fs::write(&negative, NEGATIVE).unwrap();
        let suite_check = lat(&["check", suite.to_str().unwrap()]);
        let suite_test = lat(&["test", "--backend", "vm", suite.to_str().unwrap()]);
        let negative_check = text(&lat(&["check", negative.to_str().unwrap()]));
        Verdicts {
            suite_check,
            suite_test,
            negative_check,
        }
    })
}

/// One named `#[test]` in `sim_fs_suite.lat` passed `lat check` and ran green.
fn case_ok(name: &str) {
    let v = verdicts();
    assert_eq!(
        v.suite_check.status.code(),
        Some(0),
        "sim_fs_suite.lat did not check: {}",
        text(&v.suite_check)
    );
    let out = String::from_utf8_lossy(&v.suite_test.stdout);
    assert_eq!(
        v.suite_test.status.code(),
        Some(0),
        "{name}: {out}{}",
        String::from_utf8_lossy(&v.suite_test.stderr)
    );
    assert!(
        out.contains(&format!("ok      {name} (vm)")),
        "{name} did not run green: {out}"
    );
}

/// A rejected root in `sim_fs_negative.lat` produced this diagnostic.
fn rejected(subcode: &str) -> String {
    let out = verdicts().negative_check.clone();
    assert!(out.contains(subcode), "missing {subcode}: {out}");
    out
}

#[test]
fn a_test_says_the_file_is_fifty_bytes_and_the_program_answers_fifty() {
    // The motivating question, end to end: the size is an input of the test, not
    // a property of the machine, and the answer is the same on every executor.
    // First conjunct of `t_table` in sim_fs_suite.lat.
    case_ok("t_table");
}

#[test]
fn the_bytes_are_the_bytes_the_test_wrote() {
    // Content, not just size: the fiftieth byte of a file of `0x2a`, the first
    // byte of a file of `0xff`, and `Eof` one past the last one.
    case_ok("t_table");
}

#[test]
fn reading_a_directory_says_so_instead_of_inventing_bytes() {
    case_ok("t_table");
}

#[test]
fn the_same_program_answers_the_same_bytes_twice() {
    // Determinism is the point of a provider: two reads, one answer, and the
    // answer is written in the test rather than observed once on a machine.
    case_ok("t_table");
}

#[test]
fn a_name_that_is_not_in_the_table_is_not_found() {
    // "The file is missing" is a test you can write, and it costs nothing: the
    // table has four slots and this name is not one of them.
    case_ok("t_table");
}

#[test]
fn the_seventh_rule_still_binds_a_root_that_provides() {
    // The lift is not a licence: a call whose target declares `eff(fs)` and is
    // *not* a method of the provider trait is `PROVIDER_LEAK`, or the clause
    // would simply hand the root the real filesystem (§2a).
    rejected("E3005/PROVIDER_LEAK");
}

#[test]
fn a_provided_kind_the_root_does_not_want_is_a_dead_clause() {
    // `provides(fs = …)` with `eff()` of its own: the clause names a kind the
    // root never declared, so it buys nothing and says so.
    rejected("E3005/PROVIDES_UNUSED");
}

#[test]
fn a_copy_field_of_an_entry_reads_without_spending_the_entry() {
    // D-120: `is_dir` is a plain `bool`, so reading it is a copy, not a move of
    // the entry — before the fix the read spent `e` and every later use was
    // `E3001/DOUBLE_CONSUME`, which is why this provider's own code had to look
    // at the flag through a borrowed method receiver. The nested form
    // (`m.a.is_dir`) reads the same way through two owning aggregates.
    case_ok("t_copy_field");
}

#[test]
fn the_library_declares_the_kind_and_the_trait() {
    // The association is a declaration, not a spelling: nothing derives `fs`
    // from `Fs`, and nothing derives the provider type from the method name.
    let sim = std::fs::read_to_string("../../stdlib/std/sim.lat").expect("read std::sim");
    assert!(
        sim.contains("#[provider(fs)]"),
        "the fs trait carries the kind"
    );
    assert!(sim.contains("pub trait Fs"), "the trait is named");
    assert!(
        sim.contains("pub fn mem(") && sim.contains("pub struct Mem"),
        "the provider type and the constructor a program can name"
    );
    assert!(
        sim.contains("fn read_at(") && sim.contains("pub bytes: own Vec[u8]"),
        "content lives in the entry, and one method reads it"
    );
}

#[test]
fn a_user_mem_does_not_shadow_the_standard_one() {
    // D-119, the bare-name mine: a user `Mem` declared in a module and
    // `std::sim::fs::Mem` share a spelling. Before qualified type keys the
    // two flattened into one table entry — the standard `Mem`'s fields
    // vanished inside its own impls (`Mem.a` unknown) and the derived
    // `Free` owns overlapped. Both types must work in one program, each
    // answering for its own fields.
    case_ok("t_shadow");
}

#[test]
fn the_standard_mem_is_not_a_user_mem() {
    // The converse direction: the standard table is not a user `Mem`
    // either. Passing `mem(…)` where `own inner::Mem` is declared is a
    // plain type mismatch between two different types — before D-119 it
    // surfaced as an overlap error about a flattened third type.
    let out = rejected("E2001/TYPE_MISMATCH");
    assert!(!out.contains("OVERLAP"), "{out}");
}

#[test]
fn two_modules_may_each_have_a_mem() {
    // Same spelling, same fields, different modules: two types. Each
    // derives its own `Free` without overlapping the other, and a value of
    // one is not a value of the other.
    case_ok("t_two_mems");
    let out = rejected("E2001/TYPE_MISMATCH");
    assert!(!out.contains("OVERLAP"), "{out}");
}

#[test]
fn write_replaces_the_bytes_and_the_size_follows() {
    // `write` is the other half of the table: the bytes a test wrote are not
    // only the bytes the program reads, they are the bytes it can replace —
    // a program under test that creates its own output file needs somewhere
    // for the output to go that the test can then read back.
    case_ok("t_write_replaces");
}

#[test]
fn write_to_a_fresh_name_claims_a_free_slot_and_a_full_table_says_so() {
    // A slot named `""` is unoccupied: the first write to a fresh name claims
    // it (and the name sticks — a later `stat` finds the file), a write to a
    // directory is `IsDir`, and with no free slot left the answer is
    // `NotFound` rather than a silent overwrite of somebody else's file.
    case_ok("t_write_claims");
}

#[test]
fn tmp_dir_starts_empty_and_fills_as_it_runs() {
    // `Mem` is the table a test declares; `TmpDir` is the one it builds. A
    // write through the wrapper must reach the table underneath — the name
    // as well as the bytes — or every later `stat` would answer for a file
    // that is not there.
    case_ok("t_tmpdir");
}

#[test]
fn a_virtual_clock_moves_only_when_it_is_told() {
    // No auto-advance: two reads answer the same number until `advance` is
    // called, because a reading nobody chose would be an input the test
    // never wrote down (`docs/design/TESTABILITY.md` §6).
    case_ok("t_virtual");
}

#[test]
fn trace_seals_to_a_latr_with_one_line_per_call() {
    // Every call a provider answers is one `.latr` record, in the order it
    // was asked: after `seal` the log is the runtime's format — a header
    // (`LATR`, version, seed, count), then a line per call, 7 tabs and a
    // newline each. Sealing twice changes nothing.
    case_ok("t_trace");
}

#[test]
fn a_file_with_exact_bytes_reads_them_back_at_their_offsets() {
    // The list form (`file_with`, Block 5): a test that parses a format
    // needs distinct bytes at known offsets — a magic number, a length
    // field — not one repeated pattern byte. This is the shape fuzzing
    // seed corpora take (minimal valid frames), and the pattern form
    // cannot spell it.
    case_ok("t_file_with");
}

#[test]
fn a_file_with_content_can_be_replaced_by_write() {
    // The list form and the write path compose: a seeded file is a starting
    // point a test then mutates, and the replacement is again an exact byte
    // list whose length is the new size.
    case_ok("t_file_with_write");
}

#[test]
fn an_empty_file_with_answers_size_zero_and_eof() {
    // The list form's edge: empty content is a file of size zero — present
    // (stat answers) but with no byte at offset 0 (`Eof`, not `NotFound`:
    // the slot exists, the byte does not).
    case_ok("t_file_with_empty");
}
