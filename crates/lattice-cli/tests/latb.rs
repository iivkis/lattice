//! `lat build --target lbc` and `lat run x.latb` (§11.4, §15.2): the producer and
//! the consumer of the VM's own artifact.
//!
//! The payload is the executable LIR program (`docs/perf/BENCH.md` §2.16), so the trust
//! step is linear: the container decodes it, re-encodes it to prove the bytes are
//! canonical, recomputes each function's content address, and validates SSA, edges,
//! types and the aggregate table (`lattice_lir::payload::verify`). The `lir_hash`
//! claim is then compared with the program in hand, and the mask with the manifest
//! it is run under. These tests build a bundle in a real project directory and then
//! break one thing at a time, because "it runs" is only half the claim.

use lattice_vm::container::Container;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

const PROGRAM: &str = r#"pub fn main() -> u64 {
    let a = 20u64;
    let b = 22u64;
    a + b
}
"#;

fn manifest(name: &str, caps: &[&str]) -> String {
    let list = caps
        .iter()
        .map(|c| format!("\"{c}\""))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "[package]\nname = \"{name}\"\nedition = \"3.0.6\"\nkind = \"bin\"\n\n[capabilities]\nallowed = [{list}]\n"
    )
}

/// A project directory: `lat.toml` plus `add.lat`. Every command runs with it as
/// cwd, which is how `lat` finds a manifest.
fn project(tag: &str, caps: &[&str]) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("latb-{}-{}", std::process::id(), tag));
    std::fs::create_dir_all(&dir).unwrap();
    let name = format!("p{}", std::process::id() % 10_000);
    std::fs::write(dir.join("lat.toml"), manifest(&name, caps)).unwrap();
    std::fs::write(dir.join("add.lat"), PROGRAM).unwrap();
    dir
}

fn lat(dir: &Path, args: &[&str]) -> Output {
    Command::new(BIN)
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run lat")
}

fn code_and_text(o: &Output) -> (i32, String) {
    (
        o.status.code().unwrap_or(-1),
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ),
    )
}

#[test]
fn a_built_bundle_runs_the_program_it_carries() {
    let dir = project("run", &[]);
    let (code, text) = code_and_text(&lat(&dir, &["run", "add.lat"]));
    assert_eq!(code, 0, "{text}");
    assert_eq!(text.trim(), "42");

    let (code, text) = code_and_text(&lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    ));
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("core #"), "{text}");
    assert!(text.contains("lir #"), "{text}");

    // The container is a container: the file starts with the envelope, and the
    // payload begins with the version the format reserves (§11.4) followed by the
    // kind line of the LIR form — the same container either way (`D-95`).
    let bytes = std::fs::read(dir.join("add.latb")).unwrap();
    assert!(bytes.starts_with(b"LATB 3\n"), "envelope magic");
    let container = Container::parse(&bytes).expect("parse");
    // The kind line comes from the codec itself, not from a literal repeated here:
    // §11.4 fixes the version prefix, the producer defines the rest.
    assert!(container.payload.starts_with(b"FORMAT_VERSION=3\n"));
    assert!(
        container.payload[b"FORMAT_VERSION=3\n".len()..].starts_with(lattice_lir::payload::MAGIC),
        "payload kind"
    );
    assert!(container.sig.is_none());

    let (code, text) = code_and_text(&lat(&dir, &["run", "add.latb"]));
    assert_eq!(code, 0, "{text}");
    assert_eq!(
        text.trim(),
        "42",
        "a bundle answers what its source answers"
    );
}

#[test]
fn an_edited_payload_is_refused_rather_than_run() {
    // The bundle carries a program, not source, so "edited" means an edited
    // encoding. Two ways in, both refused: a program whose body no longer matches
    // the container's own `lir_hash` claim, and bytes that are not the canonical
    // spelling of any program.
    let dir = project("tamper", &[]);
    let (code, text) = code_and_text(&lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    ));
    assert_eq!(code, 0, "{text}");
    let bytes = std::fs::read(dir.join("add.latb")).unwrap();
    let mut container = Container::parse(&bytes).expect("parse");

    // Round-trip through the codec and change what the program computes. The
    // container keeps the old claim, so the loader must compare and refuse.
    let body = container
        .payload
        .strip_prefix(b"FORMAT_VERSION=3\n".as_slice())
        .expect("version prefix")
        .strip_prefix(lattice_lir::payload::MAGIC)
        .expect("kind line");
    let mut program = lattice_lir::payload::decode(body).expect("decode");
    program.functions[0].name = "add".into();
    let edited = lattice_lir::payload::encode(&program).expect("encode");
    let mut payload = b"FORMAT_VERSION=3\n".to_vec();
    payload.extend_from_slice(lattice_lir::payload::MAGIC);
    payload.extend_from_slice(&edited);
    container.payload = payload;
    std::fs::write(dir.join("add.latb"), container.encode()).unwrap();
    let (code, text) = code_and_text(&lat(&dir, &["check", "add.latb"]));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8001/LIR_MISMATCH"), "{text}");

    // A byte appended to the payload is not a second program either: the decoder
    // refuses trailing bytes, so one program has exactly one spelling.
    let mut container = Container::parse(&bytes).expect("parse");
    container.payload.push(0);
    std::fs::write(dir.join("add.latb"), container.encode()).unwrap();
    let (code, text) = code_and_text(&lat(&dir, &["check", "add.latb"]));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8001/PAYLOAD_CANON"), "{text}");

    // A payload cut in the middle is refused as unreadable, not run short.
    let mut container = Container::parse(&bytes).expect("parse");
    container.payload.truncate(container.payload.len() - 4);
    std::fs::write(dir.join("add.latb"), container.encode()).unwrap();
    let (code, text) = code_and_text(&lat(&dir, &["check", "add.latb"]));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8001/PAYLOAD"), "{text}");
}

#[test]
fn a_source_payload_from_an_older_producer_is_refused() {
    // No-legacy (D-126): the source payload form was removed. A bundle
    // whose payload is checked source instead of LIR is refused, not
    // re-derived through the frontend — `lat build --target lbc` writes
    // the only form there is.
    let dir = project("legacy", &[]);
    lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    );
    let bytes = std::fs::read(dir.join("add.latb")).unwrap();
    let mut container = Container::parse(&bytes).expect("parse");
    let mut payload = lattice_vm::container::PAYLOAD_VERSION.to_vec();
    payload.extend_from_slice(PROGRAM.as_bytes());
    container.payload = payload;
    std::fs::write(dir.join("add.latb"), container.encode()).unwrap();
    let (code, text) = code_and_text(&lat(&dir, &["run", "add.latb"]));
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("E8001/PAYLOAD"), "{text}");
}

#[test]
fn view_lir_reads_the_program_a_bundle_carries() {
    let dir = project("view", &[]);
    lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    );
    let (code, text) = code_and_text(&lat(&dir, &["view", "--lir", "add.latb"]));
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("fn main"), "{text}");
    let (code, source) = code_and_text(&lat(&dir, &["view", "--lir", "add.lat"]));
    assert_eq!(code, 0, "{source}");
    assert_eq!(text, source, "the payload's view is the source's view");
}

#[test]
fn a_command_that_reads_source_refuses_a_lir_bundle() {
    // `build` needs Core (the export table, the native shims) and a bundle has
    // none: it says so instead of emitting an artifact for an empty program.
    let dir = project("sourceonly", &[]);
    lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    );
    let (code, text) = code_and_text(&lat(
        &dir,
        &["build", "--target", "llvm-ir", "-o", "add.ll", "add.latb"],
    ));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8001/LATB_LIR"), "{text}");
}

#[test]
fn a_claim_that_does_not_match_its_lir_is_refused() {
    let dir = project("lirhash", &[]);
    lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    );
    let bytes = std::fs::read(dir.join("add.latb")).unwrap();
    let mut container = Container::parse(&bytes).expect("parse");
    // The Core hash stays right and only the LIR claim moves, so this fails on
    // exactly the `erase(core) == lir` obligation and not on the one above.
    container.claim.lir_hash = "00".repeat(32);
    std::fs::write(dir.join("add.latb"), container.encode()).unwrap();

    let (code, text) = code_and_text(&lat(&dir, &["run", "add.latb"]));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8001/LIR_MISMATCH"), "{text}");
}

#[test]
fn a_payload_from_another_producer_is_refused_rather_than_guessed() {
    let dir = project("version", &[]);
    lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    );
    let bytes = std::fs::read(dir.join("add.latb")).unwrap();
    let mut container = Container::parse(&bytes).expect("parse");
    container.payload = b"FORMAT_VERSION=2\npub fn main() -> u64 { 0u64 }".to_vec();
    std::fs::write(dir.join("add.latb"), container.encode()).unwrap();

    let (code, text) = code_and_text(&lat(&dir, &["run", "add.latb"]));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8001/LATB_VERSION"), "{text}");
}

#[test]
fn a_bundle_carries_its_own_capability_ceiling() {
    // Built where only `stdio` is allowed, then run where `net` is too: a `.latb`
    // is a portable artifact (§11.4 asks the mask to fit the manifest it runs
    // under, not that the manifests be equal), but its own mask is the ceiling, so
    // `--caps net` is refused even though this project would allow it.
    let a = project("capA", &["stdio"]);
    let b = project("capB", &["stdio", "net"]);
    lat(
        &a,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    );
    std::fs::copy(a.join("add.latb"), b.join("add.latb")).unwrap();

    let (code, text) = code_and_text(&lat(&b, &["run", "add.latb"]));
    assert_eq!(code, 0, "{text}");
    assert_eq!(text.trim(), "42", "a container travels with its program");
    let (code, text) = code_and_text(&lat(&b, &["run", "add.latb", "--caps", "stdio"]));
    assert_eq!(code, 0, "{text}");
    let (code, text) = code_and_text(&lat(&b, &["run", "add.latb", "--caps", "net"]));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8002/CAP_DENIED"), "{text}");
}

#[test]
fn check_reads_a_bundle_too() {
    // `check` is the "is this program accepted" question, and for a container the
    // answer includes the trust step. A broken bundle is therefore exit 1 here as
    // well, which is what makes `check` usable in a pipeline over artifacts.
    let dir = project("check", &[]);
    lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    );
    let (code, text) = code_and_text(&lat(&dir, &["check", "add.latb"]));
    assert_eq!(code, 0, "{text}");
    assert!(text.trim().is_empty(), "{text}");
}

#[test]
fn garbage_bytes_are_not_a_container() {
    let dir = project("garbage", &[]);
    std::fs::write(dir.join("junk.latb"), b"not a container at all").unwrap();
    let (code, text) = code_and_text(&lat(&dir, &["run", "junk.latb"]));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8001"), "{text}");
}

/// Indirect calls (D-93) have a payload form: a bundle whose program calls
/// through a `FnPtr` word is built, carried, and runs from the bundle with the
/// same answer the VM gives the source (`apply_twice(sq, 3)` = 101).
#[test]
fn an_indirect_call_has_a_payload_form_and_runs_from_the_bundle() {
    let src = "pub fn sq(x: u64) -> u64 { x * x }\n\n\
               pub fn apply_twice(f: FnPtr[u64], x: u64) -> u64 {\n\
               \x20 let a = f(x);\n\
               \x20 let b = f(a + 1u64);\n\
               \x20 b + 1u64\n\
               }\n\n\
               pub fn main() -> i64 {\n\
               \x20 apply_twice(sq, 3u64) as i64\n\
               }\n";
    let dir = project("indirect", &[]);
    std::fs::write(dir.join("add.lat"), src).unwrap();
    let (code, text) = code_and_text(&lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    ));
    assert_eq!(code, 0, "{text}");
    let (code, text) = code_and_text(&lat(&dir, &["run", "add.latb"]));
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("101"), "the bundle must answer 101: {text}");
}

/// The payload verifier applies the agreement rule to the decoded program: a
/// word that names a function the program does not contain is refused, not run.
#[test]
fn a_payload_whose_word_names_no_function_is_refused() {
    use lattice_lir::lir::LirInstr;
    let src = "pub fn sq(x: u64) -> u64 { x * x }\n\n\
               pub fn apply_twice(f: FnPtr[u64], x: u64) -> u64 {\n\
               \x20 let a = f(x);\n\
               \x20 let b = f(a + 1u64);\n\
               \x20 b + 1u64\n\
               }\n\n\
               pub fn main() -> i64 { apply_twice(sq, 3u64) as i64 }\n";
    let dir = project("ghost-word", &[]);
    std::fs::write(dir.join("add.lat"), src).unwrap();
    let (code, text) = code_and_text(&lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    ));
    assert_eq!(code, 0, "{text}");
    let bytes = std::fs::read(dir.join("add.latb")).unwrap();
    let container = Container::parse(&bytes).expect("parse");
    let body = container
        .payload
        .strip_prefix(b"FORMAT_VERSION=3\n".as_slice())
        .expect("version prefix")
        .strip_prefix(lattice_lir::payload::MAGIC)
        .expect("kind line");
    let mut program = lattice_lir::payload::decode(body).expect("decode");
    lattice_lir::payload::verify(body, &program).expect("the honest bundle verifies");

    let mut renamed = 0;
    for f in &mut program.functions {
        for r in &mut f.regions {
            for ins in &mut r.instrs {
                if let LirInstr::FnAddr { symbol, .. } = ins {
                    *symbol = "ghost".into();
                    renamed += 1;
                }
            }
        }
    }
    assert_eq!(renamed, 1, "the program takes one address");
    let edited = lattice_lir::payload::encode(&program).expect("encode");
    let err = lattice_lir::payload::verify(&edited, &program)
        .expect_err("a word naming no function must be refused");
    assert_eq!(err.subcode, Some("FNPTR_SIGNATURE"), "{}", err.message);
}
