//! `lat build --target lbc` and `lat run x.latb` (§11.4, §15.2): the producer and
//! the consumer of the VM's own artifact.
//!
//! The bundle carries checked source, so the trust step re-derives every claim
//! from the program in hand: the checked Core (`canonical_hash`), the erased LIR
//! (`lir_hash`, the `erase(core) == lir` obligation), and the build authority
//! (`manifest_hash`). These tests build a bundle in a real project directory and
//! then break one thing at a time, because "it runs" is only half the claim.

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
    // payload begins with the version the format reserves (§11.4).
    let bytes = std::fs::read(dir.join("add.latb")).unwrap();
    assert!(bytes.starts_with(b"LATB 3\n"), "envelope magic");
    let container = Container::parse(&bytes).expect("parse");
    assert!(container.payload.starts_with(b"FORMAT_VERSION=3\n"));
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
fn an_edited_payload_is_refused_by_the_core_hash() {
    let dir = project("tamper", &[]);
    lat(
        &dir,
        &["build", "--target", "lbc", "-o", "add.latb", "add.lat"],
    );
    let mut bytes = std::fs::read(dir.join("add.latb")).unwrap();
    let at = bytes
        .windows(5)
        .position(|w| w == b"20u64")
        .expect("the literal is in the payload");
    bytes[at + 1] = b'1'; // 20 -> 21: same length, different program
    std::fs::write(dir.join("add.latb"), &bytes).unwrap();

    let (code, text) = code_and_text(&lat(&dir, &["run", "add.latb"]));
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E8001/CORE_MISMATCH"), "{text}");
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
