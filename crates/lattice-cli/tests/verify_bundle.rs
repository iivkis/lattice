//! `lat verify-bundle` (§11.4, §15.2): the trust step of a `.latb` container.
//!
//! The bundles here are built with the same container code the VM uses, signed
//! with a fixed Ed25519 key, written to disk and checked by the CLI. Scope:
//! the signature against `--trusted-pubkey`, and the §11.4 certificate TCB
//! step for LIR-form bundles — exercised on a real `lat build --target lbc`
//! artifact, whose receipts verify without any key (D-96). Without a key the
//! full §11.4 step also runs its capability mask against the manifest resolved
//! for the bundle (D-38).

use lattice_vm::container::{Claim, Container};
use lattice_vm::ed25519::SecretKey;
use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[String]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn claim() -> Claim {
    Claim {
        canonical_hash: "aa".into(),
        lir_hash: "bb".into(),
        manifest_hash: "cc".into(),
        caps: vec!["sql".into()],
        has_bundle: false,
    }
}

fn key(seed: u8) -> SecretKey {
    SecretKey([seed; 32])
}

fn write(name: &str, bytes: &[u8]) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-vb-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.latb"));
    std::fs::write(&p, bytes).unwrap();
    p
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn run(path: &std::path::Path, extra: &[String]) -> (i32, String) {
    let mut args = vec![
        "verify-bundle".to_string(),
        path.to_string_lossy().to_string(),
    ];
    args.extend_from_slice(extra);
    let o = lat(&args);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code().unwrap_or(-1), text)
}

#[test]
fn a_bundle_signed_by_the_trusted_key_is_accepted() {
    let sk = key(7);
    let mut c = Container::new(claim(), b"payload".to_vec());
    c.sign(&sk);
    let p = write("good", &c.encode());
    let (code, text) = run(&p, &["--trusted-pubkey".into(), hex(&sk.public_key().0)]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("trust established"), "{text}");
}

#[test]
fn a_bundle_signed_by_another_key_is_refused_with_e8001() {
    let mut c = Container::new(claim(), b"payload".to_vec());
    c.sign(&key(7));
    let p = write("foreign", &c.encode());
    let (code, text) = run(
        &p,
        &["--trusted-pubkey".into(), hex(&key(9).public_key().0)],
    );
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("E8001"), "{text}");
}

#[test]
fn a_payload_changed_after_signing_breaks_the_signature() {
    let sk = key(7);
    let mut c = Container::new(claim(), b"payload".to_vec());
    c.sign(&sk);
    c.payload = b"tampered".to_vec();
    let p = write("tampered", &c.encode());
    let (code, text) = run(&p, &["--trusted-pubkey".into(), hex(&sk.public_key().0)]);
    assert_ne!(code, 0, "{text}");
    assert!(
        text.contains("E8001") && text.contains("signature"),
        "{text}"
    );
}

#[test]
fn an_unsigned_bundle_without_a_key_is_refused_not_run() {
    let c = Container::new(claim(), b"payload".to_vec());
    let p = write("unsigned", &c.encode());
    let (code, text) = run(&p, &[]);
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("E8001"), "{text}");
}

#[test]
fn a_malformed_key_is_a_usage_error() {
    let c = Container::new(claim(), b"payload".to_vec());
    let p = write("badkey", &c.encode());
    let (code, text) = run(&p, &["--trusted-pubkey".into(), "xyz".into()]);
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("64 hex digits"), "{text}");
}

#[test]
fn garbage_bytes_are_not_a_bundle() {
    let p = write("garbage", b"not a container at all");
    let (code, _text) = run(&p, &[]);
    assert_ne!(code, 0);
}

/// A program whose checked `a + 1` is discharged (`requires a < 10`), so the
/// erased LIR carries a cert-claiming `addNocheck` and the bundle that must
/// justify it.
const PROGRAM: &str = "pub fn f(a: u64) -> u64\n  requires a < 10\n  eff() cost(time <= 2, work <= 2, mem = 0) { a + 1 }\n\npub fn main() -> u64\n  eff() cost(time <= 20, work <= 20, mem = 0) { f(5u64) + f(6u64) }\n";

fn build_lbc(name: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-vb-lbc-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lat"));
    std::fs::write(&src, PROGRAM).unwrap();
    let out = dir.join(format!("{name}.latb"));
    let o = lat(&[
        "build".into(),
        "--target".into(),
        "lbc".into(),
        "-o".into(),
        out.to_string_lossy().to_string(),
        src.to_string_lossy().to_string(),
    ]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stdout)
    );
    out
}

/// Flip one byte strictly inside the certificate section.
fn flip_cert_byte(bytes: &mut [u8]) {
    let at = bytes
        .windows(6)
        .position(|w| w == b"certs ")
        .expect("certs section present");
    let nl = at
        + bytes[at..]
            .iter()
            .position(|b| *b == b'\n')
            .expect("certs line ends");
    bytes[nl + 41] ^= 0xff;
}

#[test]
fn a_real_lbc_bundle_establishes_tcb_trust_without_a_key() {
    let p = build_lbc("certified");
    let (code, text) = run(&p, &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("Tcb"), "{text}");
}

#[test]
fn a_tampered_certificate_section_is_refused_without_a_key() {
    let p = build_lbc("certified-tampered");
    let mut bytes = std::fs::read(&p).unwrap();
    flip_cert_byte(&mut bytes);
    let p2 = write("certified-tampered-copy", &bytes);
    let (code, text) = run(&p2, &[]);
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("E8001"), "{text}");
}

#[test]
fn a_signed_certified_bundle_verifies_by_signature_and_certs_are_tamper_evident() {
    let built = build_lbc("certified-signed");
    let mut container =
        Container::parse(&std::fs::read(&built).unwrap()).expect("the built bundle parses");
    assert!(container.claim.has_bundle, "the producer writes receipts");
    let sk = key(11);
    container.sign(&sk);
    let p = write("certified-signed-copy", &container.encode());
    let (code, text) = run(&p, &["--trusted-pubkey".into(), hex(&sk.public_key().0)]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("Signature"), "{text}");

    let mut bytes = std::fs::read(&p).unwrap();
    flip_cert_byte(&mut bytes);
    let p2 = write("certified-signed-tampered", &bytes);
    let (code, text) = run(&p2, &["--trusted-pubkey".into(), hex(&sk.public_key().0)]);
    assert_ne!(code, 0, "{text}");
    assert!(
        text.contains("E8001") && text.contains("signature"),
        "{text}"
    );
}

fn project_with_caps(name: &str, allowed: &[&str]) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-vb-proj-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let list = allowed
        .iter()
        .map(|c| format!("\"{c}\""))
        .collect::<Vec<_>>()
        .join(", ");
    std::fs::write(
        dir.join("lat.toml"),
        format!(
            "[package]\nname = \"vb\"\nedition = \"3.0.6\"\n\n[capabilities]\nallowed = [{list}]\n"
        ),
    )
    .unwrap();
    std::fs::write(dir.join("prog.lat"), PROGRAM).unwrap();
    let out = dir.join("prog.latb");
    let o = lat(&[
        "build".into(),
        "--target".into(),
        "lbc".into(),
        "-o".into(),
        out.to_string_lossy().to_string(),
        dir.join("prog.lat").to_string_lossy().to_string(),
    ]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stdout)
    );
    dir
}

#[test]
fn the_capability_mask_is_checked_against_the_bundles_manifest() {
    // Built under a manifest allowing `sql`: the bundle declares it, the same
    // manifest resolves for the bundle, and the no-key step passes.
    let project = project_with_caps("allow-sql", &["sql"]);
    let bundle = project.join("prog.latb");
    let (code, text) = run(&bundle, &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("Tcb"), "{text}");

    // The same bundle under a manifest that allows nothing: the mask step
    // refuses it (E8002) even though the certificates check out.
    let other = lattice_tool::scratch::base().join(format!("lat-vb-deny-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&other);
    std::fs::create_dir_all(&other).unwrap();
    std::fs::write(
        other.join("lat.toml"),
        "[package]\nname = \"vb\"\nedition = \"3.0.6\"\n\n[capabilities]\nallowed = []\n",
    )
    .unwrap();
    let moved = other.join("prog.latb");
    std::fs::copy(&bundle, &moved).unwrap();
    let (code, text) = run(&moved, &[]);
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("E8002"), "{text}");

    // And outside any project the default manifest allows nothing either:
    // fail-closed, never trusted blind.
    let bare = lattice_tool::scratch::base().join(format!("lat-vb-bare-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&bare);
    std::fs::create_dir_all(&bare).unwrap();
    let stray = bare.join("prog.latb");
    std::fs::copy(&bundle, &stray).unwrap();
    let (code, text) = run(&stray, &[]);
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("E8002"), "{text}");
}
