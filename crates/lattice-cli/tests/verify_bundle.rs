//! `lat verify-bundle` (§11.4, §15.2): the trust step of a `.latb` container.
//!
//! The bundles here are built with the same container code the VM uses, signed
//! with a fixed Ed25519 key, written to disk and checked by the CLI. Scope:
//! the signature against `--trusted-pubkey`, or the refusal that applies when
//! no key and no TCB verifier exist. The capability-against-manifest step is
//! not part of this command (DEVIATIONS D-38).

use lattice_vm::container::{Claim, Container};
use lattice_vm::ed25519::SecretKey;
use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[String]) -> Output {
    let flags: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
    lattice_tool::driver::with_driver(BIN, |d| {
        d.run(&flags, &[], None).into_output()
    })
}

fn claim() -> Claim {
    Claim {
        canonical_hash: "aa".into(),
        lir_hash: "bb".into(),
        manifest_hash: "cc".into(),
        caps: vec!["sql".into()],
        has_bundle: true,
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
    assert!(
        text.contains("PCC_UNAVAILABLE") || text.contains("TCB"),
        "{text}"
    );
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
