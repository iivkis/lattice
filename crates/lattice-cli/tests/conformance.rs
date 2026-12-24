//! `lat conformance --op-matrix all` (§11.4, §15.2): exit codes, the JSON
//! shape, and the rule that an unchecked side never reads as green.

use std::process::Command;

fn lat(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_lat"))
        .args(args)
        .output()
        .expect("lat runs")
}

#[test]
fn matrix_passes_but_is_not_claimed_green_without_llvm() {
    let o = lat(&["conformance", "--op-matrix", "all"]);
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(
        out.contains("0 failed"),
        "VM disagrees with reference: {out}"
    );
    // No clang on this host: the gate is unchecked, exit 3, never 0.
    assert_eq!(o.status.code(), Some(3), "{out}");
    assert!(out.contains("status: unchecked"), "{out}");
}

#[test]
fn json_has_the_contract_fields() {
    let o = lat(&["conformance", "--op-matrix", "all", "--json"]);
    let out = String::from_utf8_lossy(&o.stdout).to_string();
    for key in [
        "\"command\":\"conformance\"",
        "\"op_matrix\":\"all\"",
        "\"fp_mode\":\"strict\"",
        "\"status\":\"unchecked\"",
        "\"failed\":0",
        "\"failures\":[]",
    ] {
        assert!(out.contains(key), "missing {key} in {out}");
    }
}

#[test]
fn fast_mode_is_never_green() {
    let o = lat(&["conformance", "--op-matrix", "all", "--fp-mode", "fast"]);
    let out = String::from_utf8_lossy(&o.stdout);
    assert_eq!(o.status.code(), Some(3), "{out}");
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(err.contains("γ-bound"), "{err}");
}

#[test]
fn bad_arguments_are_usage_errors() {
    assert_eq!(lat(&["conformance"]).status.code(), Some(2));
    assert_eq!(
        lat(&["conformance", "--op-matrix", "some"]).status.code(),
        Some(2)
    );
    assert_eq!(
        lat(&["conformance", "--op-matrix", "all", "--fp-mode", "wild"])
            .status
            .code(),
        Some(2)
    );
}
