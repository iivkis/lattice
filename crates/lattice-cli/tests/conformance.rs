//! `lat conformance --op-matrix all` (§11.4, §15.2): exit codes, the JSON
//! shape, and the rule that an unchecked side never reads as green.

use lattice_llvm::toolchain::Toolchain;
use std::process::Command;

/// The size of the matrix, pinned.
///
/// Arithmetic over the boundary classes accounted for 13266 cells; D-71 added the
/// comparison family (8/32/64-bit, signed and unsigned) and the shift family
/// (`0`, `1`, `bits-1` amounts), which is 684 more, and the fast mode adds the
/// reduction cells. D-13 then extended every float family to `f16` and `bf16`:
/// the float family (6165 cells per format), float→int casts (60), int→float
/// casts (18 per target) and the strict reductions (18), twice over — 12522
/// more strict cells, plus the fast-bound and γ samples for the two formats.
/// The numbers are pinned because "the matrix is green" means nothing if the
/// matrix shrank: a cell that quietly disappears is a check that stopped happening.
///
/// The D-11 audit (2026-12-30) added the families the matrix had never
/// enumerated — bitwise logic and `min`/`max`/`mid` rows in the int family,
/// the `negTrap`/`negNocheck` family, float→float casts and int→int casts:
/// +827 cells in both modes (27510 strict, 28434 fast).
const CELLS_STRICT: usize = 27510;
const CELLS_FAST: usize = 28434;

fn lat(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_lat"))
        .args(args)
        .output()
        .expect("lat runs")
}

#[test]
fn strict_matrix_is_green_only_when_llvm_is_available() {
    let o = lat(&["conformance", "--op-matrix", "all"]);
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(out.contains("0 failed"), "VM/LLVM mismatch: {out}");
    if Toolchain::detect().can_build_native() {
        assert_eq!(o.status.code(), Some(0), "{out}");
        assert!(
            out.contains(&format!("LLVM: {CELLS_STRICT} native cases compared")),
            "{out}"
        );
        assert!(out.contains("status: green"), "{out}");
    } else {
        assert_eq!(o.status.code(), Some(3), "{out}");
        assert!(out.contains("status: unchecked"), "{out}");
    }
}

#[test]
fn json_has_the_contract_fields() {
    let o = lat(&["conformance", "--op-matrix", "all", "--json"]);
    let out = String::from_utf8_lossy(&o.stdout).to_string();
    for key in [
        "\"command\":\"conformance\"",
        "\"op_matrix\":\"all\"",
        "\"fp_mode\":\"strict\"",
        "\"failed\":0",
        "\"failures\":[]",
    ] {
        assert!(out.contains(key), "missing {key} in {out}");
    }
    if Toolchain::detect().can_build_native() {
        assert!(out.contains("\"status\":\"green\""), "{out}");
        assert!(
            out.contains(&format!("\"native_checked\":{CELLS_STRICT}")),
            "{out}"
        );
        assert!(out.contains("\"unchecked\":[]"), "{out}");
        assert!(out.contains("\"aarch64_compiled\":true"), "{out}");
    } else {
        assert!(out.contains("\"status\":\"unchecked\""), "{out}");
        assert!(out.contains("\"native_checked\":0"), "{out}");
    }
}

#[test]
fn fast_mode_checks_reduction_gamma_and_llvm() {
    let o = lat(&["conformance", "--op-matrix", "all", "--fp-mode", "fast"]);
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(out.contains("0 failed"), "{out}");
    if Toolchain::detect().can_build_native() {
        assert_eq!(o.status.code(), Some(0), "{out}");
        assert!(
            out.contains(&format!("LLVM: {CELLS_FAST} native cases compared")),
            "{out}"
        );
        assert!(out.contains("status: green"), "{out}");
    } else {
        assert_eq!(o.status.code(), Some(3), "{out}");
        assert!(out.contains("status: unchecked"), "{out}");
        assert!(!out.contains("γ-bound sampling not run"), "{out}");
    }
}

#[test]
fn missing_clang_is_unchecked_not_a_failure() {
    let empty = lattice_tool::scratch::base()
        .join(format!("lat-conformance-empty-path-{}", std::process::id()));
    std::fs::create_dir_all(&empty).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_lat"))
        .args(["conformance", "--op-matrix", "all", "--json"])
        .env("PATH", &empty)
        .output()
        .unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    assert_eq!(o.status.code(), Some(3), "{out}");
    assert!(out.contains("\"status\":\"unchecked\""), "{out}");
    assert!(out.contains("\"failed\":0"), "{out}");
    assert!(out.contains("\"native_checked\":0"), "{out}");
    assert!(out.contains("\"aarch64_compiled\":false"), "{out}");
    assert!(out.contains("no clang on PATH"), "{out}");
    std::fs::remove_dir_all(empty).unwrap();
}

#[cfg(unix)]
#[test]
fn a_present_but_broken_clang_is_a_backend_failure() {
    use std::os::unix::fs::PermissionsExt;
    let dir = lattice_tool::scratch::base().join(format!(
        "lat-conformance-broken-clang-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let clang = dir.join("clang");
    std::fs::write(&clang, "#!/bin/sh\nif [ \"$1\" = \"-dumpmachine\" ]; then echo x86_64-unknown-linux-gnu; exit 0; fi\necho broken-clang >&2\nexit 1\n").unwrap();
    std::fs::set_permissions(&clang, std::fs::Permissions::from_mode(0o755)).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_lat"))
        .args(["conformance", "--op-matrix", "all", "--json"])
        .env("PATH", &dir)
        .output()
        .unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    assert_eq!(o.status.code(), Some(1), "{out}");
    assert!(out.contains("\"status\":\"red\""), "{out}");
    assert!(out.contains("\"native_checked\":0"), "{out}");
    assert!(out.contains("broken-clang"), "{out}");
    std::fs::remove_dir_all(dir).unwrap();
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
