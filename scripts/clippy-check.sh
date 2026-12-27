#!/usr/bin/env bash
# `cargo clippy --workspace --all-targets -- -D warnings`, ditto.
#
#   scripts/clippy-check.sh   # the same findings CI reports, 3 = no clippy here
#
# Same hole as `scripts/fmt-check.sh`: no `cargo-clippy` in the PyPI wheel. The
# assembled toolchain (npm, 1.99.0) carries `clippy-driver` and `cargo-clippy`,
# and `clippy-driver` is a compiler of its own — so it gets its own target
# directory. Sharing one with the PyPI rustc would have two compilers fight over
# each other's fingerprints.
#
# The version is pinned, and CI runs current stable: if the two ever disagree,
# CI is right. A newer lint that 1.99.0 does not have yet cannot show up here.
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
export PATH="$HOME/.local/bin:$PATH"

if cargo clippy --version >/dev/null 2>&1; then
    exec cargo clippy --workspace --offline --all-targets -- -D warnings
fi

if ! bin=$(bash scripts/rust-toolchain.sh) || [ -z "${bin:-}" ]; then
    echo "clippy: no cargo-clippy and no npm toolchain — lints not checked" >&2
    exit 3
fi

export CARGO_TARGET_DIR=${LATTICE_CLIPPY_TARGET:-$HOME/.cache/lattice-clippy-target}
PATH=$bin:$PATH exec cargo clippy --workspace --offline --all-targets -- -D warnings
