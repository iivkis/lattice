#!/usr/bin/env bash
# `cargo fmt --all -- --check`, with the rustfmt this container does not ship.
#
#   scripts/fmt-check.sh      # 0 = formatted, 1 = differs, 3 = no formatter here
#
# The PyPI `rustc-bin` wheel has no `cargo-fmt` and `static.rust-lang.org` is not
# reachable, so `scripts/rust-toolchain.sh` assembles rustfmt 1.10.0 from the npm
# distribution archives and this runs it exactly as Cargo would. A real
# `cargo fmt` wins when one exists: the assembled toolchain is a fallback.
#
# Exit 3 is "this environment cannot answer", which `scripts/gates.sh` reports as
# `skipped` rather than as a pass.
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
export PATH="$HOME/.local/bin:$PATH"

if cargo fmt --version >/dev/null 2>&1; then
    exec cargo fmt --all -- --check
fi

if ! bin=$(bash scripts/rust-toolchain.sh) || [ -z "${bin:-}" ]; then
    echo "fmt: no cargo-fmt and no npm toolchain — formatting not checked" >&2
    exit 3
fi

PATH=$bin:$PATH exec cargo fmt --all -- --check
