#!/usr/bin/env bash
# The Rust components this container is missing, assembled from npm.
#
#   scripts/rust-toolchain.sh          # path to the bin directory (installs once)
#   scripts/rust-toolchain.sh --export # `export PATH=…:` prefix, for eval
#
# The PyPI `rustc-bin` wheel gives `rustc` and `cargo` and nothing else: no
# `cargo-fmt`, no `cargo-clippy`, no rustup, and `static.rust-lang.org` is not
# reachable from this container. The same official distribution archives are
# published on npm — `rustc`, `rust-std`, `clippy`, `rustfmt` — so the missing
# half is four `npm pack` calls, cached in `$HOME/.cache/lattice-rust` and shared
# by every checkout. Measured 2026-12-27: `rustc 1.99.0`, `rustfmt 1.10.0-stable`,
# `clippy 0.1.99`; `cargo fmt --all -- --check` and
# `cargo clippy --workspace --all-targets -- -D warnings` both run off it.
#
# The pin has to be one release for all four: `clippy-driver` and `rustfmt` load
# `librustc_driver-<hash>.so` from the toolchain's `lib/`, so a clippy from one
# version and a rustc from another do not link up. 1.99.0 is the newest release
# published there; `cargo` stays the PyPI one, and `scripts/clippy-check.sh`
# keeps its own target directory so two compilers never share fingerprints.
#
# Exit 3 = "cannot assemble it here" (no npm, no registry); the caller reports
# the gate as `skipped` rather than as a pass.
set -u

version=${LATTICE_RUST_TOOLCHAIN:-1.99.0}
target=x86_64-unknown-linux-gnu
cache=${LATTICE_RUST_CACHE:-$HOME/.cache/lattice-rust}
toolchain=$cache/$version
bin=$toolchain/bin

if [ -x "$bin/rustc" ] && [ -x "$bin/clippy-driver" ] && [ -x "$bin/rustfmt" ]; then
    if [ "${1:-}" = "--export" ]; then
        printf 'export PATH=%s:$PATH' "$bin"
    else
        printf '%s\n' "$bin"
    fi
    exit 0
fi

if ! command -v npm >/dev/null 2>&1; then
    echo "rust-toolchain: npm not found — rustfmt/clippy unavailable" >&2
    exit 3
fi

stage=$cache/stage-$version
rm -rf "$stage" && mkdir -p "$stage" || exit 3
for component in rustc rust-std clippy rustfmt; do
    pkg="@toolchain-bin/$component-$version-$target"
    # `npm pack` fetches the published tarball and prints its name; a missing
    # registry or a missing version both land here.
    tarball=$(cd "$stage" && npm pack --silent "$pkg" 2>/dev/null | tail -1)
    if [ -z "$tarball" ] || [ ! -f "$stage/$tarball" ]; then
        echo "rust-toolchain: cannot fetch $pkg (no npm registry?)" >&2
        exit 3
    fi
    mkdir -p "$stage/$component" && tar xzf "$stage/$tarball" -C "$stage/$component" || exit 3
done

# Assemble the layout a toolchain has: `bin/` next to `lib/`, with `rustlib`
# carrying the standard library. The archives are the ones the installer uses,
# so they unpack into differently named directories — `rustc/`, `rustfmt-preview/`,
# `rust-std-x86_64-unknown-linux-gnu/` — and that is all this loop smooths over.
rm -rf "$toolchain" && mkdir -p "$bin" "$toolchain/lib" || exit 3
cp -a "$stage/rustc/package/rustc/bin/." "$bin/" || exit 3
cp -a "$stage/rustc/package/rustc/lib/." "$toolchain/lib/" || exit 3
cp -a "$stage/rust-std/package/rust-std-$target/lib/rustlib/." "$toolchain/lib/rustlib/" || exit 3
cp -a "$stage/clippy/package/clippy-preview/bin/." "$bin/" || exit 3
cp -a "$stage/rustfmt/package/rustfmt-preview/bin/." "$bin/" || exit 3
chmod +x "$bin"/* || exit 3

if ! "$bin/rustc" --version >/dev/null 2>&1 || ! "$bin/clippy-driver" --version >/dev/null 2>&1; then
    echo "rust-toolchain: the assembled toolchain does not run" >&2
    exit 3
fi

rm -rf "$stage"
if [ "${1:-}" = "--export" ]; then
    printf 'export PATH=%s:$PATH' "$bin"
else
    printf '%s\n' "$bin"
fi
