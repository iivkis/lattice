# LATTICE in a container — the host toolchain the repository needs, pinned.
#
# The workspace itself has no dependencies and builds offline, so the only reason
# to containerise it is what the *host* must provide: `lat build --target llvm`
# (and every differential VM/LLVM check, §11.2, D-05, D-11) needs clang and lld,
# and a reviewer should not have to install those by hand.
#
#   podman build -t lattice-dev:local .          # or: docker build ...
#   podman run --rm lattice-dev:local audit-repo --root /src
#   scripts/test-in-container.sh                 # fmt + build + test + audit
#
# The `test` stage runs the whole verification pipeline at image build time, so a
# failed build is a failed suite — the image cannot silently go stale.

# The *image* is the pin, not each `.deb`: Debian moves package versions, and a
# pinned `clang=…` would rot into an unbuildable file.
# hadolint global ignore=DL3008

ARG RUST_IMAGE=rust:1-bookworm

FROM ${RUST_IMAGE} AS toolchain

# clang/lld for the native backends (§11.2); gcc/libc for the C targets. The Rust
# side needs nothing: the workspace declares zero external crates.
RUN apt-get update \
 && apt-get install --no-install-recommends -y \
      clang \
      lld \
      llvm \
      gcc \
      libc6-dev \
      ca-certificates \
 && rm -rf /var/lib/apt/lists/*

# `pip`-style `cmd | grep` assertions below must fail the build, not the last
# command of the pipe.
SHELL ["/bin/bash", "-o", "pipefail", "-c"]

ENV CARGO_TERM_COLOR=never \
    RUST_BACKTRACE=1 \
    CARGO_NET_OFFLINE=true \
    LAT=/src/target/debug/lat

WORKDIR /src

# The workspace is dependency-free, so copying the sources *is* the build.
COPY . /src
RUN cargo build --workspace --all-targets

# --- the verification pipeline -------------------------------------------------
FROM toolchain AS test

# Deliberately three instructions, not one: fmt fails fastest and keeps the
# expensive test layer cached when only formatting changed.
# hadolint ignore=DL3059
RUN cargo fmt --all -- --check
# hadolint ignore=DL3059
RUN cargo test --workspace
# hadolint ignore=DL3059
RUN cargo run -q -p lattice-cli --bin lat -- audit-repo --root .

# --- the image a reviewer actually uses ---------------------------------------
FROM toolchain AS runtime

# A smoke test that fails if the image is broken. `scripts/native-check.sh` is
# the single place that states what the toolchain can do — it compiles emitted IR,
# builds and runs a native executable, and diffs one function against the VM
# (§11.4) — so the image asserts nothing the repository does not.
RUN cargo run -q -p lattice-cli --bin lat -- \
      run stdlib/std/numeric.lat --entry pow10 --arg 3 | grep -qx 1000 \
 && ./scripts/native-check.sh

# The binary lives outside `/src` on purpose: `scripts/test-in-container.sh run`
# and `shell` mount the host's sources over `/src`, which would otherwise shadow
# the very `lat` the image was built to provide.
RUN install -m 755 /src/target/debug/lat /usr/local/bin/lat

ENTRYPOINT ["/usr/local/bin/lat"]
CMD ["--help"]
