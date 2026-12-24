#!/usr/bin/env bash
# Build and run the verification pipeline in a container (§ podman/docker).
#
# Why: the workspace has no dependencies, but the *host* needs cargo, clang, lld
# and a libc to build the native targets and to run the differential checks
# (D-05, D-11). The image pins all of that, so "works on my machine" stops being
# an argument.
#
#   scripts/test-in-container.sh              # fmt + build + test + audit-repo
#   scripts/test-in-container.sh image        # build the runtime image
#   scripts/test-in-container.sh run run stdlib/std/numeric.lat --entry pow10 --arg 3
#   scripts/test-in-container.sh shell        # interactive, sources mounted
#   CONTAINER_RUNTIME=docker scripts/test-in-container.sh
#   LATTICE_MOUNT_OPTS=:Z scripts/test-in-container.sh run --help   # SELinux hosts
#
# The runtime is podman if present, else docker; `CONTAINER_RUNTIME` overrides.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
image=${LATTICE_IMAGE:-lattice-dev:local}
# SELinux hosts need `:Z` on the bind mount: LATTICE_MOUNT_OPTS=:Z
MOUNT_OPTS=${LATTICE_MOUNT_OPTS:-}

usage() {
    sed -n '2,17p' "$0" | sed 's/^# \{0,1\}//'
}

runtime=""
if [ -n "${CONTAINER_RUNTIME:-}" ]; then
    runtime=$CONTAINER_RUNTIME
else
    for candidate in podman docker; do
        if command -v "$candidate" >/dev/null 2>&1; then
            runtime=$candidate
            break
        fi
    done
fi

if [ -z "$runtime" ]; then
    cat >&2 <<'MSG'
error: no container runtime found — neither `podman` nor `docker` is on PATH.

The image is described in `Containerfile`; install a runtime and re-run:

  Debian/Ubuntu:  sudo apt-get install podman
  Fedora:         sudo dnf install podman
  macOS:          brew install podman && podman machine init && podman machine start

Or point this script at one explicitly:  CONTAINER_RUNTIME=/path/to/podman scripts/test-in-container.sh

Without a runtime the suite still runs natively (it needs only cargo):

  cargo fmt --all -- --check && cargo build --workspace --all-targets \
    && cargo test --workspace \
    && cargo run -q -p lattice-cli --bin lat -- audit-repo --root .
MSG
    exit 2
fi

cmd=${1:-verify}
[ $# -gt 0 ] && shift

case "$cmd" in
    verify)
        # The `test` stage *is* the pipeline: it fails the build if the suite fails.
        exec "$runtime" build -t "$image" --target test -f "$root/Containerfile" "$root"
        ;;
    image)
        exec "$runtime" build -t "$image" --target runtime -f "$root/Containerfile" "$root"
        ;;
    run)
        exec "$runtime" run --rm -v "$root":/src$MOUNT_OPTS -w /src "$image" "$@"
        ;;
    shell)
        exec "$runtime" run --rm -it -v "$root":/src$MOUNT_OPTS -w /src \
            --entrypoint /bin/bash "$image"
        ;;
    -h|--help|help)
        usage
        ;;
    *)
        echo "unknown command: $cmd" >&2
        usage >&2
        exit 2
        ;;
esac
