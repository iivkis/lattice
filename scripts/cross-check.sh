#!/usr/bin/env bash
# The differential check itself (D-70): the same tests, two executors.
#
# `lat test --backend both` (the default) runs every `#[test]` in the VM and
# natively, compares the two verdicts, and reports `E5005/DIVERGENCE` when they
# differ. This script is the gate
# form of that: it runs `scripts/cross.lat`, requires every test to say
# `(vm == native)`, and reports an environment without a C compiler instead of
# claiming a comparison that did not happen.
#
# `scripts/native-check.sh` is a different question — "what can this host build" —
# and stays a smoke test.
#
#   scripts/cross-check.sh
#   LAT=target/debug/lat scripts/cross-check.sh
set -uo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
LAT=${LAT:-$root/target/debug/lat}

if [ ! -x "$LAT" ]; then
    echo "lat: MISSING — build it first: cargo build -p lattice-cli --bin lat" >&2
    exit 2
fi

out=$("$LAT" test "$root/scripts/cross.lat" --backend both 2>&1)
status=$?
echo "$out"

if printf '%s' "$out" | grep -q '^native: skipped'; then
    # Not a failure of the tool: this host cannot run native code at all, and the
    # report says so. The Rust tests (`--test cross`) cover the mechanism itself.
    echo "cross: comparison skipped on this host (no C compiler)"
    exit 0
fi

if [ "$status" -ne 0 ]; then
    echo "cross: FAILED — a test failed or the executors disagreed" >&2
    exit 1
fi

tests=$(printf '%s\n' "$out" | grep -c '^ok ')
agree=$(printf '%s\n' "$out" | grep -c '(vm == native)')
if [ "$tests" -eq 0 ] || [ "$tests" -ne "$agree" ]; then
    echo "cross: FAILED — $agree of $tests tests were compared" >&2
    exit 1
fi

echo "cross: $agree/$tests tests agree (vm == native)"
