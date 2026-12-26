#!/usr/bin/env bash
# The whole gate set in one run, with a per-step profile.
#
# The point of this script is *not* to be re-run after every edit: the full set
# is minutes, mostly `cargo test --workspace` (every CLI test spawns a `lat`
# process) and the two conformance matrices. Iterate with `--quick` (or with a
# single `cargo test -p … --test …` / one `lat run`), and run this once before a
# commit.
#
#   scripts/gates.sh            all gates (~6-7 minutes)
#   scripts/gates.sh --quick    the cheap subset (~30 s): build, fmt, clippy,
#                               VM unit tests, audit-repo, native-check
#
# The profile of the full run on this machine, so the cost is not a surprise:
#
#   workspace tests   165 s   every CLI test spawns a `lat` process
#   semantic suites   201 s   33 acceptance suites, some compile to native
#   native-check       14 s
#   vm unit tests       7 s
#   cli-inventory       5 s
#   build/fmt/clippy/audit/conformance   < 3 s each
#
# Targeted alternatives while iterating (what to reach for instead):
#   cargo test --offline -p lattice-vm --lib strbuf       # one module, < 1 s
#   cargo test --offline -p lattice-cli --test strings    # one test file
#   lat test --suite 16                                   # one acceptance suite
#   lat run /tmp/x.lat ; lat build /tmp/x.lat --target llvm -o /tmp/x.bin
#
# Exit status is 0 only if every step passed. The table is printed even when a
# step fails, so one run shows every failure instead of the first one.
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1

export PATH="$HOME/.local/bin:$PATH"

quick=0
[ "${1:-}" = "--quick" ] && quick=1

lat=target/debug/lat
pass=0
fail=0
rows=()

run() {
    local name=$1
    shift
    local log
    log=$(mktemp)
    local start end status
    start=$(date +%s)
    if "$@" >"$log" 2>&1; then
        status=ok
        pass=$((pass + 1))
    else
        status=FAILED
        fail=$((fail + 1))
    fi
    end=$(date +%s)
    rows+=("$(printf '%-34s %-7s %4ss' "$name" "$status" "$((end - start))")")
    if [ "$status" = FAILED ]; then
        echo "--- $name failed; tail of $log ---" >&2
        tail -25 "$log" >&2
    else
        rm -f "$log"
    fi
}

# The CLI binary is shared by every step below, so build it once.
run "build (workspace)" cargo build --offline --workspace

run "fmt" cargo fmt --all -- --check
run "clippy -D warnings" cargo clippy --workspace --offline --all-targets -- -D warnings
run "vm unit tests" cargo test --offline -p lattice-vm --lib

if [ "$quick" -eq 0 ]; then
    run "workspace tests" cargo test --workspace --offline --all-targets
fi

run "audit-repo" "$lat" audit-repo
run "native-check (vm == llvm)" bash scripts/native-check.sh

if [ "$quick" -eq 0 ]; then
    run "semantic suites" "$lat" test --suite all
    run "cli-inventory" bash scripts/cli-inventory.sh
    run "conformance strict" "$lat" conformance --op-matrix all --fp-mode strict
    run "conformance fast" "$lat" conformance --op-matrix all --fp-mode fast
fi

echo
echo "gate profile ($([ "$quick" -eq 1 ] && echo "quick" || echo "full")):"
printf '%s\n' "${rows[@]}"
echo
echo "passed=$pass failed=$fail"
[ "$fail" -eq 0 ] || exit 1
