#!/usr/bin/env bash
# The whole gate set in one run, with a per-step profile.
#
# The point of this script is *not* to be re-run after every edit: the full set
# is minutes, mostly `cargo test --workspace` (every CLI test spawns a `lat`
# process) and the two conformance matrices. Iterate with `--quick` (or with a
# single `cargo test -p … --test …` / one `lat run`), and run this once before a
# commit.
#
#   scripts/gates.sh            all gates (~2.5 minutes warm)
#   scripts/gates.sh --quick    the cheap subset (~15 s): build, fmt, clippy,
#                               VM unit tests, audit-repo, native-check
#
# The profile of the full run on this machine (2 cores, warm target directory),
# so the cost is not a surprise. After the suite runner was deduplicated and
# parallelised:
#
#   workspace tests    ~93 s   every CLI test spawns a `lat` process; the test
#                              binaries already run two at a time (`cargo test`
#                              defaults to one thread per core, which measures at
#                              the floor here: `--test-threads=1/2/4/8` on
#                              `--test derive` is 20.0/9.7/10.9/10.4 s)
#   semantic suites    ~23 s   was ~190 s before the runner deduplicated the
#                              targets: the 33 suites name 67 checks over 38
#                              distinct targets, so each target now runs once
#                              and the checks run on a pool of `LAT_SUITE_JOBS`
#                              workers (default: one per core, `1` = serial)
#   vm unit tests        ~7 s
#   cli-inventory        ~6 s
#   build                ~4 s
#   audit/native/cross/conformance/fmt   ≤ 2 s each
#
# A cold target directory adds the build: ~2 min for the workspace in debug.
# A run that is much slower than this is not the gate set — check for leftovers
# first (`ps -eo pid,etimes,pcpu,args --sort=-pcpu | head`). Two orphaned test
# binaries from a killed run have been observed holding both cores at 80 % and
# turning this script into a half-hour job with no failing row to show for it.
#
# What is *not* free: the two heavy steps run the same targets twice by design
# (`cargo test --workspace` for every target, then the §16 suites for their own
# evidence), and both saturate two cores, so overlapping them buys nothing. The
# remaining lever is building the tool at `opt-level = 1`, which makes each `lat`
# invocation ~3x faster (40 ms -> 14 ms on `scripts/vecbuf.lat`) but needs a
# separate profile and target directory, so it is not on by default.
#
# Targeted alternatives while iterating (what to reach for instead):
#   cargo test --offline -p lattice-vm --lib strbuf       # one module, < 1 s
#   cargo test --offline -p lattice-cli --test strings    # one test file
#   lat test --suite 16                                   # one acceptance suite
#   LAT_SUITE_JOBS=1 lat test --suite all                  # suites strictly in order
#   lat run /tmp/x.lat ; lat build /tmp/x.lat --target llvm -o /tmp/x.bin
#
# Exit status is 0 only if every step passed. Each step's row is printed as soon
# as the step ends, and the table is printed again at the end, so one run shows
# every failure instead of the first one — and a run in progress shows which step
# it is on.
#
# Every step runs under `timeout $GATE_TIMEOUT` (default 900 s). A step that
# exceeds it is a FAILED row that says so, because the alternative is what this
# script used to do: a hung test binary pins a core for half an hour, every later
# step measures the scheduler instead of the code, and the run looks slow rather
# than stuck. If a step does time out, look for its binary with
# `ps -eo pid,etimes,pcpu,args | sort -k3 -nr | head` before re-running: a killed
# runner can leave test processes behind, and they keep the cores busy.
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

skip=0

# Exit status 3 means "this environment cannot answer": the gate is reported as
# `skipped`, not as a pass and not as a failure. A green row for a tool that never
# executed would be a lie, and a red row for a tool that is simply not installed
# hides the rows that do mean something.
run() {
    local name=$1
    shift
    local log
    log=$(mktemp)
    local start end status rc row
    local limit=${GATE_TIMEOUT:-900}
    start=$(date +%s)
    timeout "$limit" "$@" >"$log" 2>&1
    rc=$?
    if [ "$rc" -eq 0 ]; then
        status=ok
        pass=$((pass + 1))
    elif [ "$rc" -eq 3 ]; then
        status=skipped
        skip=$((skip + 1))
    elif [ "$rc" -eq 124 ]; then
        status="TIMEOUT"
        fail=$((fail + 1))
        echo "--- $name exceeded ${limit}s and was killed ---" >&2
    else
        status=FAILED
        fail=$((fail + 1))
    fi
    end=$(date +%s)
    row=$(printf '%-34s %-7s %4ss' "$name" "$status" "$((end - start))")
    rows+=("$row")
    # Print as it happens: a run that is going to take six minutes should say
    # which minute it is in.
    echo "$row"
    if [ "$status" = FAILED ] || [ "$status" = TIMEOUT ]; then
        echo "--- $name failed; tail of $log ---" >&2
        tail -25 "$log" >&2
        # A missing linker flag looks like a code failure in every step at once,
        # so say which one it is instead of leaving five red rows to explain.
        if grep -q "self-contained linker" "$log"; then
            linker_hint=1
        fi
    else
        rm -f "$log"
    fi
}

# The CLI binary is shared by every step below, so build it once.
run "build (workspace)" cargo build --offline --workspace

# `cargo fmt` and `cargo clippy` are not in the PyPI wheel; these two scripts
# assemble the same components from npm (`scripts/rust-toolchain.sh`) and run
# them exactly as Cargo would, or say so with exit 3 when that is impossible.
run "fmt" bash scripts/fmt-check.sh
run "clippy -D warnings" bash scripts/clippy-check.sh
run "vm unit tests" cargo test --offline -p lattice-vm --lib

if [ "$quick" -eq 0 ]; then
    run "workspace tests" cargo test --workspace --offline --all-targets
fi

run "audit-repo" "$lat" audit-repo
run "native-check (vm == llvm)" bash scripts/native-check.sh
# The differential check proper (D-70): both executors on the same tests. It is
# cheap next to the workspace tests, and it is the step that would have caught D-69
# and does catch D-67 today.
run "cross (vm == native)" bash scripts/cross-check.sh

if [ "$quick" -eq 0 ]; then
    run "semantic suites" "$lat" test --suite all
    run "cli-inventory" bash scripts/cli-inventory.sh
    run "conformance strict" "$lat" conformance --op-matrix all --fp-mode strict
    run "conformance fast" "$lat" conformance --op-matrix all --fp-mode fast
fi

if [ "${linker_hint:-0}" = 1 ]; then
    cat >&2 <<'HINT'
hint: rustc could not find its self-contained linker (the npm toolchain has
none), so every `cargo` step fails for a reason that is not in the code. Export
the flags AGENTS.md documents and re-run:
  export RUSTFLAGS="-C link-self-contained=no -C link-arg=-fuse-ld=bfd"
HINT
fi

echo
echo "gate profile ($([ "$quick" -eq 1 ] && echo "quick" || echo "full")):"
printf '%s\n' "${rows[@]}"
echo
if [ "$skip" -gt 0 ]; then
    echo "skipped=$skip (this toolchain has no clippy: CI is the only place it runs)"
fi
echo "passed=$pass failed=$fail"
[ "$fail" -eq 0 ] || exit 1
