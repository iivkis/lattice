#!/usr/bin/env bash
# The workspace tests, with the test *binaries* run in parallel.
#
#   scripts/test-parallel.sh                 # everything, jobs = cores
#
# Heavy by construction (97 s cold, 6 s when every verdict is cached): CI runs it
# (`ci.yml`), locally `scripts/gates.sh --smoke` is the sanctioned tier (D-137).
#   LAT_TEST_JOBS=4 scripts/test-parallel.sh # more binaries at once
#   LAT_TEST_THREADS=1 scripts/test-parallel.sh
#   scripts/test-parallel.sh --list          # print the plan, run nothing
#
# Why this exists (measured 2026-12-31, 2-core sandbox):
#
# `cargo test --workspace --all-targets` runs test **binaries one at a time** and
# only parallelises the tests *inside* one binary (libtest threads). This
# workspace has 118 test targets and the slowest of them is not CPU-bound at all:
# `reactor_driver` waits on loopback sockets (2 000 partial-header connections
# after D-138 item 1, was 10 000), while `cli` and `stdlib_link` spawn many
# short `lat` processes. Serial execution therefore
# leaves the machine idle for most of the run and sums the long poles instead of
# overlapping them. Running the binaries concurrently is the same observation the
# nextest benchmarks make (2–3.8× on workspaces with many test binaries), done
# here without an external runner: this repository takes no third-party
# dependencies, and `cargo install cargo-nextest` is not available offline.
#
# Two things make concurrency safe here, and both are properties the tests
# already have: scratch directories are keyed by `std::process::id()`
# (`lattice_tool::scratch`), and the only real sockets are bound on ports taken
# from a per-process counter (`reactor_driver::next_port`). The one shared
# resource is the native cross-compile cache (`$TMPDIR/lat-cross-cache`), which is
# content-addressed and written through a temporary file and `rename` for that
# reason.
#
# Each binary runs with the CWD Cargo would give it — the *package* directory,
# not the workspace root — because the tests that shell out to `scripts/…` or
# `corpus/…` rely on it.
#
# Exit: 0 when every target passed, 1 when one failed, 3 when the build failed
# (the runner has nothing to run). Per-target wall time is printed as it
# finishes, so the profile is the log.
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
export PATH="$HOME/.local/bin:$PATH"

jobs=${LAT_TEST_JOBS:-}
threads=${LAT_TEST_THREADS:-}
list_only=0
clear_cache=0
for arg in "$@"; do
    case "$arg" in
        --list) list_only=1 ;;
        --clear-cache) clear_cache=1 ;;
        --jobs=*) jobs=${arg#--jobs=} ;;
        --threads=*) threads=${arg#--threads=} ;;
        *) echo "test-parallel: unknown argument \`$arg\`" >&2; exit 2 ;;
    esac
done
cores=$(nproc 2>/dev/null || echo 2)
# Measured on the 2-core sandbox (warm `target/`, 117 targets): serial 115 s;
# two binaries x two threads 91 s; four binaries x one thread **79 s** and 141 s
# of CPU (1.8 of 2 cores busy); six binaries x one thread 88 s **and 276 s of
# CPU** — past the core count the loopback tests retry more and the extra work
# shows up as CPU, not as a shorter wall. Hence two binaries per core, one thread
# each: the parallelism that pays here is *between* targets, not inside them.
jobs=${jobs:-$((cores * 2))}
threads=${threads:-1}
per_target_timeout=${LAT_TEST_TIMEOUT:-240}

# The verdict cache (D-137). A target's result depends on the bytes of its
# executable and on how it is invoked — nothing else: the compiler, the fixtures
# and the tests are all *inside* that binary, so its hash is the whole input. A
# target whose exact binary already passed is skipped; a failure is never
# cached, so a red test always runs again.
#
# What this buys, and what it does not: a rerun with no edits costs ~1 s instead
# of ~97 s (the frequent "did that flake?" run, and the whole gate when nothing
# changed). It buys **nothing** after an edit to a compiler crate: every binary
# is relinked, every hash changes, everything runs. The lever for that case is
# the build profile (`debug = "line-tables-only"`, 74 s -> 17 s) and less work,
# not a cache.
#
#   LAT_TEST_CACHE=0 scripts/test-parallel.sh     # no cache at all
#   scripts/test-parallel.sh --clear-cache        # forget every verdict
cache_on=${LAT_TEST_CACHE:-1}
cache_dir=${LAT_TEST_CACHE_DIR:-$root/target/test-cache}
[ "$clear_cache" = 1 ] && rm -rf "$cache_dir"
mkdir -p "$cache_dir" 2>/dev/null || cache_on=0

# One build, one list. `--message-format=json` is how Cargo names the binaries it
# just built; the text output would have to be scraped and differs between
# versions.
artifacts=$(mktemp -t lat-tests-XXXXXX.jsonl) || exit 1
log=$(mktemp -d -t lat-testlog-XXXXXX) || exit 1
trap 'rm -f "$artifacts"; rm -rf "$log"' EXIT

# `jq` reads Cargo's `--message-format=json`; without it there is no list of
# binaries to spread over the pool. Rather than fail, fall back to what this
# script replaces: one binary at a time, by Cargo itself.
if ! command -v jq >/dev/null 2>&1; then
    echo "test-parallel: no jq — running cargo test serially instead" >&2
    exec cargo test --workspace --offline --all-targets --no-fail-fast
fi

echo "test-parallel: building every target (cargo test --no-run)"
if ! cargo test --workspace --offline --all-targets --no-run \
    --message-format=json >"$artifacts" 2>"$log/build.err"; then
    tail -40 "$log/build.err" >&2
    echo "test-parallel: the build failed" >&2
    exit 3
fi

# (name, executable, package directory), deduplicated: one source file can be
# built for several targets, and an executable is run once.
plan=$(
    jq -r 'select(.reason == "compiler-artifact" and .executable != null
                  and .profile.test == true)
           | [(.target.name), .executable, (.manifest_path | sub("/Cargo.toml$"; ""))]
           | @tsv' "$artifacts" | sort -u
)
count=$(printf '%s\n' "$plan" | grep -c . || true)
if [ "$count" -eq 0 ]; then
    echo "test-parallel: no test binaries were built" >&2
    exit 3
fi

# The long poles go first: they are the ones whose wall time is mostly waiting
# (`reactor_driver` is 4 s of CPU out of 26 s), so starting them early is what
# lets the CPU-bound targets run underneath. Everything else follows.
first="reactor_driver cli cli_inventory stdlib_link sim_fs ghost_soundness lat"
ordered=$(
    for name in $first; do
        printf '%s\n' "$plan" | awk -F'\t' -v n="$name" '$1 == n'
    done
    printf '%s\n' "$plan" | awk -F'\t' -v list=" $first " 'index(list, " " $1 " ") == 0'
)

if [ "$list_only" -eq 1 ]; then
    printf '%s\n' "$ordered" | awk -F'\t' '{printf "%-28s %s\n", $1, $2}'
    echo "test-parallel: $count targets, jobs=$jobs, threads=$threads"
    exit 0
fi

# The pool. Each worker runs one binary and writes `<name>.out` / `<name>.code`;
# `wait -n` keeps exactly `jobs` of them alive.
run_one() {
    local name=$1 exe=$2 dir=$3
    local start end key=""
    start=$(date +%s.%N)
    if [ "$cache_on" = 1 ]; then
        key=$( { sha256sum <"$exe"; printf '%s %s %s\n' "$threads" "$dir" "${LAT_TEST_CACHE_TAG:-}"; } \
                | sha256sum | cut -d' ' -f1 )
        if [ -f "$cache_dir/$key" ]; then
            printf '0\n' >"$log/$name.code"
            awk -v n="$name" 'BEGIN { printf "%7.2fs  %-28s %s\n", 0, n, "cached" }'
            return
        fi
    fi
    ( cd "$dir" && timeout "$per_target_timeout" "$exe" --test-threads "$threads" ) \
        >"$log/$name.out" 2>&1
    local code=$?
    end=$(date +%s.%N)
    printf '%s\n' "$code" >"$log/$name.code"
    if [ -n "$key" ] && [ "$code" = 0 ]; then
        : >"$cache_dir/$key"
    fi
    awk -v s="$start" -v e="$end" -v n="$name" -v c="$code" \
        'BEGIN { printf "%7.2fs  %-28s %s\n", e - s, n, (c == 0 ? "ok" : "FAILED " c) }'
}

start_all=$(date +%s.%N)
running=0
failures=0
names=""
while IFS=$'\t' read -r name exe dir; do
    [ -n "${name:-}" ] || continue
    names="$names $name"
    run_one "$name" "$exe" "$dir" &
    running=$((running + 1))
    if [ "$running" -ge "$jobs" ]; then
        wait -n || true
        running=$((running - 1))
    fi
done <<EOF
$ordered
EOF
wait || true
end_all=$(date +%s.%N)

for name in $names; do
    code=$(cat "$log/$name.code" 2>/dev/null || echo missing)
    if [ "$code" != "0" ]; then
        failures=$((failures + 1))
        echo "--- $name (exit $code)"
        tail -40 "$log/$name.out"
    fi
done

awk -v s="$start_all" -v e="$end_all" -v n="$count" -v f="$failures" -v j="$jobs" -v t="$threads" \
    'BEGIN { printf "\ntest-parallel: %d targets, %d failed, jobs=%d threads=%d, wall %.1fs\n", n, f, j, t, e - s }'
[ "$failures" -eq 0 ] || exit 1
