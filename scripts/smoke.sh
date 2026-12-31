#!/usr/bin/env bash
# The smoke tier: the part of the gate that answers "did this edit break the
# compiler?" in seconds instead of minutes.
#
#   scripts/smoke.sh            # the tier, ~8 s warm on the 2-core sandbox
#   scripts/smoke.sh --list     # print what it covers and what it costs, run nothing
#
# Why a tier and not a faster gate. The full gate is 186 s warm on two cores, and
# the split is measured, not guessed: 130 s is the sum of the 119 test binaries
# *executing* (each CLI test spawns a `lat` process; six long poles are 82 s of
# it) and 74 s is rebuilding and relinking those binaries after a change to a
# low crate (13 s with `debug = 0`). Neither is overhead that a better runner
# removes: `lat check` is ~30 ms per invocation and a native leg spawns `clang`.
# A tier is the only honest way to get a five-second answer, so this is the tier,
# and it says exactly what it does not cover.
#
# What is in it, and why each target earns its place:
#
#   * every crate's unit tests (`--lib`): they cover the internals a gate cannot
#     reach from a `.lat` file, they are 1.4 s together, and they are where a
#     broken invariant shows up first;
#   * the gate's own bookkeeping (`docs`, `deviations`, `subcodes`): a new
#     diagnostic or a new record breaks these before anything else does, and
#     they cost 46 ms together;
#   * the invariants an edit breaks most often, one per area — `places` (regions
#     and borrowing), `buffers` (the `Vec`/`String` header, which is where the
#     last two cost mistakes surfaced), `par` (valued joins, VM == native),
#     `fnptr_value` (D-93 closures), `cost_bound` (the cost rule, D-135), and one
#     acceptance suite from `lat test` so the `.lat` path is exercised, not only
#     Rust;
#   * `fmt`, because a formatting drift is the one failure that is nobody's
#     intent and everybody's red row.
#
# What is *not* in it: `cli` (21.9 s), `reactor_driver` (15.7 s of real loopback
# sockets), `sim_fs` (14.5 s), `cli_inventory` (11.9 s), `stdlib_link` (10.3 s),
# the other 112 binaries (44 s), clippy (11 s), `audit-repo` (12 s), the
# conformance matrices, and `lat test --suite all` (45 s). Those are the full
# gate's job — `scripts/gates.sh` — and the difference is stated per target by
# `--list`.
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
export PATH="$HOME/.local/bin:$PATH"

list=0
[ "${1:-}" = "--list" ] && list=1

# Every crate's unit tests, in one `cargo test` call: cargo accepts repeated
# `-p`, and one invocation means one fingerprint check instead of eleven.
libs=(lattice-ast lattice-core lattice-parser lattice-lir lattice-chor
      lattice-diff lattice-runtime lattice-jit lattice-exec lattice-tool
      lattice-solver lattice-vm)

# The integration targets that earn a place in the tier (measured: 4.4 s).
integration=(docs deviations subcodes places buffers fnptr_value par cost_bound)

if [ "$list" -eq 1 ]; then
    echo "smoke tier (measured on the 2-core sandbox, warm target directory):"
    echo
    echo "  build            cargo build -p lattice-cli                      0.0 s"
    echo "  fmt              scripts/fmt-check.sh                            1.0 s"
    printf '  lib tests        %-40s 1.4 s\n' "${libs[*]}"
    printf '  integration      %-40s 4.7 s\n' "${integration[*]}"
    echo "  lat test         --suite 1                                       1.5 s"
    echo
    echo "not covered (full gate only):"
    echo "  cli 21.9 s · reactor_driver 15.7 s · sim_fs 14.5 s · cli_inventory 11.9 s"
    echo "  stdlib_link 10.3 s · 112 other binaries 44 s · clippy 11 s · audit-repo 12 s"
    echo "  conformance strict/fast · lat test --suite all (45 s)"
    exit 0
fi

# The tier's own verdict cache, one level coarser than `test-parallel.sh`'s:
# every input of every step is Rust source (`crates/**`, the manifests), so the
# hash of that tree is the whole key. A rerun with no edits answers in ~1 s;
# any edit to any crate invalidates it, which is exactly right — the tier's steps
# link the crates that changed.
cache_on=${SMOKE_CACHE:-1}
cache_dir="$root/target/smoke-cache"
mkdir -p "$cache_dir" 2>/dev/null || cache_on=0
if [ "$cache_on" = 1 ]; then
    key=$( { find crates -type f \( -name '*.rs' -o -name 'Cargo.toml' \) -print0 2>/dev/null \
               | sort -z | xargs -0 cat 2>/dev/null
             cat Cargo.toml Cargo.lock 2>/dev/null; } | sha256sum | cut -d' ' -f1 )
    if [ -f "$cache_dir/$key" ]; then
        echo "smoke: everything already passed for this tree ($key); nothing to run"
        echo "       SMOKE_CACHE=0 scripts/smoke.sh   # force a run"
        exit 0
    fi
fi

passed=0
failed=0
rows=()
run() {
    local name=$1
    shift
    local start end
    start=$(date +%s)
    if "$@" >"/tmp/smoke-$name.log" 2>&1; then
        status=ok
        passed=$((passed + 1))
    elif grep -q "self-contained linker" "/tmp/smoke-$name.log" 2>/dev/null; then
        # The npm toolchain ships no self-contained linker and says so; AGENTS.md
        # documents the flags. Retrying once with them turns "the environment is
        # wrong" into a pass instead of four red rows that look like code
        # failures (the same hint `gates.sh` prints).
        echo "    ($name: retrying with the documented linker flags)" >&2
        if RUSTFLAGS="${RUSTFLAGS:--C link-self-contained=no -C link-arg=-fuse-ld=bfd}" \
            "$@" >>"/tmp/smoke-$name.log" 2>&1; then
            status=ok
            passed=$((passed + 1))
        else
            status=FAILED
            failed=$((failed + 1))
        fi
    else
        status=FAILED
        failed=$((failed + 1))
    fi
    end=$(date +%s)
    rows+=("$(printf '%-22s %-7s %3ss' "$name" "$status" "$((end - start))")")
    echo "${rows[-1]}"
    if [ "$status" = FAILED ]; then
        echo "--- $name failed; tail of /tmp/smoke-$name.log ---" >&2
        tail -20 "/tmp/smoke-$name.log" >&2
    else
        rm -f "/tmp/smoke-$name.log"
    fi
}

start_all=$(date +%s)

# The CLI binary is what `lat test` runs below; on a warm tree this is instant.
run build cargo build --offline -p lattice-cli
run fmt bash scripts/fmt-check.sh

# `--test-threads=2` keeps the tier honest on a two-core box: more threads only
# make the per-target times noisier without shortening the wall clock.
lib_args=()
for crate in "${libs[@]}"; do
    lib_args+=(-p "$crate")
done
run "lib tests" cargo test --offline "${lib_args[@]}" --lib -- --test-threads=2

test_args=()
for target in "${integration[@]}"; do
    test_args+=(--test "$target")
done
run integration cargo test --offline -p lattice-cli "${test_args[@]}" -- --test-threads=2

# One acceptance suite, so the `.lat` path (front end, verifier, VM, native legs
# inside the suite) is exercised and not only the Rust API.
run "lat test" ./target/debug/lat test --suite 1

end_all=$(date +%s)
echo
echo "passed=$passed failed=$failed wall=$((end_all - start_all))s"
if [ "$failed" -eq 0 ] && [ "$cache_on" = 1 ]; then
    : >"$cache_dir/$key"
fi
[ "$failed" -eq 0 ]
