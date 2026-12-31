#!/usr/bin/env bash
# Wall-clock comparison of the two executors on the same programs: the VM
# (`lat run`) against the native backend (`lat build --target llvm`, then the
# executable directly). Every benchmark is a `.lat` file in this directory that
# takes its workload size as its entry argument, prints its answer and returns
# `()`, so both sides are the same program and the same question.
#
#   scripts/bench/run.sh                  all benchmarks, 5 repetitions each
#   scripts/bench/run.sh --repeat 1       one repetition (coarse, quick)
#   scripts/bench/run.sh --only vec,deque
#   scripts/bench/run.sh --lat target/debug/lat
#   scripts/bench/run.sh --keep           keep the build directory and print it
#
# What is measured
#
#   vm total       `lat run f.lat --arg N` end to end: front end, verifier, VM.
#   vm work        the same minus `lat run f.lat --arg 1` — i.e. the loop, not
#                  the toolchain and process start-up.
#   native total   the executable `lat build --target llvm` produced, run as
#                  `./f N`; its printed answer must equal the VM's, byte for byte.
#   native work    the same minus `./f 1`.
#   native -O2     the same program relinked from the emitted `.ll` with
#                  `clang -O2`. `lat build` did not pass clang any `-O` flag
#                  until 2026-12-28, so the shipped executable used to be
#                  clang's `-O0` output and this column answered "how much of the
#                  gap is the missing optimizer" (`docs/perf/BENCH.md` §2.12). The
#                  driver now passes `-O2` (DEVIATIONS D-94), so this column and
#                  the shipped one should agree: the column is a cheap guard that
#                  the flag stays, and the `-O0` numbers in the docs are history.
#
# Every command is run `--repeat` times and the **minimum** wall clock is kept:
# a minimum is the least noisy estimator on a shared machine (the maximum is an
# interrupt, the mean is the interrupt smeared over the runs). Native runs that
# finish in under 20 ms are batched — the batch is timed and divided — because a
# single run would otherwise be all process start-up.
#
# A benchmark whose two executors disagree, or that either side refuses to run,
# is printed as FAIL and the script exits non-zero: a wrong answer is not a slow
# answer.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)

repeat=5
only=
keep=0
lat=${LAT:-}
work=

usage() {
    sed -n '2,/^set -uo pipefail$/p' "$0" | sed 's/^# \{0,1\}//' | sed '$d'
    exit "${1:-0}"
}

while (($#)); do
    case $1 in
    --repeat)
        repeat=${2:-}
        shift 2 || usage 1
        ;;
    --only)
        only=${2:-}
        shift 2 || usage 1
        ;;
    --lat)
        lat=${2:-}
        shift 2 || usage 1
        ;;
    --keep)
        keep=1
        shift
        ;;
    -h | --help) usage 0 ;;
    *)
        echo "unknown argument: $1" >&2
        usage 1
        ;;
    esac
done

if ! [[ $repeat =~ ^[1-9][0-9]*$ ]]; then
    echo "--repeat takes a positive integer" >&2
    exit 1
fi

# The toolchain under test. A debug build of `lat` is a debug build of the
# interpreter too: the VM numbers are ~30x worse, so the default prefers the
# release binary and says which one it used.
if [[ -z $lat ]]; then
    if [[ -x $root/target/release/lat ]]; then
        lat=$root/target/release/lat
    else
        lat=$root/target/debug/lat
    fi
fi
if [[ ! -x $lat ]]; then
    echo "no lat binary at $lat (cargo build --release -p lattice-cli)" >&2
    exit 1
fi

# name:size:units:what the loop does. `size` is the entry argument and `units`
# is how many times the measured operation runs inside it (for `fib` that is the
# number of calls, which is exponential in the argument). The sizes are picked so
# the VM spends ~0.1–1 s per benchmark; the ceilings that stop them from being
# larger — the VM's step budget, its arena, the native stack — are in
# docs/perf/BENCH.md and in each file's header.
BENCHES=(
    "arith:2000000:2000000:checked u64 add + compare per step"
    "fib:28:635621:recursive calls (2·fib(n)−1)"
    "vec:200000:200000:push to growth, then pop to empty"
    "vecset:200000:200000:write every element in place, then read them back"
    "deque:40000:40000:push_front (O(len)) then pop_back"
    "string:30000:30000:push_str of 8 bytes per step"
    "structure:700000:700000:a Copy struct rebuilt every step"
    "call:200000:200000:a loop that calls a function every step"
    "dom:20000:20000:walk a document of nodes twice"
)

if [[ -n $only ]]; then
    selected=()
    IFS=, read -ra wanted <<<"$only"
    for entry in "${BENCHES[@]}"; do
        name=${entry%%:*}
        for want in "${wanted[@]}"; do
            [[ $name == "$want" ]] && selected+=("$entry")
        done
    done
    if ((${#selected[@]} == 0)); then
        echo "--only matched no benchmark (have: ${BENCHES[*]%%:*})" >&2
        exit 1
    fi
    BENCHES=("${selected[@]}")
fi

if [[ -n ${EPOCHREALTIME:-} ]]; then
    now_us() {
        local t=${EPOCHREALTIME/./}
        echo $((10#$t))
    }
else
    now_us() { echo $(($(date +%s%N) / 1000)); }
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/lat-bench.XXXXXX") || exit 1
cleanup() {
    if ((keep)); then
        echo "build directory: $work"
    else
        rm -rf "$work"
    fi
}
trap cleanup EXIT

# The hosted runtime the driver embeds as a Rust string constant: relinking the
# emitted `.ll` at -O2 needs it, and `lat build` deletes its own copy. Extracted
# once, and only used when it compiles.
runtime=$work/hosted.c
if ! awk '/^const HOSTED_RUNTIME_C: &str = r#"/ { f = 1; print substr($0, index($0, "r#") + 3); next }
          f && /^"#;/ { exit }
          f { print }' "$root/crates/lattice-llvm/src/driver.rs" >"$runtime" 2>/dev/null ||
    [[ ! -s $runtime ]]; then
    : >"$runtime"
fi

# time_once <cmd…> — sets TIME_US and TIME_RC.
time_once() {
    local s e
    s=$(now_us)
    "$@" >"$work/out" 2>"$work/err"
    TIME_RC=$?
    e=$(now_us)
    TIME_US=$((e - s))
}

# best_us <k> <cmd…> — the minimum over k runs, microseconds; empty on failure.
best_us() {
    local k=$1 i best=0
    shift
    for ((i = 0; i < k; i++)); do
        time_once "$@"
        ((TIME_RC != 0)) && return 1
        ((best == 0 || TIME_US < best)) && best=$TIME_US
    done
    echo "$best"
}

# native_best_us <exe> <n> <k> — per-run microseconds; batches short runs.
native_best_us() {
    local exe=$1 n=$2 k=$3 one runs batch
    one=$(best_us "$k" "$exe" "$n") || return 1
    if ((one >= 20000)); then
        echo "$one"
        return 0
    fi
    runs=$((200000 / (one > 0 ? one : 1)))
    ((runs < 4)) && runs=4
    ((runs > 500)) && runs=500
    batch=$(best_us "$k" bash -c 'for ((i = 0; i < '"$runs"'; i++)); do "$0" "$1" || exit 1; done' \
        "$exe" "$n") || return 1
    echo $((batch / runs))
}

# fmt_ms <microseconds> — 1234567 → "1234.567"
fmt_ms() {
    local us=${1:-0}
    printf '%d.%03d' $((us / 1000)) $((us % 1000))
}

# ratio <a_us> <b_us> — how many times slower a is, or "<1" when a is faster.
ratio() {
    awk -v a="$1" -v b="$2" 'BEGIN {
        if (a <= 0) { print "0"; exit }
        if (b <= 0) { print ">1e6"; exit }
        r = a / b
        if (r < 10) printf "%.2fx", r
        else printf "%.0fx", r
    }'
}

printf 'lat: %s\n' "$lat"
case $lat in
*/release/*) printf 'build: release (optimized toolchain)\n' ;;
*) printf 'build: DEBUG — the VM numbers below are ~30x worse than a release build\n' ;;
esac
printf 'repetitions: %d per command, minimum wall clock\n\n' "$repeat"

printf '%-10s %9s %12s %12s %13s %13s %10s %12s %10s %s\n' \
    bench n 'vm total' 'vm work' 'native total' 'native work' 'vm/native' \
    'native -O2' 'vm/O2' answer

failed=0
rows=0
for entry in "${BENCHES[@]}"; do
    IFS=: read -r name n units blurb <<<"$entry"
    file=$here/$name.lat
    rows=$((rows + 1))

    # 1. Both executors, same bytes. Every benchmark prints its answer and
    # returns `()`, so the exit status is a real success signal on both sides
    # (a native `main` returning `i64` puts the answer in the exit status, which
    # makes a crash at 139 indistinguishable from an answer of 139 — the printed
    # line is the only unambiguous artifact).
    if ! time_once "$lat" run "$file" --arg "$n"; then
        printf '%-10s %9s %s\n' "$name" "$n" \
            "FAIL: the VM refused it: $(cat "$work/out" "$work/err" 2>/dev/null | grep -v '^$' | head -1)"
        failed=$((failed + 1))
        continue
    fi
    vm_total=$TIME_US
    cp "$work/out" "$work/vm.out"
    if [[ ! -s $work/vm.out ]]; then
        printf '%-10s %9s %s\n' "$name" "$n" "FAIL: the VM printed no answer"
        failed=$((failed + 1))
        continue
    fi

    build_start=$(now_us)
    if ! "$lat" build "$file" --target llvm -o "$work/$name" >"$work/build.log" 2>&1; then
        printf '%-10s %9s %s\n' "$name" "$n" "FAIL: lat build failed: $(tail -1 "$work/build.log")"
        failed=$((failed + 1))
        continue
    fi
    build_us=$(($(now_us) - build_start))

    if ! time_once "$work/$name" "$n" || ! cmp -s "$work/vm.out" "$work/out"; then
        printf '%-10s %9s %s\n' "$name" "$n" \
            "FAIL: native exit $TIME_RC, output $(head -1 "$work/out" 2>/dev/null || echo '<none>') vs VM $(head -1 "$work/vm.out")"
        failed=$((failed + 1))
        continue
    fi
    answer=$(head -1 "$work/vm.out")

    # 2. The same `.ll` at -O2, when the hosted runtime extraction worked.
    o2_exe=
    o2_total=
    if [[ -s $runtime && -s $work/$name.ll ]]; then
        if clang -O2 "$work/$name.ll" "$runtime" -o "$work/$name.o2" 2>/dev/null; then
            if time_once "$work/$name.o2" "$n" && cmp -s "$work/vm.out" "$work/out"; then
                o2_exe=$work/$name.o2
                o2_total=$TIME_US
            fi
        fi
    fi

    # 3. Timings. The `--arg 1` run is the same command with no work in it.
    vm_base=$(best_us "$repeat" "$lat" run "$file" --arg 1) || vm_base=
    native_total=$(native_best_us "$work/$name" "$n" "$repeat") || native_total=
    native_base=$(native_best_us "$work/$name" 1 "$repeat") || native_base=
    o2_base=
    [[ -n $o2_exe ]] && { o2_base=$(native_best_us "$o2_exe" 1 "$repeat") || o2_base=; }

    if [[ -z $vm_base || -z $native_total || -z $native_base ]]; then
        printf '%-10s %9s %s\n' "$name" "$n" "FAIL: a timed run did not exit cleanly"
        failed=$((failed + 1))
        continue
    fi

    vm_work=$((vm_total - vm_base))
    ((vm_work < 0)) && vm_work=0
    native_work=$((native_total - native_base))
    ((native_work < 0)) && native_work=0

    if [[ -n $o2_exe && -n ${o2_base:-} ]]; then
        o2_work=$((o2_total - o2_base))
        ((o2_work < 0)) && o2_work=0
        o2_work_text=$(fmt_ms "$o2_work")' ms'
        o2_ratio=$(ratio "$vm_work" "$o2_work")
    else
        o2_work_text='n/a'
        o2_ratio='n/a'
    fi

    printf '%-10s %9s %9s ms %8s ms %10s ms %9s ms %10s %10s %10s %s\n' \
        "$name" "$n" "$(fmt_ms "$vm_total")" "$(fmt_ms "$vm_work")" \
        "$(fmt_ms "$native_total")" "$(fmt_ms "$native_work")" \
        "$(ratio "$vm_work" "$native_work")" "$o2_work_text" "$o2_ratio" \
        "$answer"
    printf '    %-42s %8s µs of VM work per unit, %8s µs natively, `lat build` %s ms\n' \
        "$blurb" \
        "$(awk -v u="$vm_work" -v k="$units" 'BEGIN { printf "%.3f", u / k }')" \
        "$(awk -v u="$native_work" -v k="$units" 'BEGIN { printf "%.3f", u / k }')" \
        "$(fmt_ms "$build_us")"
done

cat <<'EOF'

How to read this
  * "work" is total minus the same command at `--arg 1`, so the ratio compares
    the loops, not process start-up or the front end.
  * every benchmark prints its answer and returns `()`; the harness compares the
    bytes and requires exit 0 on both sides, so a refusal, a disagreement or a
    crash is a FAIL and never a fast answer.
  * the VM is an interpreter over LIR values; native is clang-compiled IR. They
    are not supposed to be in the same league, only to agree on the answer.
  * the shipped native executable is clang's default (`-O0`): `lat build`
    passes no `-O` flag. The `-O2` column relinks the same `.ll` with the
    runtime the driver embeds, so it is what the native backend *could* reach
    today, not what it produces.
  * three ceilings set the sizes, and all three are part of the answer: the VM's
    step budget (10 M steps), the VM's 8 MiB bump arena (never reused, so
    `vec`/`deque` stop at 262 144 elements and `string` at ~262 144 appends), and
    the native stack — a loop that builds an aggregate allocates an `alloca` per
    iteration at `-O0` and dies at ~131 000 (DEVIATIONS D-91).
  * docs/perf/BENCH.md explains the measurements and the two defects found by
    measuring (D-90, D-91). Benchmarks are not part of the language: SPEC §15
    defers them, so this is a comparison tool, not a language feature.
EOF

if ((failed)); then
    printf '\n%d of %d benchmarks FAILED\n' "$failed" "$rows"
    exit 1
fi
