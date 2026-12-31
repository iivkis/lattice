#!/usr/bin/env bash
# Parity of the VM with a JavaScript engine on the same six programs.
#
#   scripts/bench/js.sh                      all six, 5 repetitions each
#   scripts/bench/js.sh --repeat 9 --only vec,fib
#   scripts/bench/js.sh --lat target/release/lat --node /usr/bin/node
#
# Why this comparison and not another. `scripts/bench/run.sh` compares the VM with
# the native backend, i.e. with `clang -O0` output — a *compiler*, which answers
# "how much is left to a static backend". This one compares it with a *JIT*, which
# answers a different question: on the same algorithm, in its own idiom, how far
# is an interpreter from an engine that optimises at run time? Node 22 is that
# engine; the six `.js` files under `js/` are the six `.lat` benchmarks written
# the way a JavaScript programmer would write them, and both sides must print the
# same bytes, so a disagreement is a FAIL and never a fast answer.
#
# What is measured
#
#   vm total   `lat run js/../<name>.lat --arg N` end to end: front end, verifier, VM
#   vm work    the same minus `--arg 1` — the loop, not the toolchain and start-up
#   js total   `node js/<name>.js N` end to end, including V8 start-up and JIT
#   js work    the same minus `node js/<name>.js 1`
#   vm/js      vm work / js work: how many times slower the VM is than the engine
#
# The two executors are interleaved on one core (`taskset -c 0` when available) and
# the *minimum* of `--repeat` runs is kept, alternating which side goes first: a
# minimum is the least noisy estimator on a shared machine, and the alternation is
# what stopped link-order and thermal drift from being read as a win in
# `docs/perf/BENCH.md` §2.1. Answers are compared byte for byte in the same run.
#
# What the numbers mean, and what they do not
#
# The `.lat` programs use checked 64-bit arithmetic (a trap site per addition,
# D-58) and allocate through a bump arena; the JavaScript ones use doubles and
# V8's heap. This is not an instruction-set comparison, it is a comparison of what
# each language's *natural* version of the same loop costs — which is the question
# a parity check has to ask. The four pure-compute loops (`arith`, `fib`,
# `structure`, and the arithmetic half of `vec`) are where a JavaScript JIT is
# strongest, so a small gap there is the useful result; a large one is a target.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)

repeat=5
only=
lat=$root/target/release/lat
node=$(command -v node 2>/dev/null || true)
# Flags for the engine itself. `--js-flags --jitless` runs the same program on
# V8's interpreter (Ignition) instead of its optimising tiers, which separates
# "a JIT is faster" from "their interpreter is faster" — the control experiment
# `docs/perf/BENCH.md` §2.3 reports.
jsflags=()

usage() {
    sed -n '2,/^set -uo pipefail$/p' "$0" | sed 's/^# \{0,1\}//' | sed '$d'
    exit "${1:-0}"
}

while (($#)); do
    case $1 in
    --repeat) repeat=${2:-}; shift 2 || usage 1 ;;
    --only) only=${2:-}; shift 2 || usage 1 ;;
    --lat) lat=${2:-}; shift 2 || usage 1 ;;
    --node) node=${2:-}; shift 2 || usage 1 ;;
    --js-flags)
        IFS=' ' read -ra jsflags <<<"${2:-}"
        shift 2 || usage 1
        ;;
    -h | --help) usage 0 ;;
    *) echo "unknown argument: $1" >&2; usage 1 ;;
    esac
done

((${#repeat} > 0)) 2>/dev/null || repeat=5
[[ -x $lat ]] || { echo "no lat binary at $lat (cargo build --release -p lattice-cli)" >&2; exit 1; }
[[ -n $node && -x ${node%% *} ]] || { echo "no node on PATH" >&2; exit 1; }

# name:size — the sizes are the ones `run.sh` uses, so the two documents describe
# the same programs at the same workload.
BENCHES=(
    "arith:2000000"
    "fib:28"
    "vec:200000"
    "deque:40000"
    "string:30000"
    "structure:700000"
    "call:200000"
    "dom:20000"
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
    ((${#selected[@]})) || { echo "--only matched no benchmark" >&2; exit 1; }
    BENCHES=("${selected[@]}")
fi

if [[ -n ${EPOCHREALTIME:-} ]]; then
    now_us() { local t=${EPOCHREALTIME/./}; echo $((10#$t)); }
else
    now_us() { echo $(($(date +%s%N) / 1000)); }
fi

pin=()
command -v taskset >/dev/null 2>&1 && pin=(taskset -c 0)

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# time_us <command…> → sets TIME_US, TIME_OUT (stdout), fails on a non-zero status.
time_us() {
    local start end
    start=$(now_us)
    if ! "${pin[@]}" "$@" >"$work/out" 2>"$work/err"; then
        cat "$work/err" >&2
        return 1
    fi
    end=$(now_us)
    TIME_US=$((end - start))
    TIME_OUT=$(cat "$work/out")
    return 0
}

# best_us <count> <command…> → sets BEST_US to the fastest of `count` runs.
best_us() {
    local count=$1
    shift
    local best=0 i
    for ((i = 0; i < count; i++)); do
        time_us "$@" || return 1
        if ((best == 0 || TIME_US < best)); then best=$TIME_US; fi
    done
    BEST_US=$best
    return 0
}

ratio() {
    awk -v a="$1" -v b="$2" 'BEGIN {
        if (a <= 0 || b <= 0) { print "n/a"; exit }
        printf "%.2fx", a / b
    }'
}

printf 'lat: %s\n' "$lat"
printf 'node: %s (%s)%s\n' "$node" "$("$node" --version 2>/dev/null)" \
    "$([[ ${#jsflags[@]} -gt 0 ]] && printf ' flags: %s' "${jsflags[*]}")"
printf 'repetitions: %d per command, minimum wall clock, interleaved on one core\n\n' "$repeat"
printf '%-10s %9s %12s %12s %10s %s\n' bench n 'vm work' 'js work' 'vm/js' answer

failed=0
for entry in "${BENCHES[@]}"; do
    IFS=: read -r name n <<<"$entry"
    lfile=$here/$name.lat
    jfile=$here/js/$name.js
    [[ -f $jfile ]] || { printf '%-10s %9s FAIL: no %s\n' "$name" "$n" "$jfile"; failed=$((failed + 1)); continue; }

    # Answers first: a wrong answer is not a slow answer.
    time_us "$lat" run "$lfile" --arg "$n" || { printf '%-10s %9s FAIL: the VM refused it\n' "$name" "$n"; failed=$((failed + 1)); continue; }
    local_vm=$TIME_OUT
    time_us "$node" "${jsflags[@]}" "$jfile" "$n" || { printf '%-10s %9s FAIL: node refused it\n' "$name" "$n"; failed=$((failed + 1)); continue; }
    local_js=$TIME_OUT
    if [[ $local_vm != "$local_js" || -z $local_vm ]]; then
        printf '%-10s %9s FAIL: answers differ (vm "%s", js "%s")\n' "$name" "$n" "$local_vm" "$local_js"
        failed=$((failed + 1))
        continue
    fi

    vm_best=0
    js_best=0
    vm_base=0
    js_base=0
    for ((run = 0; run < repeat; run++)); do
        # Alternate which side goes first so neither always pays for the other's
        # cache footprint or a thermal step.
        if ((run % 2 == 0)); then
            time_us "$lat" run "$lfile" --arg "$n" || { failed=$((failed + 1)); continue 2; }
            ((vm_best == 0 || TIME_US < vm_best)) && vm_best=$TIME_US
            time_us "$node" "${jsflags[@]}" "$jfile" "$n" || { failed=$((failed + 1)); continue 2; }
            ((js_best == 0 || TIME_US < js_best)) && js_best=$TIME_US
        else
            time_us "$node" "${jsflags[@]}" "$jfile" "$n" || { failed=$((failed + 1)); continue 2; }
            ((js_best == 0 || TIME_US < js_best)) && js_best=$TIME_US
            time_us "$lat" run "$lfile" --arg "$n" || { failed=$((failed + 1)); continue 2; }
            ((vm_best == 0 || TIME_US < vm_best)) && vm_best=$TIME_US
        fi
        time_us "$lat" run "$lfile" --arg 1 || { failed=$((failed + 1)); continue 2; }
        ((vm_base == 0 || TIME_US < vm_base)) && vm_base=$TIME_US
        time_us "$node" "${jsflags[@]}" "$jfile" 1 || { failed=$((failed + 1)); continue 2; }
        ((js_base == 0 || TIME_US < js_base)) && js_base=$TIME_US
    done

    vm_work=$((vm_best - vm_base))
    js_work=$((js_best - js_base))
    ((vm_work < 0)) && vm_work=0
    ((js_work < 1)) && js_work=1
    printf '%-10s %9s %9d.%03d ms %9d.%03d ms %10s %s\n' \
        "$name" "$n" \
        $((vm_work / 1000)) $((vm_work % 1000)) \
        $((js_work / 1000)) $((js_work % 1000)) \
        "$(ratio "$vm_work" "$js_work")" \
        "${local_vm:0:28}"
done

echo
if ((failed > 0)); then
    echo "failed=$failed — an answer that disagrees is a failure, not a fast answer"
    exit 1
fi
cat <<'FOOT'
How to read it
  * `vm/js` is how many times slower the VM is than Node 22 on the same program
    and the same output. 1.00x is parity; below it the VM is faster.
  * both columns are "work": total minus the same command at argument 1, so a
    process start-up, a V8 warm-up or a front end is not being compared.
  * the `.lat` programs are the measured fixtures (checked `u64` arithmetic, bump
    arena, `Vec`/`VecDeque`/`String` from the runtime); the `.js` programs are the
    same algorithms in JavaScript's own idiom (doubles, V8's heap). That is the
    comparison a parity check wants: not two registers sets, but two languages.
  * `docs/perf/BENCH.md` §2.3 records the result and what was made of it.
FOOT
