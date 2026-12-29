#!/usr/bin/env bash
# The second executor against the first, on the same program and the same
# argument: `LAT_JIT=0 lat run f.lat --arg N` against `LAT_JIT=1 lat run f.lat
# --arg N`. The zero is written out even though it is the older default: the JIT
# is on by default now (DEVIATIONS D-100), and a "vm" column that quietly ran the
# JIT would report every ratio as 1.000 — which is what happened the first time
# this script met the new default.
# Nothing else differs — same front end, same planner, same verifier, same
# arena — so the ratio is the cost of the dispatcher, not of the toolchain.
#
#   scripts/bench/jit.sh                  all benchmarks, 9 paired samples each
#   scripts/bench/jit.sh --repeat 3       fewer samples (coarse, quicker)
#   scripts/bench/jit.sh --only arith     one benchmark
#   scripts/bench/jit.sh --lat target/debug/lat
#
# What is measured
#
#   vm work        `LAT_JIT=0 lat run f.lat --arg N` minus the same with
#                  `--arg 1`: the
#                  loop, not process start-up or the front end.
#   jit work       the same with `LAT_JIT=1` set.
#   ratio          jit work / vm work. 1.000 means the JIT changed nothing,
#                  which for a benchmark whose regions it refuses is the correct
#                  answer and not a failure — `entries` and `steps` say which
#                  case a row is.
#   entries/steps  what `LAT_JIT_STATS=1` counted: regions entered in machine
#                  code and instructions executed there. `steps 0` means the
#                  whole program ran in the interpreter.
#
# Both commands are run `--repeat` times and the **minimum** is kept, as in
# `run.sh`: a minimum is the least noisy estimator on a shared machine. The two
# commands are also sampled **alternately in both orders** — each sample runs
# the no-jit command first or second depending on its index — because a machine
# whose clock drifts down over a second would otherwise charge the drift to
# whichever executor always ran second. The per-sample paired ratios are printed
# as min/median/max: if the range straddles 1.000, the row has no signal.
#
# Every pair must print the same answer; a disagreement, a crash or a refusal on
# either side is a FAIL and the script exits non-zero, because a wrong answer is
# not a fast answer.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)

repeat=9
only=
lat=${LAT:-}

while (($#)); do
    case $1 in
    --repeat)
        repeat=${2:-}
        shift 2 || exit 2
        ;;
    --only)
        only=${2:-}
        shift 2 || exit 2
        ;;
    --lat)
        lat=${2:-}
        shift 2 || exit 2
        ;;
    -h | --help)
        sed -n '2,/^set -uo pipefail$/p' "$0" | sed 's/^# \{0,1\}//' | sed '$d'
        exit 0
        ;;
    *)
        echo "unknown argument: $1" >&2
        exit 2
        ;;
    esac
done

[[ -n $lat ]] || lat=$root/target/release/lat
if [[ ! -x $lat ]]; then
    echo "no lat binary at $lat (cargo build --release -p lattice-cli)" >&2
    exit 1
fi

# Same sizes and units as `run.sh`, so a row here lines up with a row there.
BENCHES=(
    "arith:2000000:2000000"
    "fib:28:635621"
    "vec:200000:200000"
    "vecset:200000:200000"
    "deque:40000:40000"
    "string:30000:30000"
    "structure:700000:700000"
    "call:200000:200000"
    "dom:20000:20000"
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
        echo "--only matched no benchmark" >&2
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

work=$(mktemp -d "${TMPDIR:-/tmp}/lat-jit.XXXXXX") || exit 1
trap 'rm -rf "$work"' EXIT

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

failed=0
printf '%-10s %9s %9s %7s %7s %9s  %s\n' \
    bench vm_ms jit_ms ratio entries steps 'paired min/median/max'

for entry in "${BENCHES[@]}"; do
    name=${entry%%:*}
    rest=${entry#*:}
    n=${rest%%:*}
    units=${rest##*:}
    file=$here/$name.lat
    ((units < 1)) && units=1

    # 1. The answers must agree, byte for byte, before anything is timed.
    time_once env LAT_JIT=0 "$lat" run "$file" --arg "$n"
    if ((TIME_RC != 0)); then
        printf '%-10s %9s %s\n' "$name" "$n" "FAIL: the interpreter did not run it"
        failed=$((failed + 1))
        continue
    fi
    cp "$work/out" "$work/interp.out"
    time_once env LAT_JIT=1 "$lat" run "$file" --arg "$n"
    if ((TIME_RC != 0)) || ! cmp -s "$work/out" "$work/interp.out"; then
        printf '%-10s %9s %s\n' "$name" "$n" "FAIL: the two executors disagree"
        failed=$((failed + 1))
        continue
    fi
    # 2. What actually ran in machine code.
    env LAT_JIT=1 LAT_JIT_STATS=1 "$lat" run "$file" --arg "$n" >/dev/null 2>"$work/stats"
    jit_entries=$(awk '/^  entries/ { print $2 }' "$work/stats")
    jit_steps=$(awk '/^  entries/ { print $4 }' "$work/stats")
    : "${jit_steps:=?}" "${jit_entries:=?}"

    # 3. Timings: `--arg 1` is the same command with no work in it.
    base=$(best_us "$repeat" env LAT_JIT=0 "$lat" run "$file" --arg 1) || base=
    base_jit=$(best_us "$repeat" env LAT_JIT=1 "$lat" run "$file" --arg 1) || base_jit=
    if [[ -z $base || -z $base_jit ]]; then
        printf '%-10s %9s %s\n' "$name" "$n" "FAIL: the empty run did not exit cleanly"
        failed=$((failed + 1))
        continue
    fi

    best_a=0
    best_b=0
    pairs=
    for ((i = 0; i < repeat; i++)); do
        if ((i % 2 == 0)); then
            time_once env LAT_JIT=0 "$lat" run "$file" --arg "$n"
            a=$TIME_US rc_a=$TIME_RC
            time_once env LAT_JIT=1 "$lat" run "$file" --arg "$n"
            b=$TIME_US rc_b=$TIME_RC
        else
            time_once env LAT_JIT=1 "$lat" run "$file" --arg "$n"
            b=$TIME_US rc_b=$TIME_RC
            time_once env LAT_JIT=0 "$lat" run "$file" --arg "$n"
            a=$TIME_US rc_a=$TIME_RC
        fi
        ((rc_a != 0 || rc_b != 0)) && continue
        a=$((a - base))
        b=$((b - base_jit))
        ((a < 1)) && a=1
        ((b < 1)) && b=1
        ((best_a == 0 || a < best_a)) && best_a=$a
        ((best_b == 0 || b < best_b)) && best_b=$b
        pairs+="$a $b "
    done
    if [[ -z $pairs ]]; then
        printf '%-10s %9s %s\n' "$name" "$n" "FAIL: a timed run did not exit cleanly"
        failed=$((failed + 1))
        continue
    fi

    awk -v name="$name" -v a="$best_a" -v b="$best_b" -v pairs="$pairs" \
        -v entries="$jit_entries" -v steps="$jit_steps" -v units="$units" '
        BEGIN {
            k = split(pairs, p, " ")
            m = 0
            for (i = 1; i + 1 <= k; i += 2) {
                r = p[i + 1] / p[i]
                m++
                ratio[m] = r
            }
            for (i = 2; i <= m; i++) {
                v = ratio[i]
                j = i - 1
                while (j >= 1 && ratio[j] > v) { ratio[j + 1] = ratio[j]; j-- }
                ratio[j + 1] = v
            }
            med = (m % 2) ? ratio[(m + 1) / 2] : (ratio[m / 2] + ratio[m / 2 + 1]) / 2
            printf "%-10s %9.1f %9.1f %7.3f %6s %9s  %.3f/%.3f/%.3f\n",
                name, a / 1000, b / 1000, b / a, entries, steps,
                ratio[1], med, ratio[m]
            printf "    %8.2f ns of VM work per unit, %8.2f ns under the JIT (%d units)\n",
                a * 1000 / units, b * 1000 / units, units
        }'
done

cat <<'EOF'

How to read this
  * "ratio" is jit work / vm work: below 1.000 the second executor is faster,
    above it the compiled regions did not pay for their own entry.
  * "entries 0" means the planner built no region the JIT accepts — the hot loop
    had a call, an aggregate or a shift in it — so the row measures the same
    interpreter twice and 1.000 is the correct answer, not a regression.
  * the paired column is min/median/max of the per-sample ratios. This machine's
    wall clock drifts by 10-30 % across a second, so a row whose range straddles
    1.000 has no signal at that size; the arith row does not straddle it.
EOF

exit $((failed > 0))
