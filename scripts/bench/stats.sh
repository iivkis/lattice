#!/usr/bin/env bash
# What the interpreter spends its instructions on: `LAT_STATS` for every
# benchmark, in one table.
#
#   scripts/bench/stats.sh                the six benchmarks at their bench sizes
#   scripts/bench/stats.sh --only arith   one of them
#
# This is the measurement `docs/design/EXECUTION.md` §6 asks for before any speed work:
# counts are exact (`LAT_STATS=1` does not time anything and does not change the
# program it measures), and the columns are the three levers the plan names —
# instructions (`family` rows), transitions (`region entries`) and frames
# (`frames`, i.e. `Machine::call` entries — a runtime primitive is a `call`
# instruction dispatched in place and does not build a frame). `docs/design/EXECUTION.md`
# §2 prices each of them.
#
# The answer each program prints is checked against `scripts/bench/run.sh`'s
# expectations only insofar as the run must succeed: a wrong answer is not a
# slow answer, and `run.sh` is where correctness is compared across executors.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
lat=${LAT:-$root/target/release/lat}
only=

while (($#)); do
    case $1 in
    --only)
        only=${2:-}
        shift 2 || exit 1
        ;;
    --lat)
        lat=${2:-}
        shift 2 || exit 1
        ;;
    -h | --help)
        sed -n '2,/^set -uo pipefail$/p' "$0" | sed 's/^# \{0,1\}//' | sed '$d'
        exit 0
        ;;
    *)
        echo "unknown argument: $1" >&2
        exit 1
        ;;
    esac
done

if [[ ! -x $lat ]]; then
    echo "no $lat: build it first (cargo build --release -p lattice-cli)" >&2
    exit 3
fi

BENCHES=(
    "arith:2000000"
    "fib:28"
    "vec:200000"
    "deque:40000"
    "string:30000"
    "structure:700000"
)

printf '%-10s %12s %12s %10s %10s %10s  %s\n' \
    bench instructions entries frames "frame<=slots" "ms" "top families"
for entry in "${BENCHES[@]}"; do
    name=${entry%%:*}
    size=${entry##*:}
    if [[ -n $only && $only != "$name" ]]; then
        continue
    fi
    out=$(LAT_STATS=1 "$lat" run "$here/$name.lat" --arg "$size" 2>&1 >/dev/null)
    if [[ $? -ne 0 ]]; then
        printf '%-10s %s\n' "$name" "FAILED"
        continue
    fi
    headline=$(sed -n 's/^lat stats: //p' <<<"$out")
    instructions=$(sed -n 's/^\([0-9]*\) instructions.*/\1/p' <<<"$headline")
    entries=$(sed -n 's/.* \([0-9]*\) region entries.*/\1/p' <<<"$headline")
    frames=$(sed -n 's/.* \([0-9]*\) calls.*/\1/p' <<<"$headline")
    frame=$(sed -n 's/.* max frame \([0-9]*\) slots.*/\1/p' <<<"$headline")
    ms=$(sed -n 's/.* (\([0-9]*\) ms)$/\1/p' <<<"$headline")
    # The three largest families, as `name=count` pairs: what the time is made of.
    top=$(sed -n '/^family /,$p' <<<"$out" |
        awk 'NF==4 && $1!="family" {print $2, $1}' |
        sort -rn | head -3 |
        awk '{printf "%s%s=%s", (NR>1?",":""), $2, $1}')
    printf '%-10s %12s %12s %10s %10s %10s  %s\n' \
        "$name" "$instructions" "$entries" "$frames" "$frame" "$ms" "$top"
done
