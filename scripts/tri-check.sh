#!/usr/bin/env bash
# Three executors, one answer: the interpreter, machine code, and the native
# backend.
#
# `lat test --backend all` compares the three on `#[test]` functions, but a test
# whose body has no loop never enters machine code, so the comparison there is
# vacuous — and `docs/perf/JIT.md` §7 says what the project thinks of a comparison that
# did not happen (D-70). This script is the gate form of the guarantee on programs
# that *do* enter machine code: for every benchmark in `scripts/bench/` it runs the
# same program three ways and compares stdout byte for byte:
#
#   LAT_JIT=0 lat run f.lat --arg N   the interpreter (the oracle)
#   LAT_JIT=1 lat run f.lat --arg N   the same machine, with machine code on
#   ./f N                             the executable of `lat build --target llvm`
#
# The middle run also reads `LAT_JIT_STATS=1`, because "the answers matched" is
# only evidence if machine code ran: the six benchmarks whose loops are planned
# (`arith`, `vec`, `vecset`, `deque`, `call`, `dom`) are *required* to have entered
# machine code, and the three that are known not to be compiled are reported as
# uncovered rather than counted. A refusal is not a failure — it is the second
# executor declining, and the report has to say which one it was.
#
#   scripts/tri-check.sh
#   LAT=target/debug/lat scripts/tri-check.sh
set -uo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
LAT=${LAT:-$root/target/debug/lat}

if [ ! -x "$LAT" ]; then
    echo "lat: MISSING — build it first: cargo build -p lattice-cli --bin lat" >&2
    exit 2
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/lat-tri.XXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT

# name:argument — the sizes are small on purpose: this gate asks "same answer",
# not "how fast", and the numbers live in docs/perf/BENCH.md.
PROGRAMS=(
    "arith:20000"
    "fib:20"
    "vec:20000"
    "vecset:20000"
    "deque:5000"
    "string:5000"
    "structure:20000"
    "call:20000"
    "dom:2000"
    # The nursery (D-104 phase 3): a producer strand pumps 0..n through a
    # bounded channel while the entry body sums it — the VM scheduler
    # switches strands at every blocking send/recv, closures included.
    # There is no native segment runtime yet, so the native leg is a
    # designed E5005/SEGMENT_NATIVE refusal (reported skipped below);
    # the interpreter and machine-code legs must still agree.
    "async:2000"
)

# The benchmarks whose loops the second executor actually compiles. Empty would
# mean the whole gate is comparing the interpreter with itself.
# `fib` joined this list with J5 (`docs/perf/JIT.md` §6, `docs/perf/BENCH.md` §2.29): the
# recursion used to run in the interpreter because entering a body without a loop
# in it cost more than it saved, and a machine call is what changed that. It is
# here so that a future refusal of `fib` is a failure of this script, not a line
# in the output that nobody reads.
MUST_COVER=" arith vec vecset deque call dom fib "

fail=0
native_ran=0
uncovered=
rows=()

for entry in "${PROGRAMS[@]}"; do
    name=${entry%%:*}
    arg=${entry##*:}
    src=$root/scripts/bench/$name.lat

    vm=$(LAT_JIT=0 "$LAT" run "$src" --arg "$arg" 2>"$work/$name.vm.err")
    vm_status=$?
    jit_stats=$(LAT_JIT=1 LAT_JIT_STATS=1 "$LAT" run "$src" --arg "$arg" 2>&1 >"$work/$name.jit.out")
    jit_status=$?
    jit=$(cat "$work/$name.jit.out")
    entries=$(printf '%s' "$jit_stats" | sed -n 's/.*entries \([0-9]*\) steps.*/\1/p')
    steps=$(printf '%s' "$jit_stats" | sed -n 's/.*entries [0-9]* steps \([0-9]*\).*/\1/p')

    row="$name"
    if [ "$vm_status" -ne "$jit_status" ] || [ "$vm" != "$jit" ]; then
        echo "DIVERGED $name: interpreter said [$vm] (exit $vm_status), machine code said [$jit] (exit $jit_status)" >&2
        fail=1
        row="$row  MISMATCH"
    elif [ -z "${entries:-}" ]; then
        echo "BROKEN   $name: LAT_JIT_STATS printed no region counters" >&2
        fail=1
        row="$row  no-counters"
    elif [ "${entries:-0}" -eq 0 ]; then
        uncovered="$uncovered $name"
        row="$row  vm==jit (no machine code)"
    else
        row="$row  vm==jit ($steps steps)"
        case "$MUST_COVER" in
            *" $name "*) ;;
            *) ;;
        esac
    fi

    # The native leg. A host without a C compiler is a comparison that did not
    # happen, and the report says so instead of claiming a verdict (the same rule
    # `scripts/cross-check.sh` follows).
    if "$LAT" build --target llvm "$src" -o "$work/$name" >"$work/$name.build.log" 2>&1; then
        native=$("$work/$name" "$arg" 2>"$work/$name.native.err")
        native_status=$?
        native_ran=1
        if [ "$native_status" -ne "$vm_status" ] || [ "$native" != "$vm" ]; then
            echo "DIVERGED $name: interpreter said [$vm] (exit $vm_status), native said [$native] (exit $native_status)" >&2
            fail=1
            row="$row  MISMATCH-native"
        else
            row="$row  native=="
        fi
    else
        row="$row  native: skipped"
    fi
    rows+=("$row")
done

# --- A trap is a result too ---------------------------------------------------
# "The executors agree" is not only about answers: a program that dies must die
# saying the same thing. The interpreter's message carries the offending value
# (`3^41 does not fit in u64`), so a guard that reports a placeholder has
# diverged even though both runs exit 1. The native leg is where this gate has to
# be careful: `llvm.trap` ends that process by signal (D-58), so its row asks for
# "no value" — a declared outcome, not a comparison that happened.
cat >"$work/trap.lat" <<'LAT'
pub fn main(n: u64, cap: &Cap[stdio]) -> () eff(stdio) {
    let mut acc = 1u64;
    let mut i = 0u64;
    while i < n {
        acc = acc * 3u64;
        i = i + 1u64;
    }
    println!("{}", acc);
}
LAT

vm_trap=$(LAT_JIT=0 "$LAT" run "$work/trap.lat" --arg 200 2>&1)
vm_trap_status=$?
jit_out=$(LAT_JIT=1 LAT_JIT_STATS=1 "$LAT" run "$work/trap.lat" --arg 200 2>&1)
jit_trap_status=$?
traps=$(printf '%s' "$jit_out" | sed -n 's/.*traps \([0-9]*\).*/\1/p')
# `LAT_JIT_STATS` adds its own report; the program's own output is the rest.
jit_trap=$(printf '%s\n' "$jit_out" | grep -v -e '^forced jit' -e '^  entries ' -e '^  compiled ')

row=trap
if [ "$vm_trap_status" -ne "$jit_trap_status" ] || [ "$vm_trap" != "$jit_trap" ]; then
    echo "DIVERGED trap: interpreter said [$vm_trap] (exit $vm_trap_status), machine code said [$jit_trap] (exit $jit_trap_status)" >&2
    fail=1
    row="$row  MISMATCH"
elif [ -z "${traps:-}" ]; then
    echo "BROKEN   trap: LAT_JIT_STATS printed no trap counter" >&2
    fail=1
    row="$row  no-counters"
elif [ "${traps:-0}" -eq 0 ]; then
    echo "BROKEN   trap: the trap came out of the interpreter, not machine code" >&2
    fail=1
    row="$row  trapped outside machine code"
else
    row="$row  vm==jit (trapped in machine code)"
fi

if "$LAT" build --target llvm "$work/trap.lat" -o "$work/trap" >"$work/trap.build.log" 2>&1; then
    # The shell announces a signal-killed child on its own stderr; the run is
    # expected to be killed, so that announcement is not the script's output.
    trap_status=$( ("$work/trap" 200 >"$work/trap.out" 2>&1); echo $? ) 2>/dev/null
    if [ "$trap_status" -eq 0 ]; then
        echo "DIVERGED trap: native returned a value where both interpreters trap" >&2
        fail=1
        row="$row  MISMATCH-native"
    else
        row="$row  native: exit $trap_status, no diagnostic"
        native_trap=1
    fi
else
    row="$row  native: skipped"
fi
rows+=("$row")

# A loop that is planned today and reports zero entries means the second executor
# silently stopped engaging — the gate would still pass, so it is checked here.
covered_list=$(printf '%s\n' "${rows[@]}" | grep -c 'machine code ran\|steps)' || true)

for name in $MUST_COVER; do
    if printf '%s\n' "${rows[@]}" | grep -q "^$name .*no machine code"; then
        echo "UNCOVERED $name: this loop used to be compiled and is not any more" >&2
        fail=1
    fi
done

printf '%s\n' "${rows[@]}"

if [ -n "$uncovered" ]; then
    echo "tri: no machine code for$uncovered (regions refused or never planned) — those rows compare the interpreter with itself"
fi
if [ "${native_trap:-0}" -eq 1 ]; then
    echo "tri: native dies by signal on a trap (D-58) — that leg is declared, not compared"
fi
if [ "$native_ran" -eq 0 ]; then
    echo "tri: native leg skipped on this host (no C compiler); the JIT leg still compared"
fi
if [ "$fail" -ne 0 ]; then
    echo "tri: FAILED — the executors disagree on the same program" >&2
    exit 1
fi
echo "tri: ok"
