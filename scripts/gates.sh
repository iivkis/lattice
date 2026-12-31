#!/usr/bin/env bash
# The whole gate set in one run, with a per-step profile.
#
# The point of this script is *not* to be re-run after every edit: the full set
# is minutes, mostly `cargo test --workspace` (every CLI test spawns a `lat`
# process) and the two conformance matrices. Iterate with `--quick` (or with a
# single `cargo test -p … --test …` / one `lat run`), and run this once before a
# commit.
#
#   scripts/gates.sh            all gates (~100 s warm, 2-core sandbox)
#   scripts/gates.sh --smoke    exec scripts/smoke.sh (~10 s warm): every crate's unit
#                               tests, the gate's own bookkeeping, one invariant per area,
#                               fmt, and one `lat test` suite — the tier for a poke, not
#                               for a commit (it says what it leaves out)
#   scripts/gates.sh --quick    the cheap subset (~25 s warm): build, fmt, clippy,
#                               VM unit tests, audit-repo, native-check
#   GATE_TIMEOUT=60 ...         per-step limit (default 240 s); a step that hits
#                               it stops the run, because a hung binary pins a
#                               core and the later rows then measure the scheduler
#
# **No step may be given more than 300 s** (`GATE_CEILING`). That is a norm, not
# a knob: a limit past five minutes is a promise that a hang will cost the
# reviewer an afternoon, and the measured worst case here is **151 s** cold
# (`cargo test --workspace --all-targets` from an empty `target/` on two cores:
# 87 s of `rustc` for every test target plus 64 s of running). The ceiling is
# twice that, so a step that reaches it is stuck. The slow steps used to default to 900 s, which
# meant a cold compile and a real hang were indistinguishable for fifteen
# minutes; the ceiling is now inside `run()`, so a caller that passes 600 is
# refused with the reason instead of being obeyed.
#
# The profile of the full run (2 cores, warm target directory), so the cost
# is not a surprise. Measured 2026-12-30 in the sandbox, after the dev
# profile moved to `opt-level = 1` (root `Cargo.toml`): 101 s total —
# workspace tests 48 s (every CLI test spawns a `lat` process; at
# `opt-level = 0` the same step measured 159 s on this machine, the
# `derive` binary alone 5.3 s -> 1.5 s, one `lat run scripts/vecbuf.lat`
# 110 ms -> 53 ms), semantic suites 19 s, clippy 16 s, cli-inventory 8 s,
# the rest ≤ 3 s each. `--quick` is 25 s warm here (clippy dominates it).
# The suite runner deduplication (67 checks over 38 distinct targets, each
# run once on a pool of `LAT_SUITE_JOBS` workers, default one per core) and
# the dropped duplicate VM-only run are already in these numbers; on the
# author's hardware the pre-`opt-level = 1` warm run measured 89 s.
#
# A cold target directory adds the compile: ~100 s for
# `cargo build --workspace` and ~175 s to compile and link every test
# target in the sandbox — the cold workspace-test step (compile + run)
# lands at ~225 s, under the 300 s ceiling. (At `opt-level = 0` on the
# author's hardware that step was 151 s: 87 s of `rustc`, 64 s of running.)
# A run that is much slower than this is not the gate set — check for leftovers
# first (`ps -eo pid,etimes,pcpu,args --sort=-pcpu | head`). Two orphaned test
# binaries from a killed run have been observed holding both cores at 80 % and
# turning this script into a half-hour job with no failing row to show for it.
#
# What is *not* free: the two heavy steps run the same targets twice by design
# (`cargo test --workspace` for every target, then the §16 suites for their own
# evidence), and both saturate two cores, so overlapping them buys nothing.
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
# Every step runs under `timeout $GATE_TIMEOUT` (default 240 s), and no step is
# allowed more than `GATE_CEILING` (300 s). A step that exceeds its limit ends the
# run: a hung test binary pins a core, every later step then measures the
# scheduler instead of the code, and a limit past five minutes is a three-hour
# wait with no answer at the end. The timeout prints the
# processes holding the cores, so the leftovers can be killed before a re-run. If a step does time out, look for its binary with
# `ps -eo pid,etimes,pcpu,args | sort -k3 -nr | head` before re-running: a killed
# runner can leave test processes behind, and they keep the cores busy.
set -u

# The most any single step may be allowed, in seconds. Not a default — a wall.
CEILING=${GATE_CEILING:-300}
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1

export PATH="$HOME/.local/bin:$PATH"

# Steps run under setsid (their own process group) so the watchdog and the
# INT/TERM trap can kill a hung step's whole tree, not just its leader.
have_setsid=0
command -v setsid >/dev/null 2>&1 && have_setsid=1

# One run at a time in one checkout. A second `gates.sh` does not fail loudly: it
# blocks on Cargo's target-directory lock with no output at all, which is
# indistinguishable from a hang — and that is exactly what an interrupted run
# leaves behind (the runner dies, its `cargo test` children keep the lock). The
# lock is held by an open descriptor, so it is released when this process dies.
# Hung steps die whole. Every step runs in its own process group (setsid),
# and the watchdog enforcing the per-step limit signals the group, so a
# timeout takes cargo, the test binaries and the lat processes they spawn
# with it. Bare `timeout` signals only its direct child: the grandchildren
# used to survive both timeouts and Ctrl-C, holding both cores - and, via
# the inherited lock fd, this checkout's flock - into the next run, which
# then measured the scheduler instead of the code. INT/TERM trap into the
# same group kill. Only SIGKILL of gates.sh itself escapes every trap; the
# next invocation then finds the lock held with no gates.sh alive, reaps the
# holders' groups and retries once (see the flock block below).
lock="${TMPDIR:-/tmp}/lattice-gates-$(printf '%s' "$root" | cksum | cut -d' ' -f1).lock"
exec 9>"$lock" || exit 4
if ! flock -n 9; then
    # A SIGKILLed predecessor could not trap, so its step tree may still hold
    # the lock through the inherited fd 9. If no gates.sh is alive, the
    # holders are those orphans: reap their process groups and retry once.
    # A live gates.sh is a real concurrent run - hands off, exit 4 below.
    live_run=1
    if command -v pgrep >/dev/null 2>&1; then
        live_run=0
        # Exclude ourselves, our subshells (same cmdline, ppid == $$) and our
        # ancestors: a CI wrapper or `bash -c "... gates.sh ..."` parent
        # carries the string in its cmdline but is not a concurrent run.
        ancestors=" $$ "
        ap=$$
        for _ in 1 2 3 4 5 6 7 8 9 10; do
            pp=$(ps -o ppid= -p "$ap" 2>/dev/null | tr -d ' ')
            case "$pp" in ""|0|1) break ;; esac
            ancestors="$ancestors$pp "
            ap=$pp
        done
        for p in $(pgrep -f 'gates\.sh' 2>/dev/null); do
            case " $ancestors " in *" $p "*) continue ;; esac
            pp=$(ps -o ppid= -p "$p" 2>/dev/null | tr -d ' ')
            # Empty ppid: the candidate died between pgrep and ps. Our own
            # command-substitution subshells (same cmdline) do exactly that,
            # and a dead candidate is not a live run.
            [ -z "$pp" ] && continue
            [ "$pp" = "$$" ] && continue
            live_run=1
            break
        done
    fi
    if [ "$live_run" = 0 ]; then
        mypgid=$(ps -o pgid= -p "$$" | tr -d ' ')
        holders=""
        for fd in /proc/[0-9]*/fd/*; do
            [ "$(readlink "$fd" 2>/dev/null)" = "$lock" ] || continue
            pid=${fd#/proc/}; pid=${pid%%/*}
            [ "$pid" = "$$" ] && continue
            case " $holders " in *" $pid "*) continue ;; esac
            holders="$holders $pid"
        done
        if [ -n "$holders" ]; then
            echo "gates: lock held by orphans of a killed run (pids:$holders); reaping" >&2
            # Group-kill only when the holder leads its group (a setsid'd
            # step tree): a holder sitting in someone else's group - a
            # watchdog sleep in the supervisor's group, say - gets a pid
            # kill, never a group kill that could take the harness with it.
            for pid in $holders; do
                pg=$(ps -o pgid= -p "$pid" 2>/dev/null | tr -d ' ')
                if [ -n "$pg" ] && [ "$pg" = "$pid" ] && [ "$pg" != "$mypgid" ] && [ "$pg" != "1" ]; then
                    kill -TERM -"$pg" 2>/dev/null
                else
                    kill -TERM "$pid" 2>/dev/null
                fi
            done
            sleep 3
            for pid in $holders; do
                pg=$(ps -o pgid= -p "$pid" 2>/dev/null | tr -d ' ')
                if [ -n "$pg" ] && [ "$pg" = "$pid" ] && [ "$pg" != "$mypgid" ] && [ "$pg" != "1" ]; then
                    kill -KILL -"$pg" 2>/dev/null
                else
                    kill -KILL "$pid" 2>/dev/null
                fi
            done
            sleep 1
        fi
    fi
    if ! flock -n 9; then
        echo "gates: another run in this checkout holds $lock" >&2
        echo "gates: wait for it, or stop it — a longer timeout does not help:" >&2
        echo "gates:   ps -eo pid,etimes,args | grep -E 'gates.sh|cargo' | grep -v grep" >&2
        exit 4
    fi
fi

# Kill the running step's whole process group, watchdog included. On INT/TERM
# the exit traps below turn the signal into an exit, and the EXIT trap does
# the reap; on normal exit both globals are already empty. This is what makes
# an interrupted run leave nothing behind for the next one to trip over.
cur_pgid=
cur_watchdog=
cleanup() {
    if [ -n "${cur_watchdog:-}" ]; then
        kill -TERM -"$cur_watchdog" 2>/dev/null
    fi
    if [ -n "${cur_pgid:-}" ]; then
        kill -TERM -"$cur_pgid" 2>/dev/null
        sleep 2
        kill -KILL -"$cur_pgid" 2>/dev/null
    fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

quick=0
[ "${1:-}" = "--quick" ] && quick=1
# `--smoke` is not a smaller version of this script: it is the tier below it
# (`scripts/smoke.sh`, ~10 s warm), whose whole point is a different list of
# steps rather than a shorter one. Forwarding keeps one entry point.
if [ "${1:-}" = "--smoke" ]; then
    exec bash "$(dirname "$0")/smoke.sh" "${@:2}"
fi

# Rule (2026-12-31): the heavy profiles are CI's job. Locally only the light
# tiers run — `--smoke` (9 s cold, 0 s cached) or a single test file — because a
# full run measured 186 s warm and 264 s cold here before D-138/D-137, and a
# prompt that waits three minutes is a prompt that gets skipped. CI runs the
# whole thing itself (`.github/workflows/ci.yml`): `scripts/test-parallel.sh`,
# one build and then the test binaries in a pool of workers, so nothing is lost
# by keeping the heavy profile off the laptop.
#
#   bash scripts/gates.sh --smoke               # the local tier
#   GATES_FULL=1 bash scripts/gates.sh          # override, deliberately
if [ "${CI:-}" = "" ] && [ "${GATES_FULL:-0}" != 1 ]; then
    echo "gates: the $( [ "$quick" = 1 ] && echo '`--quick`' || echo 'full' ) profile is CI's job — it measured 186 s warm, 264 s cold here before D-138/D-137." >&2
    echo "       locally: bash scripts/gates.sh --smoke   (9 s cold, 0 s if nothing changed)" >&2
    echo "       one file: cargo test --offline -p lattice-cli --test places   (1.2 s)" >&2
    echo "       override: GATES_FULL=1 bash scripts/gates.sh" >&2
    exit 2
fi

lat=target/debug/lat
pass=0
fail=0
rows=()

skip=0
stopped=0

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
    # 240 s is ~25x the slowest *measured* step (workspace tests, ~55 s on a warm
    # target directory), so a step that reaches it is stuck, not slow. The steps
    # that compile the tree are the exception: on a cold `target/` the same test
    # step spends minutes in `rustc` before it runs anything, and a 240 s limit
    # kills it while it is working. Those steps pass `LIMIT=`, which is
    # `GATE_SLOW_TIMEOUT` (default 240 s, and never above `GATE_CEILING`) — and
    # they print that they are compiling, so a run that is waiting is
    # distinguishable from a run that has hung.
    local limit=${LIMIT:-${GATE_TIMEOUT:-240}}
    if [ "$limit" -gt "$CEILING" ]; then
        echo "refusing a ${limit}s limit for \`$name\`: no step gets more than ${CEILING}s" >&2
        echo "(measured worst case cold is 151 s; a limit past 300 s hides a hang, it does not survive one)" >&2
        exit 2
    fi
    if [ -n "${LIMIT:-}" ]; then
        echo "... $name: compiling, limit ${limit}s (a cold target directory is minutes)"
    fi
    start=$(date +%s)
    if [ "$have_setsid" = 1 ]; then
        # Own session/process group per step: the watchdog signals the group,
        # so a timeout reaps the step's whole tree (see the header note).
        # The marker file is how a fired watchdog becomes exit status 124,
        # the same code `timeout` used to report.
        local fired
        fired=$(mktemp)
        rm -f "$fired"   # mktemp creates it; existence is the watchdog's signal
        setsid "$@" >"$log" 2>&1 &
        cur_pgid=$!
        # 9>&- : the watchdog and its sleep must not inherit the lock fd, or
        # a killed gates.sh leaves a sleeping watchdog holding the lock for
        # the whole limit with no step tree left to reap.
        setsid env _glimit="$limit" _gpgid="$cur_pgid" _gfired="$fired" bash -c 'sleep "$_glimit"; : >"$_gfired"; kill -TERM -"$_gpgid" 2>/dev/null; sleep 5; kill -KILL -"$_gpgid" 2>/dev/null' 9>&- &
        cur_watchdog=$!
        wait "$cur_pgid" 2>/dev/null
        rc=$?
        kill -TERM -"$cur_watchdog" 2>/dev/null
        wait "$cur_watchdog" 2>/dev/null
        # Reap any group survivor that ignored TERM (or outlived the leader).
        kill -KILL -"$cur_pgid" 2>/dev/null
        cur_pgid=
        cur_watchdog=
        [ -e "$fired" ] && rc=124
        rm -f "$fired"
    else
        timeout "$limit" "$@" >"$log" 2>&1
        rc=$?
    fi
    if [ "$rc" -eq 0 ]; then
        status=ok
        pass=$((pass + 1))
    elif [ "$rc" -eq 3 ]; then
        status=skipped
        skip=$((skip + 1))
    elif [ "$rc" -eq 124 ]; then
        status="TIMEOUT"
        fail=$((fail + 1))
        stopped=1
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
    # A hung step pins a core; every later step would then measure the scheduler
    # instead of the code, and the run would take the rest of the limit times the
    # number of steps for no answer. Stop here and say so.
    if [ "$stopped" = 1 ]; then
        echo
        printf '%s\n' "${rows[@]}"
        echo
        echo "stopped after \`$name\` timed out at ${limit}s; not running the rest"
        echo "leftovers pinning a core (kill them before re-running):"
        ps -eo pid,etimes,pcpu,args --sort=-pcpu 2>/dev/null | head -4
        exit 1
    fi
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

# The steps that compile the tree: cold `target/` is minutes of `rustc`, not a
# hang, so they get `GATE_SLOW_TIMEOUT` instead of `GATE_TIMEOUT`. Both are under
# the ceiling, and the ceiling is what a caller cannot raise.
run_slow() {
    LIMIT=${GATE_SLOW_TIMEOUT:-240} run "$@"
}

# The CLI binary is shared by every step below, so build it once.
run_slow "build (workspace)" cargo build --offline --workspace

# `cargo fmt` and `cargo clippy` are not in the PyPI wheel; these two scripts
# assemble the same components from npm (`scripts/rust-toolchain.sh`) and run
# them exactly as Cargo would, or say so with exit 3 when that is impossible.
run "fmt" bash scripts/fmt-check.sh
run "clippy -D warnings" bash scripts/clippy-check.sh
# The VM unit tests are one of the workspace targets, so the full profile runs
# them once, inside `workspace tests`; the quick profile needs them on their own.
if [ "$quick" -eq 1 ]; then
    run_slow "vm unit tests" cargo test --offline -p lattice-vm --lib
fi

if [ "$quick" -eq 0 ]; then
    # `cargo test` runs test **binaries** one at a time and only parallelises the
    # tests inside one binary, so this step used to sum the long poles instead of
    # overlapping them: `reactor_driver` waits on loopback sockets (2 000
    # partial-header connections after D-138, was 10 000), while `cli` and
    # `stdlib_link` spawn many short `lat` processes. `test-parallel.sh` builds
    # every target once and then runs the binaries on a pool — 118 targets in
    # 71.3 s on CI after D-138 (52931524715), 74.6 s before it.
    run_slow "workspace tests" bash scripts/test-parallel.sh
fi

run "audit-repo" "$lat" audit-repo
run "native-check (vm == llvm)" bash scripts/native-check.sh
# The differential check proper (D-70): both executors on the same tests. It is
# cheap next to the workspace tests, and it is the step that would have caught D-69
# and does catch D-67 today.
run "cross (vm == native)" bash scripts/cross-check.sh
# Девять бенчмарков тремя способами — это **выборка**, и здесь она так и названа.
# Улика «на каждой форме» — матрица по операциям в `workspace tests`
# (`crates/lattice-vm/tests/op_semantics.rs`, `docs/perf/JIT.md` §7.2): 13 операций и 6
# предикатов на решётке 13 × 13 операндов, в машинном коде против интерпретатора,
# со сравнением текста ловушки и числа шагов. Выборка ловит то, чего матрица не
# видит по построению, — соединения: рёбра, кадры, арену, границы `Vec` — и
# программу, которая обязана упасть (ловушка в машинном коде должна сообщать то же,
# что интерпретатор).
run "tri sample (vm == jit == native)" bash scripts/tri-check.sh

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
