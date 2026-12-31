# Debug switches

The compiler has thirteen debug switches and five configuration switches. The
debug ones print to **stderr** (`LAT_SOLVE_LOG` appends to a file), are off
unless set, and nothing in the repository machine-reads their output: they are
for a person reading a transcript, not part of the CLI, JSON or §16 surface. No
diagnostic, exit code or gate result depends on the debug switches. The five
configuration switches listed after the debug table DO change behavior — that
is their job — so a gate result can depend on them.

Set the variable to any non-empty value; `LAT_DUMP_CORE=` (empty) counts as off.
The switches are read where they act — `lattice_ast::debug::dump("…")`,
`lattice_ast::debug::switches()` and `stats()`, plus `LAT_JIT`/`LAT_JIT_STATS`/
`LAT_SLICE` in `lattice-vm` and `LAT_SOLVE_LOG` in `lattice-solver` — and the
debug table below is the whole debug set.

**The environment is read once.** A switch is process configuration, not a
property of an instruction, and reading one is `std::env::var_os` — on Unix a
lock, a key `CString` and a value `OsString` per call. The interpreter used to ask
on every region entry and every derived call, which cost 41 % of `fib`
(`docs/perf/BENCH.md` §2.8). `lattice_ast::debug::switches()` reads the whole set on
first use and everything after that reads a field; the VM resolves its two flags
once in `Machine::new`. Nothing in the tree changes the environment after
start-up — a caller that needs different switches runs a different process — so a
cached switch cannot disagree with the environment it was read from.

| Variable | Prints | Where |
|---|---|---|
| `LAT_DUMP_PRE` | each function's regions as lowered, before region parameters are threaded | `lattice-expand` |
| `LAT_DUMP_CORE` | the same functions after threading and metadata finalisation — the core IR the backends consume | `lattice-expand` |
| `LAT_DUMP_DERIVE_SCHEMA` | the encoded §12.2 derive schema for each `derived` operation | `lattice-expand` |
| `LAT_DUMP_DERIVE_TYPES` | type-comparison decisions made while lowering a derive (for example borrow comparisons) | `lattice-expand` |
| `LAT_DUMP_DERIVE_VALUES` | derive values as the monomorphiser and the VM encode them | `lattice-expand`, `lattice-vm` |
| `LAT_DUMP_ERASE` | each erased region handed to a backend, with the parameter lists on both sides | `lattice-lir` |
| `LAT_DUMP_IR` | the emitted LLVM IR text before it is verified and written | `lattice-llvm` |
| `LAT_TRACE_VM` | each VM step with its bound parameters | `lattice-vm` |
| `LAT_STATS` | instruction counts per §15.1 opcode family, region entries, calls, frame width, and the runtime builtins by name; `LAT_STATS=2` also times each family | `lattice-vm`, printed by `lat run` |
| `LAT_JIT` | nothing; the second executor is on by default for every region that has a plan (`docs/perf/JIT.md`). `LAT_JIT=0` turns it off and leaves the interpreter — the oracle every comparison is measured against | `lattice-vm` |
| `LAT_JIT_STATS` | regions entered in machine code, steps executed there, edges, returns, traps, and the plans `compile` refused | `lattice-vm`, printed by `lat run` |
| `LAT_SLICE` | nothing printed; bounds poll segments to `F` steps between loop back-edges (certified slicing, D-104). Unset: no slicing | `lattice-vm` |
| `LAT_SOLVE_LOG` | appends one JSON line per discharged obligation to the file named by the value (`LAT_SOLVE_LOG=<path>`), recording the solver's attempt order for the ML ordering experiment (`docs/design/ML.md` A); never changes a verdict | `lattice-solver` |

Configuration switches print no debug output; they choose behavior:

| Variable | Effect | Where |
|---|---|---|
| `LAT_CLANG` | the C frontend for the §7.2 header preflight and the native driver, by path or name (e.g. `gcc`); unset = look up `clang` on `PATH` | `lattice-cli` |
| `LAT_NET_BACKEND` | `epoll` or `uring`: forces the hosted runtime's reactor backend; unset = io_uring where the kernel allows it, else epoll (`docs/design/REACTOR.md` R3) | hosted runtime |
| `LAT_OFFLINE` | `1`: package fetching attempts no network (§1.3.8), like `--offline` | `lattice-cli` (pkg) |
| `LAT_SCRATCH` | overrides the scratch base directory (`lattice_tool::scratch::base()`); unset = `$TMPDIR`, else `/tmp` | `lattice-tool` |
| `LAT_SUITE_JOBS` | parallel workers for `lat test --suite all` (default: number of cores; `1` restores strict order) | `lattice-cli` |
| `LAT_STEPS` | the VM's step ceiling for one `lat run` frame: unset = 10 000 000, a number = that many LIR steps, `0` = no ceiling (`DEVIATIONS.md` D-136) | `lattice-vm` |
| `LAT_ARENA` | bytes the VM arena may reach: unset = 8 MiB, a number = that many bytes, `0` = the largest block the `u32` pointer space names (`DEVIATIONS.md` D-136) | `lattice-vm` |

The two ceilings are **policy, not semantics**: the step counter exists so a
non-terminating program answers `E4005/VM: step budget exhausted` instead of
hanging the gate that ran it, and the arena cap turns "this run needs more memory"
into `E5005/VM: arena exhausted` instead of an out-of-memory kill. Neither is part
of `cost`: the algebra counts weighted operations, the counter counts LIR steps
(`DEVIATIONS.md` D-136). Raising them is a measurement decision —

```bash
LAT_STEPS=0 lat run search.lat --arg 9000000        # no step ceiling
LAT_ARENA=0 LAT_STEPS=0 lat run grow.lat --arg 3000000   # 24 MiB of lanes, no cap
LAT_STEPS=2000000 lat run probe.lat                  # a tight ceiling on purpose
```

An unparsable value (`LAT_STEPS=1e9`, empty, negative) keeps the default: a typo
must not be read as "unlimited". The arena's real ceiling is the `u32` block
offset, so `LAT_ARENA=0` means 4 GiB, not infinity; the step counter's is
`u64::MAX`, which no run reaches.

A dump is a debugging aid, not evidence: §16 conformance is measured by
`lat conformance`, and these switches cannot change its verdict.

```bash
LAT_DUMP_CORE=1 lat check corpus/min/arr_len_axiom.lat 2> core.txt
LAT_TRACE_VM=1 lat run program.lat 2> trace.txt
LAT_STATS=1 lat run scripts/bench/arith.lat --arg 200000 2>&1 | head -8
```

`LAT_JIT` and `LAT_JIT_STATS` are a second pair, for the second executor
(`docs/perf/JIT.md`). `LAT_STATS` deliberately does not see it: those counters are the
interpreter's, and a compiled region must not be able to change them, or the
"both executors count the same steps" check would be comparing a number with
itself. `LAT_JIT_STATS` therefore has its own switch and its own report, printed
with the same shape:

```bash
LAT_JIT_STATS=1 lat run scripts/bench/arith.lat --arg 2000000
# forced jit (LAT_JIT_STATS)
#   entries 1 steps 6000000 edges 1 returns 0 traps 0
#   compiled 1 reused 0 refused 0 bytes 4096 uncached 0
```

`entries 0` is the honest answer for a program whose hot loop the planner could
not compile (a call, an aggregate, a shift): it says the row measured the same
interpreter twice, which is exactly what `scripts/bench/jit.sh` prints next to the
ratio.

`LAT_STATS` is the measurement `docs/design/EXECUTION.md` §6 asks for at every step of
the speed plan, so its two levels are kept apart. Level 1 counts: the counters are
exact, the run keeps its shape, and the wall clock in the headline is the whole
`lat run`. Level 2 also puts a clock around every instruction, which measures a
*different, slower* program — the headline says `(timed, …)` so a table cannot be
quoted as if it were level 1. Neither level changes a diagnostic, an exit code or
an answer: the report goes to stderr, which `--json` keeps clean.
