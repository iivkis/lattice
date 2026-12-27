# Lattice: confirmed defects and validation boundaries (2026-12-25 UTC)

Historical read-only review of branch `arena/96a33477-lattice`; pre-existing uncommitted source changes were not edited. Probe artifacts were under `/tmp`. This report is retained as pre-fix evidence, not as the current status. The branch this was measured on is not fixed here; see `STATUS.md` for the current branch and freshly measured results. These were targeted negative findings, not a full-suite result. References to the removed `corpus/spec/` fixtures are historical; the current no-legacy regression corpus is `corpus/min/`, with current §14 blocks extracted from the specification (including the policy-root convention) by `normative_examples.rs`.

## Resolution pass (historical snapshot, 2026-12-25 UTC)

The findings below are the original read-only evidence, retained for audit. The
resolution pass addresses all seven highest-priority items in that snapshot; it
is not a substitute for the current measurements in [`STATUS.md`](STATUS.md):

| Finding | Resolution in that snapshot and regression coverage |
|---|---|
| Replay v2 structure and comparison | Both v2 and v3 use the same framing, declared-count and dense-sequence checks. Records and lengths are compared before the old-version `E8003` verdict; length mismatches are not deterministic successes. Covered by runtime and CLI replay tests, including the original v2 gap. |
| Native entry ABI | For supported signatures, `main(argc, argv)` converts and validates actual process arguments, calls the entry with them, and returns a defined integer/bool/unit result (bad arguments return 2). Unsupported signatures are diagnostics; native result support remains limited to void/bool/integer (D-59). `scripts/native-check.sh` executes `add(3,4) -> 7` and `20+22 -> 42`, and checks a missing argument returns 2. |
| `c-lib` | `StaticLib` compiles an object and invokes `ar rcs`; `c-shared` remains a shared library. The native script checks `ar t` and links the archive from C. |
| CLI arity | `run` and the VM require exactly the declared number of entry arguments; missing and extra arguments are usage errors. |
| Numeric widths | CLI conversion checks signedness, width and range before conversion; f32 input is rounded to f32. Invalid values exit 2 rather than saturating or being truncated. |
| Suite selection | `--suite` accepts only `all` or an integer in `1..=33`; invalid values exit 2 before tests run. Source mode selects `#[test(suite = N)]`; the source-less dispatcher runs the repository's 33 groups, but this is not a claim of complete semantic §16 evidence. |
| f32 memory and LLVM fallbacks | f32 stores use four-byte f32 representations and the original memory probe returns `0x3f800000`. Unsupported LLVM operations/casts return `E5006/UNSUPPORTED_OP` instead of substituting equality, comments, or `bitcast`. |

Historical validation after that cleanup (not the current snapshot):
`cargo test --workspace --offline --all-targets --no-fail-fast` exited 0 with
**731 passed / 0 failed / 52 harness**;
`cargo clippy --workspace --all-targets --offline -- -D warnings`,
`cargo fmt --all -- --check` and `git diff --check`
exited 0; and `LAT=target/debug/lat scripts/native-check.sh` exited 0 with the
native ABI and archive checks above. These were targeted validation results, not
a full specification or acceptance-suite proof. For the historical `3438000`
snapshot, the full workspace run is **781 passed / 0 failed / 53 harness**; see
[`STATUS.md`](STATUS.md) for the current measurements and later trap work.

## Original highest-priority findings (pre-fix evidence)

| Priority | Defect | Reproduced evidence | Implementation location |
|---|---|---|---|
| P0 | `lat replay` accepts a v2 trace with a non-dense record sequence; the format claim in `docs/cli-inventory.md` is false for v2. | `/tmp/review-v2-gap.latr` on `/tmp/review_program.lat --entry main`: exit **0**, `trace verified over 1 records; no determinism claim`, warning `E8003/LATR_TOO_OLD`. A v3 extra record instead gives exit 1 (`replay length differs: 1 recorded, 0 replayed`), showing that only v3 length checking works. | `crates/lattice-runtime/src/replay.rs:123-155` (`read_v2` bypasses `parse` count/sequence checks); `crates/lattice-runtime/src/verify.rs:75-92` (`check_replay` returns `VerifiedWithoutClaim` before record comparison); inventory claim: `docs/cli-inventory.md:36`. |
| P0 | Native entry-point ABI is not implemented: the executable `main` shim supplies zero arguments and discards the result. | `/tmp/review_main_args.lat` has two `u64` parameters and returns `u64`; `/tmp/review_main_args_native.ll` contains a `main` shim calling `lat_main(i64 0, i64 0)` and returning `i32 0`. `/tmp/review_main_args_native` exits **0** with no output. Both executables exited 0 without output. | `crates/lattice-llvm/src/emit.rs:909-917,952-960` documents and implements the behavior; shim regression tests at `emit.rs:1267-1305` assert zero arguments/discarded result. Native build success is not ABI validation. |
| P0 | `--target c-lib` and `--target c-shared` use the same shared-library command; `c-lib` does not produce a static archive. | Fresh `lat build scripts/smoke.lat --target c-lib -o /tmp/final-smoke.a`: exit **0**, but `readelf -h` reports `Type: DYN (Shared object file)` and `ar t` reports `file format not recognized`. | `crates/lattice-llvm/src/driver.rs:19` says clang + ar; lines 129-130 send both `StaticLib` and `SharedLib` through `clang -shared`, with no `ar`. |
| P1 | `lat run` does not enforce entry arity. | `scripts/smoke.lat --entry add --arg 3`: exit **0**, prints `3`. Adding `--arg 4 --arg 5`: exit **0**, prints `7`. The invalid entry `nope` correctly exits 2. | `cmd_run` (`crates/lattice-cli/src/main.rs:489`) does not check argument count; `Machine::call` substitutes `Value::Unit` for missing arguments and ignores extras (`crates/lattice-vm/src/machine.rs:328`). |
| P1 | CLI conversion ignores declared integer width/signedness and float width. | `/tmp/review_i8.lat`: `id --arg 255` prints `255`; `-129` prints `-129`; `idu --arg -1` prints `-1`; `256` prints `256` (all exit 0). `/tmp/review_i64.lat --arg 1e100` prints `170141183460469231731687303715884105727` (`i128::MAX`). `/tmp/review_f32.lat --arg 0.1` prints `0.1`; `add(0.1,0.2)` prints `0.30000001192092896`. | `value_for` (`crates/lattice-cli/src/main.rs:461`); VM `Value` representation does not apply source declared widths on CLI input. |
| P1 | Test suite selection is not validated or correctly implemented. | `/tmp/review_suite.lat`: `--suite 1` runs only `t_pass`, exit 0; `--suite 2` runs only `t_fail`, exit 1. `bogus`, `0`, and `33` are not rejected; each runs both tests and exits 1 because `t_fail` runs. | `cmd_test` (`crates/lattice-cli/src/main.rs:614`) fallback `_ => true`; inventory says `--suite N` is a stub (`docs/cli-inventory.md:30`). |
| P1 | The f32 memory probe returns a zero integer instead of the stored bit pattern; an unsupported comparison silently becomes equality. | Hand-built LIR storing `f32(1.0)` and loading as `i32`: VM returns `Int(0)`, not bits `0x3f800000` (1065353216), after 4 steps. This probe does not establish f64 behavior. Unknown comparison `cmp:Nope` emits `icmp eq`; unknown float op emits a comment and `ret double %v2`, caught only as undefined value. | `crates/lattice-vm/src/machine.rs` memory value model; `crates/lattice-llvm/src/emit.rs` unsupported operation fallbacks. |

## Other confirmed boundaries (historical probes, with current resolution noted)

- The original `lat view scripts/smoke.lat --core` probe printed human signatures instead of Core. This is fixed: current `--core` prints the lowered Core view, and `--skel`/`--lir` remain distinct. The original finding is retained only as evidence of the pre-fix behaviour.
- Empty zero-argument replay probes validate only the event stream. Current `replay` also supports typed `--arg` values shared with `run`; parameterized entries are not silently filled with unit values.
- In the historical snapshot, `lat mod replace|dropreplace|release-check` were
  unavailable (exit 3). The current implementation has dedicated command tests;
  local path requirements and root `[replace]` remain partial. See
  `docs/cli-inventory.md` and `DEVIATIONS.md` D-39.
- Historical pre-fix note: quantified/implication lowering reached `Bool(true)`.
  The historical 14.2 fixture instead rejected its quantified contracts with
  `E2002/UNPROVABLE` (D-60); that observation is not the current verdict. The
  current normative §14.2 block is checked directly by `normative_examples.rs`.
  `format!`/`print!` validation exists but expansion is not implemented;
  derives are limited. See `DEVIATIONS.md` D-34/D-35/D-60 and
  `crates/lattice-expand/src/{lower.rs,derive.rs}`; derive generators explicitly
  reject unimplemented names at `crates/lattice-expand/src/derive.rs:9-13,184-195`.
- Erasure validation still skips poll functions (`crates/lattice-lir/src/erase.rs:1656-1660`) and does not check every operand. The previously reported LLVM unsupported-operation substitutions and deterministic `LengthMismatch` classification are fixed; other erasure boundaries remain outside this pass.
- `f16`/`bf16` source probes are rejected during type checking (`E2001/TYPE_MISMATCH`) and did not exercise LIR or either runtime backend.
- Executor probe `/tmp/lattice-exec-review`: `spawns=1 jobs_run=1 steps=0 child_result=None`, exit 0, confirming closure jobs lose `Cx`. A bounded probe with an always-`Pending` job timed out with exit 124; it was not rerun. Do not treat either as successful async validation.
- Signed-division overflow was **not** tested: `/tmp/review_div.lat` is rejected with exit 1, `E2002/UNPROVABLE`, `signed division needs a sign guard: divisor != 0 is not linear`.
- `mid` is not execution coverage: the direct wrapper produced `E7004/VACUOUS_WRAPPER`; the `ensures ret >= 0` variant produced `E2002/UNPROVABLE`. Successful LLVM-IR emission is not native validation.

## Historical validation status (pre-fix)

- The targeted results and historical matrices below predate the resolution
  pass. In particular, the old native script did not check entry ABI or archive
  format; the current script does both.
- Historical strict matrix: `passed=13230`, `failed=0`, `native_checked=13230`,
  exit 0 (`/tmp/lat-strict-restored.json`). Historical fast matrix: `passed=13692`,
  unchecked, exit 3 (`/tmp/lat-fast-restored.json`). Neither is current
  fast-mode validation.
- The pre-fix CLI inventory was **3 present / 13 partial / 0 absent** commands and
  **30 implemented / 1 stub / 3 inert flags** among 34 pairs. The snapshot
  partition was **31 present / 0 stub / 3 inert** among the same 34 pairs; source
  mode selects semantic test assignments and the source-less dispatcher exists.
  Under the current no-legacy policy those three unimplemented flags are usage
  errors, not inert acceptance. See `STATUS.md` for the current LSP and other
  command status.
