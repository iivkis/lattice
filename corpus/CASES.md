# §14 reference corpus — legacy fixtures and current measurements

`corpus/spec/` contains ten legacy regression fixtures named §14.1 through
§14.10. They are **not verbatim copies of the current normative programs** in
[`docs/LATTICE_v3.0.6_SPEC.md`](../docs/LATTICE_v3.0.6_SPEC.md). `corpus/min/`
contains separate minimal reproductions for individual causes.

The normative source for this reconciliation is SPEC v3.0.6, SHA-256
`7f2f845694a711931169abdf6e58b682bb4653c848fdad78e05ef3fdeea0e9ee` (2032
lines). The fixture measurements below were taken on 2026-12-25 on commit
`3438000b28ff861a6185d4042659eacc44ddea5b`. **The 3/10 check-clean and 1/10
build-clean counts describe these legacy files only.** They are not a §16
conformance result and do not say that the current normative §14 programs parse
or check cleanly. The specification also contains §14.11 and §14.12; there are
no corresponding files in this ten-file matrix.

## Why the fixtures differ from the specification

A code-text comparison (ignoring comments and the fixtures' root `pub`) found
that §14.1 matches the current block after that root convention, while the other
fixtures retain older or adapted shapes. In particular:

| Fixture | Current-spec difference |
|---|---|
| 14.2 | The fixture has a simplified `ensures`, an `xs` fold state, `Lt`/`Eq`/`Gt`, and no `cong`; the current block has a two-sided `ensures` and the `fold`/`cong` form. |
| 14.3 | The fixture uses a three-component `expose_raw`, an unparameterized `vec_splat`, and `ptr_hi.rebuild(..., cap)`; the current block uses the two-component form and `ptr.rebuild(Region::merge(...))`. |
| 14.4 | The fixture is an older choreography shape with a two-result return and different send/refund handling; the current block includes the durable owed-credit result. |
| 14.5 | The fixture has an extra `const cap` and older capability-call/pattern forms; it is not the current block verbatim. |
| 14.6 | The fixture computes the energy with `for`; the current block uses `fold` (Appendix G-29). |
| 14.7 | The fixture declares `eff()`; the current block declares `eff(mmio)`. |
| 14.8 | The fixture uses manual `Free` impls instead of the current `#[derive(Free)]` and an older tuple-pattern form. Its comment claiming an angle-bracket spec normalization is stale: current §14.8 already uses `Result[...]`. |
| 14.9 | The fixture still passes `bot_token: own Secret[Bytes[64]]` and has no `net` capability; current §14.9 instead has `net: &Cap[net]` and no token in `send_text`. |
| 14.10 | The fixture omits the current `Schema` variant and uses square `Option[...]` forms; current §14.10 includes `Schema` and retains angle-bracket forms in parts of the FFI example. |

Thus a diagnostic from one of these files is a measurement of that file, not
proof of a defect in the corresponding current normative example. Fixture
drift is tracked in `DEVIATIONS.md` D-61; residual normative FFI bracket forms
are tracked in D-62. No fixture was rewritten during this documentation pass.

## Fixture conventions

Where a fixture adds root `pub`, it is a policy-root convention for this
`corpus/lat.toml` (`kind = "lib"`), not a claim that the corresponding normative
block contains that modifier. The fixtures' comments and visibility changes are
not evidence of verbatim spec provenance; the comparison above is authoritative
for this reconciliation.

## Measurement method

For every fixture, `lat check <file> --json` and
`lat build <file> --target llvm -o /tmp/<fixture>` were run independently. A
build exit of 1 is a rejection, not a native artifact. The `corpus14` integration
test pins the **first** `check` diagnostic; the build outcomes below were
measured separately. Omitting `-o` is a CLI usage error (exit 2), not a compiler
verdict, and is not included in this matrix.

```bash
lat check corpus/spec/14.2_bin_search.lat      # first diagnostic, one line
lat check corpus/min/slice_bounds_goal.lat     # closed D-19 regression: clean
lat build corpus/spec/14.1_safe_swap.lat --target llvm -o /tmp/14.1_safe_swap
cargo test -p lattice-cli --test corpus14      # first diagnostics pinned
```

**Current fixture snapshot: check-clean 3/10 (14.1, 14.6, 14.10); build-clean
1/10 (14.1).** The other seven fixtures stop at checker diagnostics. The two
check-clean fixtures with build failures have different boundaries: 14.6 fails
native entry result ABI, while 14.10 fails LIR validation.

| § | `check` diagnostics | `build --target llvm` | Interpretation |
|---|---|---|---|
| 14.1 | clean | **clean; native executable emitted** | This fixture passes both frontend and backend build. |
| 14.2 | two `E2002/UNPROVABLE` | `E2002/UNPROVABLE` | The legacy fixture's quantified/implication contracts are outside the supported fragment; see D-60. The three D-19 minimal causes are separately closed. |
| 14.3 | `E3001/DOUBLE_CONSUME` (`ptr`) | same checker rejection | The legacy raw-pointer fixture stops at ownership before backend validation. Builtin signature gap D-21a remains separately visible in `unknown_callee_type.lat`. |
| 14.4 | `E1004/UNKNOWN_NAME` (`try_debit`) | same checker rejection | The helper is absent from this legacy fixture; D-26 correctly rejects the unknown call. This is not a current-spec conformance verdict. |
| 14.5 | `E1004/UNKNOWN_NAME` (`http::parse_id_and_bearer`) | same checker rejection | The helper is absent from this legacy fixture; D-26 correctly rejects it. |
| 14.6 | clean | `E5005/ENTRY_ABI` | Frontend passes for this fixture; native `main` cannot return its `Result[f64, u32]`. See D-59. |
| 14.7 | `E3001/DOUBLE_CONSUME` (`st`) | same checker rejection | The legacy fixture stops at ownership; D-21a is separately tracked by its minimal reproduction. |
| 14.8 | `E3005/CAP_MISSING` (`sql`) | same checker rejection | This legacy fixture has no reachable `sql` capability and also differs from the current derive-based block. It does not validate current §14.8. |
| 14.9 | `E3005/CAP_MISSING` (`net`), `E7001/DEAD_DECL`, `E7012/DISCONNECTED` | same checker rejection | This is the old Secret/no-cap fixture, not current §14.9. The specific implementation state-capability reproduction is clean (D-21b); fixture drift is D-61. |
| 14.10 | clean | `E5006/LIR_INVALID` (`sql::exec_raw`) | Frontend passes for this fixture, but its LIR region/signature return count is inconsistent. This is separate from native entry ABI. |

The earlier “2 of 10” and “other eight” wording was a pre-fix snapshot, not the
current measurement. D-20 ownership and D-26 unknown-call handling are closed
for their own reproductions; D-19a/b/c and D-21b also have current clean
reproductions. None of those closures makes the legacy corpus green or proves
current-spec conformance.

### Historical implementation-defect counter and current disposition

The earlier counter had five causes and five unique rows. It is retained as a
historical classification, with the current disposition made explicit:

| # | Cause | Historical rows | Current status and evidence |
|---|---|---|---|
| 1 | D-19a `a.len()` had no axiom tying it to `n` | 14.2, 14.6 | **closed for the minimal reproduction**: `arr_len_axiom.lat` and the 14.6 fixture check clean. |
| 2 | D-19b the slice goal named `#v<id>`, not the source `hi` | 14.6 | **closed for the minimal reproduction**: `slice_bounds_goal.lat` checks clean. |
| 3 | D-19c `mid(lo,hi)` had no bounds lemma (§6.3 `mid_half`) | 14.2 | **closed for the minimal reproduction**: `mid_bounds.lat` checks clean. The 14.2 fixture now fails on its quantified contracts instead. |
| 4 | D-21a no signature table for builtin operations | 14.3, 14.7 | **open**: both legacy fixtures and `unknown_callee_type.lat` retain `E3001`; the fixtures may fail earlier for ownership. |
| 5 | D-21b `&Cap` in `stream fn state(…)` was not a capability | 14.9(a) | **closed for the implementation**: `cap_in_stream_state.lat` is clean. The old 14.9 fixture still lacks a capability because it differs from current §14.9 (D-61). |

The current §14.2 fixture `E2002` diagnostics are therefore not evidence that
D-19a/c remain open. Quantified/implication contract support remains an open
boundary (D-60 in `DEVIATIONS.md`).

D-22's historical source-level check is recorded in `DEVIATIONS.md`; it does
not make the current 14.4 legacy fixture clean. D-23 — a literal tail expression
was dropped on the way out of a function, so `pub fn seven() -> u64 { 7 }`
returned nothing — was found while writing the `E8002` end-to-end test and is
fixed. Those historical fixes are separate from the later D-19/D-21b closures.

## Specification text versus the old errata notes

The current specification itself says that E-02/E-03/E-04 are closed in Appendix
E. That statement must be read at the referenced locations, not used to rewrite
the history of the legacy fixtures:

- **E-02 (§14.9 capability), closed in the current spec.** §4.4 explicitly
  describes `&Cap` in stream/async state as closing E-02, §14.9 now contains
  `net: &Cap[net]`, and Appendix E R-21 records that correction. The old 14.9
  fixture still has the pre-correction Secret/token shape; its `E3005` is a
  legacy-fixture result, not an open erratum in the current spec text.
- **Historical corpus E-03 (`Result` brackets), resolved in §14.8 text.** The
  current §14.8 block uses `Result[Option[Self::Id], u32]`, not the angle form
  quoted by the old fixture comment. Appendix E's separately named E-03/R-19 is
  the CLI inventory/`run --json` issue; it is not the same historical bracket
  report. Residual angle-bracket forms in the normative FFI examples are still
  an audit item (D-62), so this is not a blanket claim that every generic
  spelling in the specification is normalized.
- **E-04 (manifest defaults), closed in the current spec.** §1.2 now contains
  the normative defaults table, including `profile = "strict"`,
  `executor = "multi"`, `deterministic = false`, `budget_steps = 20000`, and
  `allowed = []`; Appendix E R-18 records the loader/defaults correction. This
  is a specification-text status, not a claim of exhaustive manifest
  implementation conformance.
- **E-01 (§14.4), withdrawn as a historical report.** At the time it was filed,
  §4.4 alone was used to infer a missing capability, but §9 discharges `eff(net)`
  at chor level through EPP injection. The old `E3005` observation is retained
  only as history: the current legacy fixture stops earlier at
  `E1004/UNKNOWN_NAME` for `try_debit`, and withdrawing E-01 does not make that
  fixture clean or prove EPP/backend conformance.

## Minimal reproductions

Each file states its expectation in its header comment. These are isolated
regressions, not substitutes for the normative §14 programs.

| File | Expectation | Why |
|---|---|---|
| `copy_let_bound.lat` | clean | `let x = g(); x + x` — a `Copy` scalar from a call |
| `copy_tuple_bound.lat` | clean | a tuple of `Copy` elements from a call |
| `copy_struct_bound.lat` | clean | a struct whose fields are all `Copy` is `Copy` (§4.1) |
| `divergent_free.lat` | clean (D-20 fixed) | `if c { v.free(); return 0 }` then `v.free()` — exclusive paths |
| `arr_len_axiom.lat` | **clean (D-19a closed)** | `a.len()` now equals the array's `n`; a false `ensures ret == n + 1` remains an `E2002` negative control |
| `slice_bounds_goal.lat` | **clean (D-19b closed)** | the goal names source `lo`/`hi`; removing `hi <= n` remains an `E2002` negative control |
| `mid_bounds.lat` | **clean (D-19c closed)** | `mid(lo,hi)` now has the bounds facts needed by `a[mid]`; changing the index to `a[hi]` remains an `E2002` negative control |
| `unknown_callee_type.lat` | `E3001` (open, D-21a) | builtin results (`read[u32]`, `vec_splat`) still lack complete signature typing |
| `cap_in_stream_state.lat` | **clean (D-21b closed)** | a `&Cap` carried in `stream fn state(…)` is reachable; removing `net_cap` remains an `E3005` negative control |
| `effect_without_cap.lat` | `E3005` (**correct**) | the §4.4 capability rule; it is a negative control, not a reproduction of the current normative §14.9 example |

## 14.6 is a check-pass, not a native-entry pass

`lat check corpus/spec/14.6_window_energy.lat --json` returns `[]`. The slice
and loop obligations pass for this legacy fixture, but
`lat build ... --target llvm` stops with `E5005/ENTRY_ABI`: native `main`
supports void, bool and integer results, while this entry returns
`Result[f64, u32]`. This is a native result-ABI boundary (D-59), not a remaining
slice-bounds diagnostic or evidence of full native-entry conformance.

## 14.10 is a check-pass, not a build-pass

`lat check corpus/spec/14.10_sqlite_zero_unsafe_basis.lat --json` returns `[]`.
That verdict covers the frontend only for this legacy fixture: its six `bind`
signatures, two `#[foreign]` opaque types, sealed `Tx` alias and `try` recovery
bodies do not make the native build pass. The build stops with
`E5006/LIR_INVALID` because `sql::exec_raw` has a region/signature return-count
mismatch.

This says nothing about FFI conformance. The current CLI does not enable the
`clang -fsyntax-only` bind preflight (`Options::default().preflight = false`;
`opts_for` does not override it), and the library preflight result is not wired
into the CLI diagnostic path (D-08). A fresh probe changed the fixture's header
to `definitely_missing_lattice_header.h`; `lat check --json` still returned `[]`
with exit 0. Thus no real-header validation or `E5003/HEADER_MISMATCH` result is
claimed for this path. The current normative §14.10 also differs from this
fixture (D-61/D-62), so neither result is a current-spec FFI verdict.
