# §14 reference corpus — harness and case table

`corpus/spec/` holds the ten normative programs of SPEC §14, verbatim except
for two documented normalisations. `corpus/min/` holds one minimal reproduction
per *distinct cause*, so a row in the table below can be re-checked in isolation.

**Status: the harness is ready; the corpus is not green — 2 of 10 pass `lat
check`, 1 of 10 builds (see the two columns below).** The number that
matters is not "how many of the ten pass" — it is **how many causes are still
unexplained**, and those are listed by name at the end of this file. Every row is
classified, so the count of open defects is a measurement and not a score.

```bash
lat check corpus/spec/14.2_bin_search.lat      # first diagnostic, one line
lat check corpus/min/slice_bounds_goal.lat     # the cause, isolated
lat build corpus/spec/14.1_safe_swap.lat --target llvm -o /tmp/14.1_safe_swap
cargo test -p lattice-cli --test corpus14      # first diagnostics pinned; build snapshot measured separately
```

The build column uses an explicit `-o`. Omitting `-o` is a usage error (exit 2),
not a compiler verdict, and is not counted in the build snapshot.

## Conventions

- **Roots.** A §14 program is a library item, so its entry function is declared
  `pub`; otherwise §8's `E7001/DEAD_DECL` fires on a function that nothing in the
  fixture calls. This is a *fixture* artifact: once the manifest is read (§1.2,
  D-06) `kind = "lib"` makes `pub` functions policy roots by themselves and the
  modifier can go.
- **No other edit.** Bodies, contracts and helper calls are the spec's.
- **Normalisations.** §14.8 writes `Result<Option[Self::Id], u32>`; the fixture
  uses the §3.1 grammar's `Result[...]` (the angle brackets are a spec typo —
  errata E-03). §14.10 differs only in where argument lists wrap.

## The ten programs

Two independent measurements per program: `lat check` (the checker) and
`lat build --target llvm` (checker **and** backend, with clang when available).
The snapshot below was measured on 2026-12-25; the first-diagnostic column is
also pinned by `crates/lattice-cli/tests/corpus14.rs`.

**check: 2 of 10** (14.1, 14.10). **build: 1 of 10** (14.1). Thus 14.1 passes
both frontend and backend build for this fixture, while 14.10 remains only a
frontend pass:
its build stops with `E5006/LIR_INVALID` (`sql::exec_raw` returns zero values
where the LIR signature requires one). The other eight programs stop at their
checker diagnostic, so no codegen claim is made for them.

| § | `check` | `build --target llvm` | First diagnostic / boundary | Isolated by | Status |
|---|---|---|---|---|---|
| 14.1 | clean | **clean; native executable emitted** | D-28 fixed; the typed aggregate-update path works for this fixture | `corpus/d28/`; `suite1_4/swap.lat` (c-shared) | check and build pass for this fixture |
| 14.2 | `E2002` | stops at the same checker diagnostic | loop invariant; `a.len()`/`mid` obligations remain open | `arr_len_axiom`, `mid_bounds` | open (D-19) |
| 14.3 | `E3001` | stops at the same checker diagnostic | `ptr` is used after it was consumed; builtin result typing remains open | `unknown_callee_type` | open (D-21) |
| 14.4 | `E1004` | stops at the same checker diagnostic | `try_debit` is undeclared; the helper exists only in a comment | D-26; no dedicated fixture | fixture gap; D-26 rejects the unknown call correctly |
| 14.5 | `E1004` | stops at the same checker diagnostic | `http::parse_id_and_bearer` is undeclared | D-26; no dedicated fixture | fixture gap; D-26 rejects the unknown call correctly |
| 14.6 | `E2002` | stops at the same checker diagnostic | slice bounds; the goal names an internal value rather than the source `hi` | `slice_bounds_goal` | open (D-19) |
| 14.7 | `E3001` | stops at the same checker diagnostic | `st` is used after it was consumed; builtin signature remains open | `unknown_callee_type` | open (D-21) |
| 14.8 | `E3005` | stops at the same checker diagnostic | `sql` has no reachable `&Cap` | `effect_without_cap` (rule; `net`) | open capability gap; D-20 is separate |
| 14.9 | `E3005` | stops at the same checker diagnostic | **(a)** D-21b: `&Cap` in `stream fn state(…)` is not counted; **(b)** E-02: the normative example has no capability | `cap_in_stream_state` | (a) counter 1, (b) counter 2 |
| 14.10 | clean | **`E5006/LIR_INVALID`** | frontend passes, but `sql::exec_raw` has a region/signature return-count mismatch | `sql::exec_raw`; no dedicated fixture | check closed; build open |

(`(check)` in an older snapshot meant that build stopped at the same diagnostic
as `check`; it never meant that codegen was tested.) Two programs check cleanly,
but only 14.1 also builds. The D-20 ownership gap and D-26 unknown-call handling
are closed for their own reproductions; they do not make the whole corpus green.

**Front-end counter 1 — implementation defects: 5 causes, 5 unique rows.**
These counters classify checker diagnostics; the 14.10 LIR/backend mismatch is
an additional backend-only boundary, not a sixth front-end cause.

| # | Cause | Where | Rows |
|---|---|---|---|
| 1 | D-19a `a.len()` has no axiom tying it to `n` | ghost model | 14.2, 14.6 |
| 2 | D-19b the slice goal names `#v<id>`, not the source `hi` | ghost model / goal naming | 14.6 |
| 3 | D-19c `mid(lo,hi)` has no bounds lemma (§6.3 `mid_half`) | ghost model | 14.2 |
| 4 | D-21a no signature table for builtin operations | front end | 14.3, 14.7 |
| 5 | D-21b `&Cap` in `stream fn state(…)` is not a capability | effects (§4.4) | 14.9(a) |

**Counter 2 — pending spec decisions: 1 errata, 1 row.**

| # | Erratum | Question | Rows |
|---|---|---|---|
| 1 | E-02 (§14.9) | the spec's `stream fn` declares `eff(net)` with no capability anywhere in `state(…)`; §4.4 requires one | 14.9(b) |

**14.9 is the only program in both counters**, and it stays there until E-02 is
accepted: 14.9(a) is a defect in this implementation (a `&Cap` that *is* in
`state(…)` must be reachable — `corpus/min/cap_in_stream_state.lat` isolates it),
14.9(b) is a hole in the spec's own example, which no amount of code can close.
Closing counter 1 does not close 14.9; accepting E-02 does not either.

D-22's historical source-level check is recorded in `DEVIATIONS.md`; it does
not make the current 14.4 fixture clean. D-23 — a literal tail expression was
dropped on the way out of a function, so `pub fn seven() -> u64 { 7 }` returned
nothing — was found while writing the `E8002` end-to-end test and is fixed.
Neither moved any row off counter 1 by itself.

## Minimal reproductions

Each file states its expectation in its header comment.

| File | Expectation | Why |
|---|---|---|
| `copy_let_bound.lat` | clean | `let x = g(); x + x` — a `Copy` scalar from a call |
| `copy_tuple_bound.lat` | clean | a tuple of `Copy` elements from a call |
| `copy_struct_bound.lat` | clean | a struct whose fields are all `Copy` is `Copy` (§4.1) |
| `divergent_free.lat` | clean (D-20 fixed) | `if c { v.free(); return 0 }` then `v.free()` — exclusive paths |
| `arr_len_axiom.lat` | `E2002` (open) | `a.len()` must equal the array's `n` |
| `slice_bounds_goal.lat` | `E2002` (open) | the goal must name `hi`, not `#v<id>` |
| `mid_bounds.lat` | `E2002` (open) | `mid(lo,hi)` needs `lo <= mid < hi` (§6.3 `mid_half`) |
| `unknown_callee_type.lat` | `E3001` (open) | builtin results (`read[u32]`, `vec_splat`) typed by name |
| `cap_in_stream_state.lat` | `E3005` (open) | a `&Cap` carried in `stream fn state(…)` |
| `effect_without_cap.lat` | `E3005` (**correct**) | the §4.4 capability rule; it does not reproduce 14.4's current unknown-name diagnostic |

## Errata

**E-01 (§14.4) — withdrawn; historical snapshot.** This was filed as an errata
on the strength of §4.4 alone. It is not one: §9 states that "*`eff(net)` at
chor level is discharged by EPP injection; other caps are per-node parameters*",
so a `chor fn` needs no `&Cap[net]` parameter. At the snapshot when this
erratum was filed, the diagnostic was `E3005` at
`14.4_atomic_transfer.lat:9:5`, the `chor fn` declaration, and was treated as
an implementation defect (D-22). That observation is retained as history, not
as the current verdict: the current fixture stops earlier at line 15 with
`E1004/UNKNOWN_NAME` for `try_debit`, so the old `E3005` observation is not
reproduced by the current program. The table row above is authoritative;
withdrawing E-01 neither makes 14.4 clean nor proves EPP/backend conformance.

**E-02 (§14.9).** `stream fn bot_step` declares `eff(net)` and its `state(…)`
carries no capability at all, so §4.4's requirement has nothing to attach to.
This one is *not* discharged by EPP injection (§9 speaks only about `chor fn`),
which is why it stays an errata and E-01 does not. Proposed fix: the example adds
`net_cap: &Cap[net]` to `state(…)`; the implementation-side half (state bindings
must count as reachable, §4.4 "async/stream state") is D-21(b), and the canonical
fixture is left as the spec wrote it until the errata is accepted.

**E-03 (§14.8).** The trait method is written
`Result<Option[Self::Id], u32>`; §3.1 spells generic arguments `[…]`
everywhere else, and the parser rejects the angle form. Proposed fix: use
`Result[Option[Self::Id], u32]` (the fixture's normalisation).

Only E-02 and E-03 remain: both are statements about the *specification*. The
implementation change E-02 implies (`&Cap` in `state(…)`) is D-21(b) with its own
reproduction, and the canonical fixture keeps the spec's text until the errata is
accepted — `corpus/min/cap_in_stream_state.lat` is the isolated variant, not a
patch to §14.9.

## 14.10 is a check-pass, not a build-pass

`lat check corpus/spec/14.10_sqlite_zero_unsafe_basis.lat --json` → `[]`. That
verdict covers the front end only: the six `bind` signatures, the two
`#[foreign]` opaque types, the sealed `Tx` alias, and the `try`-recovery bodies.
The current native build instead stops with `E5006/LIR_INVALID` because
`sql::exec_raw` has a region/signature return-count mismatch. It says **nothing
about FFI**: §7.2's header validation (`clang -fsyntax-only` against a real
`sqlite3.h`) is not implemented and `E5003/HEADER_MISMATCH` is not raised by
anything (D-08). The fixture has no header at all — the binds declare
`header = "sqlite3.h"` but no preflight runs, so this is neither a stub nor a
real header check.
