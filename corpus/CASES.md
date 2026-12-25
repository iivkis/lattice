# §14 reference corpus — harness and case table

`corpus/spec/` holds the ten normative programs of SPEC §14, verbatim except
for two documented normalisations. `corpus/min/` holds one minimal reproduction
per *distinct cause*, so a row in the table below can be re-checked in isolation.

**Status: the harness is ready; the corpus is not green — 2 of 10 pass `lat
check`, 0 of 10 build (see the two columns below).** The number that
matters is not "how many of the ten pass" — it is **how many causes are still
unexplained**, and those are listed by name at the end of this file. Every row is
classified, so the count of open defects is a measurement and not a score.

```bash
lat check corpus/spec/14.2_bin_search.lat      # first diagnostic, one line
lat check corpus/min/slice_bounds_goal.lat     # the cause, isolated
cargo test -p lattice-cli --test corpus14      # the table below, pinned
```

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

Two independent measurements per program, because they fail at different layers:
`lat check` (the checker) and `lat build --target llvm` (checker **and**
backend, clang actually runs). "Class" is the defect family, not the symptom.

**check-only: 2 of 10** (14.1, 14.10). **build: 0 of 10** — the two that
pass the checker fail in codegen: 14.1 reaches D-29 (LIR calls pass an aggregate
as `i64`), and 14.10 emits `add ptr 0, 0` (a constant typed as a pointer).
14.4 now stops earlier on an undeclared helper; its historical `chor` backend
failure (D-09) is not reached by the verbatim fixture anymore. "2/10" without
the word *check* would claim the backend half.

| § | `check` | `build` | First diagnostic | Class | Isolated by | Status |
|---|---|---|---|---|---|---|
| 14.1 | clean | **`E5005` clang** | — | D-28 fixed (the `Fin` params survive, the index is a parameter); what remains is D-29: `arr.set` reaches the backend as `call i64 @lat_Arr__set(i64 %v0, …)` with `%v0` a `ptr` | `corpus/suite1_4/swap.lat`, `corpus/d28/` | check closed; build open (D-29) |
| 14.2 | `E2002` | (check) | loop invariant holds at entry | checker gap: `a.len()` has no axiom; `mid` has no bounds | `arr_len_axiom`, `mid_bounds` | open |
| 14.3 | `E3001` | (check) | `mask` is used after it was consumed | compiler bug: an unknown (builtin) callee's result is typed by the callee's name — D-18 closed *declared* signatures, not builtins | `unknown_callee_type` | open (D-21) |
| 14.4 | `E1004` | (check) | `try_debit` is undeclared | D-26 fixed: the helper exists only in a comment; D-22's EPP rule is fixed, but this fixture cannot reach the historical D-09 backend failure | `effect_without_cap` (D-22) | fixture gap; D-26 closed |
| 14.5 | `E1004` | (check) | `http::parse_id_and_bearer` is undeclared | D-26 fixed: the external path has no import or declaration; D-20's divergent ownership is fixed separately | `divergent_free` (D-20) | fixture gap; D-26/D-20 closed |
| 14.6 | `E2002` | (check) | slice bounds within the array | compiler bug: the goal names `#v<id>`, not the source `hi` | `slice_bounds_goal` | open |
| 14.7 | `E3001` | (check) | `st` is used after it was consumed | same as 14.3: `mmio.read[u32]` has no declared signature to resolve | `unknown_callee_type` | open (D-21) |
| 14.8 | `E3005` | (check) | effect `sql` has no reachable `&Cap` | D-20 fixed; `register_user` declares `eff(sql)` without a reachable capability (§4.4) | `divergent_free` (D-20) | fixture gap; D-20 closed |
| 14.9 | `E3005` | (check) | effect `net` has no reachable `&Cap` | **(a) implementation defect D-21b**: a `&Cap` in `stream fn state(…)` is not counted, against §4.4; **(b) errata E-02**: the spec's example carries no capability at all | `cap_in_stream_state` (a) | (a) counter 1, (b) counter 2 |
| 14.10 | clean | **`E5005` clang** | — | codegen: `add ptr 0, 0` (same family as 14.4's historical failure, tracked under D-28) | `copy_let_bound` | check closed; build open |

(`(check)` in the `build` column means the build stops at the same diagnostic as
`check` — there is nothing to say about codegen for a program the checker
rejects.)

| § | First diagnostic | Class | Isolated by | Status |
|---|---|---|---|---|
| 14.1 | — (clean) | fixture defect: no root | `corpus/spec/14.1` | **closed** |
| 14.2 | `E2002` loop invariant holds at entry | checker gap: `a.len()` has no axiom; `mid` has no bounds | `arr_len_axiom`, `mid_bounds` | open |
| 14.3 | `E3001` `mask` is used after it was consumed | compiler bug: an unknown (builtin) callee's result is typed by the callee's name — D-18 closed *declared* signatures, not builtins | `unknown_callee_type` | open (D-21) |
| 14.4 | `E1004` `try_debit` is undeclared | D-26 fixed; the helper is only in a comment. D-22's `chor`-only EPP injection remains fixed | `effect_without_cap` (D-22) | fixture gap (Core projection still D-09) |
| 14.5 | `E1004` `http::parse_id_and_bearer` is undeclared | D-26 fixed; the external path has no import or declaration | `divergent_free` (D-20) | fixture gap; D-20 closed |
| 14.6 | `E2002` slice bounds within the array | compiler bug: the goal names `#v<id>`, not the source `hi` | `slice_bounds_goal` | open |
| 14.7 | `E3001` `st` is used after it was consumed | same as 14.3: `mmio.read[u32]` has no declared signature to resolve | `unknown_callee_type` | open (D-21) |
| 14.8 | `E3005` effect `sql` has no reachable `&Cap` | D-20 fixed; `register_user` declares `eff(sql)` without a capability | `divergent_free` (D-20) | fixture gap; D-20 closed |
| 14.9 | `E3005` effect `net` has no reachable `&Cap` | **(a) implementation defect D-21b**: a `&Cap` in `stream fn state(…)` is not counted, against §4.4 — confirmed by experiment; **(b) errata E-02**: the spec's example carries no capability at all | `cap_in_stream_state` (a) | **(a) counter 1, (b) counter 2** |
| 14.10 | — (**check-pass on the fixture**) | compiler bug: call results typed by callee name (fixed) | `copy_let_bound`, `copy_tuple_bound` | **closed for `lat check`** |

Two programs check cleanly (14.1, 14.10) — **check-only**; the build column is
0 of 10. Eight do not check: five have open implementation causes, and three
(14.4/5/8) have missing fixture inputs or capabilities. The D-20 ownership gap
is closed; its minimal reproduction now checks cleanly. D-26 is also closed:
undeclared calls are now rejected instead of silently receiving a type.

**Counter 1 — implementation defects: 5 causes, 5 unique rows.**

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

D-22 was closed at source level (see the row below) and D-23 — a literal tail
expression was dropped on the way out of a function, so `pub fn seven() -> u64
{ 7 }` returned nothing — was found while writing the `E8002` end-to-end test and
is fixed. Neither moved any row off counter 1 by itself.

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
| `effect_without_cap.lat` | `E3005` (**correct**) | the §4.4 rule; shows E-02 is a spec contradiction, not a checker gap |

## Errata

**E-01 (§14.4) — withdrawn.** This was filed as an errata on the strength of
§4.4 alone. It is not one: §9 states that "*`eff(net)` at chor level is
discharged by EPP injection; other caps are per-node parameters*", so a
`chor fn` needs no `&Cap[net]` parameter. The diagnostic is raised on the
function itself — `E3005` at `14.4_atomic_transfer.lat:9:5`, the `chor fn`
declaration, not on a helper (the fixture has no helper bodies at all, only the
signatures in a comment) — and `EffectCert`/`check_effect` in the TCB have no
notion of an injected capability. That is an implementation defect, D-22.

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

## 14.10 is a check-pass, nothing more

`lat check corpus/spec/14.10_sqlite_zero_unsafe_basis.lat --json` → `[]`. That
verdict covers the front end only: the six `bind` signatures, the two
`#[foreign]` opaque types, the sealed `Tx` alias, and the `try`-recovery bodies.
It says **nothing about FFI**: §7.2's header validation (`clang -fsyntax-only`
against a real `sqlite3.h`) is not implemented and `E5003/HEADER_MISMATCH` is not
raised by anything (D-08). The fixture has no header at all — the binds declare
`header = "sqlite3.h"` but no preflight runs, so this is neither a stub nor a
real header check.
