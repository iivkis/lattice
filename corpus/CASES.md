# §14 reference corpus — harness and case table

`corpus/spec/` holds the ten normative programs of SPEC §14, verbatim except
for two documented normalisations. `corpus/min/` holds one minimal reproduction
per *distinct cause*, so a row in the table below can be re-checked in isolation.

The number that matters is not "how many of the ten pass" — it is **how many
causes are still unexplained**. Every row is classified, so the count of open
defects is a measurement and not a score.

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

`lat check` first diagnostic after the harness fix. "Class" is the defect
family, not the symptom.

| § | First diagnostic | Class | Isolated by | Status |
|---|---|---|---|---|
| 14.1 | — (clean) | fixture defect: no root | `corpus/spec/14.1` | **closed** |
| 14.2 | `E2002` loop invariant holds at entry | checker gap: `a.len()` has no axiom; `mid` has no bounds | `arr_len_axiom`, `mid_bounds` | open |
| 14.3 | `E3001` `mask` is used after it was consumed | compiler bug: an unknown callee's result is typed by the callee's name | `unknown_callee_type` | open |
| 14.4 | `E3005` effect `net` has no reachable `&Cap` | **errata E-01**: the example declares `eff(net)` and no `&Cap[net]` | `effect_without_cap` | blocked on spec |
| 14.5 | `E3001` `bearer` is used after it was consumed | checker gap: a `return` path consumes for the fall-through path too | `divergent_free` | open |
| 14.6 | `E2002` slice bounds within the array | compiler bug: the goal names `#v<id>`, not the source `hi` | `slice_bounds_goal` | open |
| 14.7 | `E3001` `st` is used after it was consumed | compiler bug (same family as 14.3): builtin method result typed by name | `unknown_callee_type` | open |
| 14.8 | `E3001` `dto` is used after it was consumed | checker gap (same as 14.5) | `divergent_free` | open |
| 14.9 | `E3005` effect `net` has no reachable `&Cap` | **errata E-02** (no capability at all) **and** checker gap (`&Cap` in `state` is not a capability) | `cap_in_stream_state` | blocked on spec + open |
| 14.10 | — (clean) | compiler bug: call results typed by callee name (fixed) | `copy_let_bound`, `copy_tuple_bound` | **closed** |

Closed: 2. Open with a named cause: 8 — four compiler bugs/checker gaps in the
front end (14.3/14.7 one cause, 14.6 another), two checker gaps in ownership
(14.5/14.8 one cause), two in the ghost model (14.2), one capability reachability
gap (14.9), and two rows that cannot be honest until the spec is amended.

## Minimal reproductions

Each file states its expectation in its header comment.

| File | Expectation | Why |
|---|---|---|
| `copy_let_bound.lat` | clean | `let x = g(); x + x` — a `Copy` scalar from a call |
| `copy_tuple_bound.lat` | clean | a tuple of `Copy` elements from a call |
| `copy_struct_bound.lat` | clean | a struct whose fields are all `Copy` is `Copy` (§4.1) |
| `divergent_free.lat` | `E3001` (open) | `if c { v.free(); return 0 }` then `v.free()` — exclusive paths |
| `arr_len_axiom.lat` | `E2002` (open) | `a.len()` must equal the array's `n` |
| `slice_bounds_goal.lat` | `E2002` (open) | the goal must name `hi`, not `#v<id>` |
| `mid_bounds.lat` | `E2002` (open) | `mid(lo,hi)` needs `lo <= mid < hi` (§6.3 `mid_half`) |
| `unknown_callee_type.lat` | `E3001` (open) | builtin results (`read[u32]`, `vec_splat`) typed by name |
| `cap_in_stream_state.lat` | `E3005` (open) | a `&Cap` carried in `stream fn state(…)` |
| `effect_without_cap.lat` | `E3005` (**correct**) | the rule that makes E-01/E-02 errata |

## Errata

**E-01 (§14.4).** `chor fn atomic_transfer` declares `eff(sql, net)` with
capabilities `&Cap[sql]` only. §4.4 requires every effect to be backed by a
reachable `&Cap`, and `corpus/min/effect_without_cap.lat` shows the checker
enforces exactly that. Proposed fix: add `net_cap@bank_a: &Cap[net]` (and, if
the second endpoint needs it, `net_cap@bank_b: &Cap[net]`) to the parameter list.
Verified: with the capability added the program reaches the next diagnostic only.

**E-02 (§14.9).** `stream fn bot_step` declares `eff(net)` and its `state(…)`
carries no capability at all — the same contradiction as E-01, but here it
cannot even be repaired by the user, because the implementation does not look
for `&Cap` in `state(…)`. Proposed fix (two parts): the example adds
`net_cap: &Cap[net]` to `state(…)`, and the checker treats state bindings as
being in scope for capability reachability (§4.5/§4.6 make state part of the
function's parameters).

**E-03 (§14.8).** The trait method is written
`Result<Option[Self::Id], u32>`; §3.1 spells generic arguments `[…]`
everywhere else, and the parser rejects the angle form. Proposed fix: use
`Result[Option[Self::Id], u32]` (the fixture's normalisation).

None of the three is "fixed in the checker to make the example pass": two are
statements about the *specification*, and the one implementation change they
imply (`&Cap` in `state(…)`) is recorded as a checker gap with its own
reproduction.
