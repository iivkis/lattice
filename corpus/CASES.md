# LATTICE regression corpus

`corpus/min/` contains isolated positive and negative regressions for the
checker. Each file is classified by its first diagnostic in
`crates/lattice-cli/tests/corpus_min.rs`; the same expectations are listed
below. A clean result and a rejection are both useful: they pin the behaviour
that must not change silently.

The normative §14 programs remain in
[`docs/spec/LATTICE_v3.0.6_SPEC.md`](../docs/spec/LATTICE_v3.0.6_SPEC.md). The integration
test `crates/lattice-cli/tests/normative_examples.rs` extracts their current
`lat` blocks directly from that document and records the current frontend
verdict. For the policy-root convention only, the test adds root `pub` in memory;
it does not edit the specification or create fixture files in the repository.
This directory does not duplicate them as a second, diverging fixture corpus.
No result here is a §16 conformance claim.

| §14 example | Current `lat check` verdict |
|---|---|
| 14.1 `safe_swap` | clean |
| 14.2 `bin_search` | clean |
| 14.3 `raw_vec_xor` | `E1002` (current parser gap) |
| 14.4 `atomic_transfer` | `E1002` (current parser gap) |
| 14.5 `handle_delete_note` | `E1004/UNKNOWN_NAME` (missing helper) |
| 14.6 `window_energy` | clean |
| 14.7 `uart_tx_byte` | `E5001/RAW_ESCAPE` (§7.1 refused, D-87) |
| 14.8 `clean_users_service` | `E3005/CAP_MISSING` |
| 14.9 `telegram_bot_step` | clean |
| 14.10 `sqlite_zero_unsafe_basis` | `unchecked` (the frontend accepts it; the §7.2 preflight cannot match a real `sqlite3.h` here — D-02/D-08) |
| 14.11 | `E1002:ASYNC_REMOVED` (surface removed, D-104) |
| 14.12 | `E1002` (current parser gap) |

§14.10a is an extension fragment inside `mod sql` of §14.10, not a standalone
program, so it is not a row in this standalone-example matrix. A rejection is an
explicit implementation boundary, not a compatibility requirement. The test is
updated with the implementation when a current normative example becomes
supported; it never restores an old fixture to make a check pass.

## Minimal reproductions

| File | Expectation | Why |
|---|---|---|
| `copy_let_bound.lat` | clean | `let x = g(); x + x` — a `Copy` scalar from a call |
| `copy_tuple_bound.lat` | clean | a tuple of `Copy` elements from a call |
| `copy_struct_bound.lat` | clean | a struct whose fields are all `Copy` is `Copy` (§4.1) |
| `divergent_free.lat` | clean (D-20 fixed) | `if c { v.free(); return 0 }` then `v.free()` — exclusive paths |
| `arr_len_axiom.lat` | **clean (D-19a closed)** | `a.len()` equals the array's `n`; a false `ensures ret == n + 1` remains an `E2002` negative control |
| `slice_bounds_goal.lat` | **clean (D-19b closed)** | the goal names source `lo`/`hi`; removing `hi <= n` remains an `E2002` negative control |
| `mid_bounds.lat` | **clean (D-19c closed)** | `mid(lo,hi)` has the bounds facts needed by `a[mid]`; changing the index to `a[hi]` remains an `E2002` negative control |
| `unknown_callee_type.lat` | `E3001` (open, D-21a) | a §7.1 `read[u32]` result still lacks signature typing; the bare call keeps the cause measurable now that `unsafe { }` is refused |
| `raw_escape_refused.lat` | `E5001/RAW_ESCAPE` (**closed, D-87 P0**) | `unsafe { }` used to lower as a safe block; §7.1 surface is refused until it has real semantics |
| `cap_in_stream_state.lat` | **clean (D-21b closed)** | a `&Cap` carried in `stream fn state(…)` is reachable; removing `net_cap` remains an `E3005` negative control |
| `effect_without_cap.lat` | `E3005` (**correct**) | the §4.4 capability rule; this is a negative control |
| `derived_body.lat` | clean | `derived;` — the body is the term `ensures ret == e` defines |
| `derived_undefined.lat` | `E4001/DERIVED_UNDEFINED` (**correct**) | a relation (`ret >= x`) never determines a body |
| `derived_ambiguous.lat` | `E4001/DERIVED_AMBIGUOUS` (**correct**) | two definitions would make the body a choice |
| `cost_unbounded.lat` | `E4007/COST_UNBOUNDED` (**correct, D-109**) | `cost(time <= 2, work <= 2)` over a loop on `n` is false for a large enough `n` (2, not 1: `<= 1` also draws the D-01 minimum rule); the same file's `sum_ok` with `time <= n` is clean |
| `derived_spec_term.lat` | `E4001/DERIVED_BODY` (**correct**) | `old(..)` names the pre-state; a body cannot return it |
| `iterate_form.lat` | clean (D-119 Block 6) | `for x in &v` desugars to the range fold; the `own` vector is borrowed, not consumed |
| `iterate_computed_head.lat` | `E1002` (**correct**, D-119 Block 6) | a computed collection head would re-evaluate per iteration; bind it with `let` |

Run the pinned checks with:

```bash
cargo test -p lattice-cli --test corpus_min
cargo test -p lattice-cli --test normative_examples
lat check corpus/min/arr_len_axiom.lat --json
```

## Other regression suites

- `corpus/d28/` — three-layer erasure and layout regressions.
- `corpus/suite1_4/` — ownership, borrow, leak and closure-capture cases; see
  its `README.md` for expected diagnostics.
- `corpus/suite31/` — grammar, configuration and target-gated cases; see its
  `README.md`.
