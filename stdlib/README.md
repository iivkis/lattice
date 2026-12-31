# `stdlib/` — the LATTICE library layers (SPEC §12)

The spec defines three layers with a strict dependency rule
`core ← std ← stdx`.

Measured 2026-12-30 (this tree): all 15 `.lat` files in `core/` (7) and `std/`
(8) pass `lat check`; `cargo test -p lattice-cli --test stdlib` and the full
workspace run pass. (The first measurement of this table was 2026-12-27 on
`main` at `47bca2e`; the numbers below have been re-checked against the current
tree, not copied.) The 20 `pow10` and 13 `factorial` valid table entries are
runtime-checked. This is not a claim of complete §12.4/§16 conformance.

| Layer | Path | State in this repository |
|---|---|---|
| `core` (Layer 0 — types, fundamental traits, pure algorithms, `eff ∅`) | `stdlib/core/` | **partially written** — the type universe, the fundamental traits and the pure numeric helpers |
| `std` (Layer 1 — collections, text, iterators, sync, tasks, OS services behind traits) | `stdlib/std/` | **partially written** — the pure `fold` algorithms whose termination the verifier proves (`search`, `sort`, `numeric`), `sim` (deterministic test providers, [`docs/design/TESTABILITY.md`](../docs/design/TESTABILITY.md)), and `net`/`http` (reactor-backed connection workers and zero-copy request-head parsing, [`docs/design/REACTOR.md`](../docs/design/REACTOR.md)) |
| `stdx` (Layer 2 — databases, protocols, drivers, chor transport) | `stdlib/stdx/` | not written (DEVIATIONS D-01) |

Files are ordinary `.lat` units; `lat check stdlib/*/*.lat` must stay green, and
`cargo test -p lattice-cli --test stdlib` enforces exactly that, so a library file
that stops checking cannot be merged.

## What `core` contains today

| File | Contents |
|---|---|
| `core/option.lat` | `Option[T]`, `unwrap_or` |
| `core/result.lat` | `Result[T, E]`, `Either[L, R]`, `Ordering` |
| `core/traits.lat` | `Copy`, `Send`, `Sync`, `Public`, `CAbi`, `Diff`, `Zeroize` (derived markers, §4.1) and `Clone`, `Free`, `Default`, `Eq`, `Ord`, `From`, `Into` |
| `core/numeric.lat` | `is_even`, `is_odd`, `half`, `last_digit`, `abs_diff`, `mid`, `min_u64`, `max_u64`; and the §12.2 arithmetic modes as primitives, one body per width: `wrapping_{add,sub,mul}_u64`/`_u32`, `checked_*` (returning `Option`), `saturating_*` (D-01.6) |
| `core/fmt.lat` | `Formatter` and the `Display`/`Debug` contracts (§12.1); the sinks the formatting forms render into |
| `core/hash.lat` | `Hasher`/`Hash` — deterministic structural hashing contracts (§12.1) — `fnv1a32(&[u8]) -> u32` (a `u32` accumulator and `wrapping_mul_u32`, so the reduction modulo `2^32` is the width of the type and neither a mask nor a guard is needed, D-01.6/D-111) and `sha256(&[u8]) -> Arr[u8, 32]` with its per-word helpers (`sha256_word`, `sha256_k`) |
| `core/ser.lat` | `Serialize`/`Deserialize` and the `Serializer`/`Deserializer` sinks, plus `SerErrorKind`/`DeErrorKind` for the §12.2 data model |

## What `std` contains today

| File | Contents |
|---|---|
| `std/sim.lat` | `sim::clock` (`Clock`, `Fixed`, `fixed`) and `sim::rand` (`Draw`, `Tape` over xorshift64, `seeded`) — providers a test can name instead of the OS table, chosen statically so no `dyn` is involved (D-119, `docs/design/TESTABILITY.md`) |
| `std/search.lat` | `linear_search`, `binary_search` — the halving loop is `meas(hi - lo, HALF)` over `inv(lo <= hi && hi <= n)` |
| `std/sort.lat` | `swap_at`, `argmin`, `selection_sort` — two nested counting `fold`s, the inner one carrying the `m < n` fact that keeps `a[k]` in bounds |
| `std/numeric.lat` | `pow10` (table), `sum_to`, `gcd` (by subtraction, measure `a + b`), `factorial` (table), and the §12.4 `std::num` bit functions `popcount`/`clz`/`ctz`/`bitlen`/`pow2` — constant 64-step folds, `meas(64 - i)`. The §12.2 arithmetic modes live in `core/numeric.lat`: a `core` algorithm (`sha256`) needs them and `core` cannot import `std` |
| `std/fmt.lat` | `to_string` — the derived `Debug` traversal wrapped as text (VM only today, D-65) |
| `std/ser.lat` | `json` and `binary` — typed wrappers around the compiler's bounded `__lat_derive_*` traversal (leading comment says the empty schema is filled at the instantiated call) |
| `std/net.lat` | `echo_once`, `serve_http` — the reference segmented connection workers over the reactor: borrow a slot for at most one segment, evict into the connection accumulator, answer `400`/`431` by policy (REACTOR.md §8); the second consecutive `serve_http` on the VM fake is D-122 |
| `std/http.lat` | zero-copy parsing of a request head over connection views: `Head` fields are sub-views of the caller's buffer — nothing allocates (`find_head_end`, `content_length_of`) |

Every loop that remains in this layer is verified: the invariant is proved at
entry and proved inductive at each `next`, and the measure is proved non-negative
at entry and proved decreasing (strictly for `LINEAR`, by half for `HALF`). A loop
whose measure cannot be shown to decrease is rejected (`E4002`), so none of these
files can be "fixed" by relaxing the obligation. The bounded tables below are
match implementations, not loops.

### Bounded numeric tables

`pow10` and `factorial` use exhaustive `match` tables on their declared domains
(`n <= 19` and `n <= 12`). This is an intentional implementation deviation from
the original loop presentation: it keeps the public signatures and preconditions,
but avoids asking the linear verifier to prove exponential or nonlinear induction.
Every valid table entry is checked by the compiler and covered by a runtime
reference-value regression. The wildcard is outside the function precondition;
it is not an assumption used to discharge an arithmetic obligation.

## Formatting

`core/fmt.lat` declares `Formatter` and the `Display`/`Debug` contracts of §12.1,
and `std/fmt.lat` wraps the derived `Debug` traversal in
`std::fmt::to_string`. Two limits are real and recorded in `DEVIATIONS.md` D-35:

- the formatting *forms* (`format!`/`print!`/`println!`/`eprint!`/`eprintln!`) do
  not call `fmt_display`/`fmt_debug`: the compiler renders each hole with the
  runtime form of its static type (integers, `bool`, `char`, strings, and
  `f32`/`f64` at §12.2's shortest round-trip) or with the derived `Debug`
  traversal, and the two executors must produce the same bytes;
- a user `impl Display` is therefore not honoured by `format!` (`E2001/FMT_DISPLAY`
  at the hole), and `std::fmt::to_string` executes only in the VM (D-65).

## What is deliberately missing

- `egcd` and division-based `gcd`: `%` on a variable is not linear, and the
  measure `b` decreasing under `a % b` needs a remainder axiom that does not
  exist yet.
- Recursive (non-`fold`) definitions: the measure machinery is attached to
  `fold`; a `fn` that calls itself has no decreasing-measure obligation at all,
  and shipping one would be unverified code in a verified library.
- `stdx` (Layer 2) and the `std` parts that are not arithmetic: they are tracked
  in `DEVIATIONS.md` D-01.

Writing any of these before the obligation shapes are right would mean either
weakening the measure or shipping library code that does not check — both worse
than an honest gap.

Conformance (§12.4/§16) requires every public item to have a reachable
signature, an example program (a file under `examples/`) and validated `cost`/`eff`. All three are now
measured by `lat audit-repo` (2026-12-27):

* **signatures** — every public item is reachable by `GET_SIGNATURE` (`lat doc`,
  and `lat check` on the files themselves);
* **examples** — 92 of 98 public functions carry an example file under `examples/`, and all
  94 programs check **and run**: the library is linked into the program that names
  it, so each example is executed in the VM and must return its documented answer
  (`tests/stdlib_link.rs`; audit snapshot 2026-12-30). The six functions that
  cannot have one yet are `core::hash::sha256` (its `Arr[u8, 32]` return does not
  survive a call, D-30/D-55) and the five `std::search`/`std::sort` functions
  above, whose `Arr[u32, n]` parameter is not instantiated at a call site, so
  nothing can call them (D-30);
* **`cost`/`eff`** — 79 claims *validate* against synthesised worst-path bounds
  (COST-AUTO: omitted dimensions resolve by synthesis and are materialised
  before `#H`; the audit counts 0 synthesised dimensions today because the
  library declares everything). 17 are reported as not derivable, with the
  reason, not as passing: a non-zero `mem` bound without allocation sizes
  (`core::hash::sha256`), calls to targets with no declared cost (the
  `__lat_derive_*` wrappers, `sha256_word`, `std::fmt::to_string`, …), and 2
  generic templates have no Core body (D-01.7; audit snapshot 2026-12-30).

One contract was fixed on the way: `core::numeric::abs_diff` stated its result as
`ret + (if a < b { a } else { b }) == (if a < b { b } else { a })`, which is
outside the verifier's conjunctive linear fragment, so **no call site could
discharge it** — the function was uncallable. It now states the linear facts the
fragment can use, and its example file pins the exact value.
