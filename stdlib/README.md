# `stdlib/` — the LATTICE library layers (SPEC §12)

The spec defines three layers with a strict dependency rule
`core ← std ← stdx`.

Measured 2027-01-02 (this tree): all 20 `.lat` files in `core/` (7) and `std/`
(13) pass `lat check`; `cargo test -p lattice-cli --test stdlib` and the full
workspace run pass. (The first measurement of this table was 2026-12-27 on
`main` at `47bca2e`; the numbers below have been re-checked against the current
tree, not copied.) The 20 `pow10` and 13 `factorial` valid table entries are
runtime-checked. This is not a claim of complete §12.4/§16 conformance.

| Layer | Path | State in this repository |
|---|---|---|
| `core` (Layer 0 — types, fundamental traits, pure algorithms, `eff ∅`) | `stdlib/core/` | **partially written** — the type universe, the fundamental traits and the pure numeric helpers |
| `std` (Layer 1 — collections, text, iterators, sync, tasks, OS services behind traits) | `stdlib/std/` | **partially written** — the pure `fold` algorithms whose termination the verifier proves (`search`, `sort`, `numeric`) and `sim` (deterministic test providers, [`docs/TESTABILITY.md`](../docs/TESTABILITY.md)) |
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
| `core/hash.lat` | `Hasher`/`Hash` — deterministic structural hashing contracts (§12.1) — and the pure §12.1 algorithms: `fnv1a32(&[u8]) -> u32` (a `u32` accumulator and `wrapping_mul_u32`, so the reduction modulo `2^32` is the width of the type and neither a mask nor a guard is needed, D-01.6/D-111) and `sha256` with its `sha256_k`/`sha256_word` parts |
| `core/ser.lat` | `Serialize`/`Deserialize` and the `Serializer`/`Deserializer` sinks, plus `SerErrorKind`/`DeErrorKind` for the §12.2 data model |

## What `std` contains today

| File | Contents |
|---|---|
| `std/sim.lat` | the deterministic providers a test can name instead of the OS table, chosen statically so no `dyn` is involved (D-119, `docs/TESTABILITY.md`): `sim::clock` (`Clock`, `Fixed`, `Virtual`), `sim::rand` (`Draw`, `Tape` over xorshift64, `seeded`), `sim::fs` (`Fs`, `Mem`, `TmpDir`), `sim::stdio` (`Stdio`, `Sink`, `Capture`) and `sim::net` (`Net`, `Loopback`) |
| `std/sys.lat` | the sealed sys handlers: one `impl` of each kind's provider trait on its `Cap[k]` token, over `#[bind]` primitives validated against their C headers — the only module in `std` allowed to declare a bind |
| `std/fs.lat` | the filesystem facade: `File` over the `fs` trait's descriptor surface, `PathBuf`, `Metadata`, `read`/`write`/`seek`/`stat`/`remove`/`rename`/`create_dir`/`read_dir` — written once over `&mut Cap[fs]` for both instantiations |
| `std/io.lat` | the standard-stream facade and the generic layer: `Read`/`Write` over `Stdin`/`Stdout`/`Stderr` and any `R`/`W`, `read_to_end`/`write_all`/`copy`, `BufReader`/`BufWriter`/`Lines` |
| `std/net.lat` | the datagram facade: `UdpSocket`/`SockAddr` over the `net` trait (UDP/IPv4; TCP waits on the generic layer, D-01.5) |
| `std/time.lat` | `Duration` (with the SPEC `Duration::ZERO` associated constant), `Instant`, `SystemTime` over the `clock` trait |
| `std/rand.lat` | `fill(&mut [u8], &mut Cap[rand])` over `getrandom`, refusing visibly (`RandErr`) instead of answering a short buffer |
| `std/text.lat` | UTF-8 validation (`validate`, `String::from_utf8`) over the shared DFA walk |
| `std/search.lat` | `linear_search`, `binary_search` — the halving loop is `meas(hi - lo, HALF)` over `inv(lo <= hi && hi <= n)` |
| `std/sort.lat` | `swap_at`, `argmin`, `selection_sort` — two nested counting `fold`s, the inner one carrying the `m < n` fact that keeps `a[k]` in bounds |
| `std/numeric.lat` | `pow10` (table), `sum_to`, `gcd` (by subtraction, measure `a + b`), `factorial` (table), and the §12.4 `std::num` bit functions `popcount`/`clz`/`ctz`/`bitlen`/`pow2` — constant 64-step folds, `meas(64 - i)`. The §12.2 arithmetic modes live in `core/numeric.lat`: a `core` algorithm (`sha256`) needs them and `core` cannot import `std` |
| `std/fmt.lat` | `to_string` — the derived `Debug` traversal wrapped as text (VM only today, D-65); cost stated as the house ceiling, since the traversal's size is the value's |
| `std/ser.lat` | `json` and `binary` — typed wrappers around the compiler's bounded `__lat_derive_*` traversal (the schema is built from the instantiated type at lowering); `to_*` costs are the house ceiling, `from_*` costs scale with the input length |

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
signature, an `#[example]` program and validated `cost`/`eff`. All three are now
measured by `lat audit-repo`:

* **signatures** — every public item is reachable by `GET_SIGNATURE` (`lat doc`,
  and `lat check` on the files themselves);
* **examples** — measured by `lat audit-repo` on this tree: 66 of 113 public
  functions carry an `#[example]` program and 76 example programs are accepted
  by `lat check`; the library is linked into the program that names it, so each
  example is executed in the VM and must return its documented answer
  (`tests/stdlib_link.rs`). The 47 without one are named by the audit with the
  deviation that blocks them (bind-boundary examples under default options,
  `Arr[u32, n]` call sites, D-30/D-105/D-119);
* **`cost`/`eff`** — audited the same way: every public function declares
  `eff` and a cost triple, and the claims a bound can be derived for are
  *validated* rather than trusted (47 on this tree); the rest are reported as
  not derivable, with the reason — a non-zero `mem` bound needs allocation
  sizes, a call goes to a target with no declared cost — not as passing
  (D-01.7).

One contract was fixed on the way: `core::numeric::abs_diff` stated its result as
`ret + (if a < b { a } else { b }) == (if a < b { b } else { a })`, which is
outside the verifier's conjunctive linear fragment, so **no call site could
discharge it** — the function was uncallable. It now states the linear facts the
fragment can use, and its `#[example]` pins the exact value.
