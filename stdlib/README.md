# `stdlib/` — the LATTICE library layers (SPEC §12)

The spec defines three layers with a strict dependency rule
`core ← std ← stdx`:

| Layer | Path | State in this repository |
|---|---|---|
| `core` (Layer 0 — types, fundamental traits, pure algorithms, `eff ∅`) | `stdlib/core/` | **partially written** — the type universe, the fundamental traits and the pure numeric helpers |
| `std` (Layer 1 — collections, text, iterators, sync, tasks, OS services behind traits) | `stdlib/std/` | not written (DEVIATIONS D-01) |
| `stdx` (Layer 2 — databases, protocols, drivers, chor transport) | `stdlib/stdx/` | not written (DEVIATIONS D-01) |

Files are ordinary `.lat` units; `lat check stdlib/core/*.lat` must stay green,
and `cargo test -p lattice-cli --test stdlib` enforces exactly that, so a library
file that stops checking cannot be merged.

## What `core` contains today

| File | Contents |
|---|---|
| `core/option.lat` | `Option[T]`, `unwrap_or` |
| `core/result.lat` | `Result[T, E]`, `Either[L, R]`, `Ordering` |
| `core/traits.lat` | `Copy`, `Send`, `Sync`, `Public`, `CAbi`, `Diff`, `Zeroize` (derived markers, §4.1) and `Clone`, `Free`, `Default`, `Eq`, `Ord`, `From`, `Into` |
| `core/numeric.lat` | `is_even`, `is_odd`, `half`, `last_digit`, `abs_diff`, `mid`, `min_u64`, `max_u64` |

## What is deliberately missing

Algorithms that need `fold`/recursion with a decreasing measure (`sort`,
`search`, `gcd`, `egcd`, `sha256`, formatting primitives) are not written yet:
the fold-measure obligations for these shapes still reject
(`E4002`, "fold measure non-negative"), which is tracked in `DEVIATIONS.md`.
Writing them before the obligation shapes are right would mean either weakening
the measure or shipping library code that does not check — both worse than an
honest gap.

Conformance (§12.4, suite 26) requires every public item to have a reachable
signature, an `#[example]` program and validated `cost`/`eff`. Of those three,
the signatures are reachable today (`lat doc`, and `lat check` on the files
themselves); `#[example]` programs and cost validation are not implemented.
