# §16 suites 1–4 — ownership and types

The suite asks for four things:

> §14.1 swap (0 runtime bounds checks: `nm`/IR audit + `@POST`),
> double-consume/leak/borrow negatives (`E3001`–`E3003`), derived linearity incl.
> recovery-on-error `Result` (§14.5), closure capture matrix
> (`Fn`/`FnMut`/`FnOnce`, move-vs-borrow, `CaptureCert` forgery rejected)

Each row below is a fixture in this directory, pinned by
`cargo test -p lattice-cli --test suite1_4`. Two rows are **honest negatives**:
they record what the implementation does *not* do yet, and they are written so
that they fail the day it starts doing it.

| Element | Fixture | Verdict | Note |
|---|---|---|---|
| §14.1 swap, no runtime bounds check | `swap.lat` | clean; IR contains no `icmp`, no `br`, no trap | the guard-absence half holds; the module still does not compile — D-28 is fixed, D-29 is what remains |
| double consume | `double_consume.lat` | `E3001/DOUBLE_CONSUME` | §4.2 |
| leak by overwriting a live binding | `leak_overwrite.lat` | `E3003/LEAK` | §4.2 |
| leak by never consuming an `own` binding | `leak_unused.lat` | **clean — not diagnosed** | **D-27**; §4.2 forbids it too |
| borrow used after its owner was consumed | `borrow_escape.lat` | `E3001/DOUBLE_CONSUME` | reported as a consume, not as `E3002/borrow` |
| capture matrix: `Fn` (read-only capture, called twice) | `capture_fn.lat` | clean | §4.5 |
| capture matrix: `move` by value | `capture_move.lat` | clean | §4.5 |
| capture matrix: mutation without `move` | `capture_mut_no_move.lat` | `E2007/CAPTURE` | §4.5's table row: mutation requires `move` |
| `CaptureCert` forgery | `crates/lattice-core/src/cert_check.rs`, `a_forged_capture_certificate_is_rejected` | rejected (5 forgeries) | unmentioned capture, borrow claimed for `move`, move-out claimed as borrow, mutation claimed as non-mutating, non-`Send` capture in a spawned closure |

## D-28 — fixed: the parameter was lost at the *erase* layer

`lat build corpus/suite1_4/swap.lat --target llvm` used to fail, and this is the
§14.1 program:

```
◄ ⚠ REJECT swap.lat:1 [E5005/CLANG]: clang failed: /tmp/sw.ll:8:19:
  error: '%v0' defined with type 'ptr' but expected 'i64'
    8 |   %off1 = mul i64 %v0, 8
```

The emitted function took **one** parameter where the source has three
(`own Arr[u64, 2]`, `Fin[2]`, `Fin[2]`), and the value used as the index was that
array pointer. Reading the same program at three layers (`corpus/d28/`,
`cargo test -p lattice-cli --test d28_layers`) located the loss precisely:

| layer | before | after |
|---|---|---|
| Core (`view --human`) | `at(a: &Arr[…], i: Fin[…])` | unchanged — Core always had both |
| LIR (`view --lir`) | `at(%0: &[u64; 2])` — **the `Fin` was dropped here** | `at(%0: &[u64; 2], %1: u64)` |
| LLVM IR | `define ptr @lat_safe_swap(ptr %v0)`, `mul i64 %v0, 8` | `define ptr @lat_safe_swap(ptr %v0, i64 %v1, i64 %v2)`, `mul i64 %v1, 8` |

So it was not the value renumbering: erasure dropped `Fin`/`Nat` unconditionally,
against §4.1 (`u64` representation) and §11.1 (erased only when nothing observes
the value), and the missing index operand was then silently replaced by `0`.
Erasure is now **occurrence-based**: a `Fin`/`Nat` parameter used by any
instruction that survives erasure is kept as `u64`; used only in a proof, it still
erases (`corpus/d28/fin_proof_only.lat` pins that half). The element type of an
array access came from a `u8` fallback for `own`/`&` receivers and is now the
element of the array, so the stride is 8 and the load is `i64`.

What the swap still shows is a *different* defect, and the test says so instead of
going green: `arr.set(i, v)` reaches the backend as
`call i64 @lat_Arr__set(i64 %v0, …)` with `%v0` a pointer, because LIR calls carry
no types (D-29). `lat build --target llvm` is therefore still red for §14.1, and
the §14 build column is still 0 of 10.

## Still open after this suite

- `FnOnce`/`FnMut` as *inferred* closure kinds are not distinguished in a
  user-visible way: what is checked is the capture mode (§4.5's matrix), and a
  call that consumes the closure twice is caught by ownership, not by a kind
  mismatch.
- Recovery-on-error `Result` (§14.5) is measured in the §14 corpus, where it is
  still `E3001` for D-20 (divergence-insensitive ownership) — this suite does not
  add a second fixture for it, because the corpus row is the sharper measurement.
- The `build` half of row 1: D-28 is fixed at its own layer, and §14.1 still does
  not compile because of D-29 (untyped LIR calls). No row of this suite claims a
  built artifact.
