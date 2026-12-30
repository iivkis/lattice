# §16 suites 1–4 — ownership and types

The suite asks for four things:

> §14.1 swap (0 runtime bounds checks: `nm`/IR audit + `@POST`),
> double-consume/leak/borrow negatives (`E3001`–`E3003`), derived linearity incl.
> recovery-on-error `Result` (§14.5), closure capture matrix
> (`Fn`/`FnMut`/`FnOnce`, move-vs-borrow, `CaptureCert` forgery rejected)

Each row below is a fixture in this directory, pinned by
`cargo test -p lattice-cli --test suite1_4`. The leak and double-consume rows
are negatives; the swap's native backend result is pinned separately.

| Element | Fixture | Verdict | Note |
|---|---|---|---|
| §14.1 swap, no runtime bounds check | `swap.lat` | clean; native shared-library build succeeds; IR contains no `icmp`, no `br`, no trap | typed array updates replace the former untyped call |
| double consume | `double_consume.lat` | `E3001/DOUBLE_CONSUME` | §4.2 |
| leak by overwriting a live binding | `leak_overwrite.lat` | `E3003/LEAK` | §4.2 |
| leak by never consuming an `own` binding | `leak_unused.lat` | `E3003/LEAK` | **D-27**; §4.2 forbids it too |
| borrow and reuse, not an escape | `borrow_escape.lat` | clean | `take(&s)` and `s.len()` borrow; no owner is consumed |
| capture matrix: `Fn` (read-only capture, called twice) | `capture_fn.lat` | clean; runs to `21` in the VM and natively | §4.5; D-93's execution half |
| capture matrix: `move` by value | `capture_move.lat` | clean; runs to `21` in the VM and natively | §4.5; D-93's execution half |
| capture matrix executed end to end | `capture_run.lat` | clean; `twice(5) + consume(5)` = `42` on both executors | both capture shapes behind one `main` |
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

The former D-29 call-ABI failure is also covered here: `arr.set(i, v)` now
lowers to typed consuming writes and direct stores, and
`lat build --target c-shared -o …` succeeds for this fixture. A direct
`--target llvm` build of this non-generic `safe_swap` entry is separately
rejected as `E5005/ENTRY_ABI`. The native shared-library build and the LLVM
executable build are distinct checks; neither result claims that every normative
§14 program builds.

## Still open after this suite

- `FnOnce`/`FnMut` as *inferred* closure kinds are not distinguished in a
  user-visible way: what is checked is the capture mode (§4.5's matrix), and a
  call that consumes the closure twice is caught by ownership, not by a kind
  mismatch.
- Recovery-on-error `Result` is covered by `tests/ownership_types.rs` with a
  declared helper. The normative §14.5 program also depends on stdx helpers
  that are not implemented yet, so it is not a clean checker fixture.
- The `build` half of row 1 is now checked by a native shared-library build of
  `swap.lat`; other normative §14 programs are tracked separately in
  `STATUS.md` and `DEVIATIONS.md`, without a duplicate fixture matrix.
