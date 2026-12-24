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
| §14.1 swap, no runtime bounds check | `swap.lat` | clean; IR contains no `icmp`, no `br`, no trap | the guard-absence half holds — see D-28 for the half that does not |
| double consume | `double_consume.lat` | `E3001/DOUBLE_CONSUME` | §4.2 |
| leak by overwriting a live binding | `leak_overwrite.lat` | `E3003/LEAK` | §4.2 |
| leak by never consuming an `own` binding | `leak_unused.lat` | **clean — not diagnosed** | **D-27**; §4.2 forbids it too |
| borrow used after its owner was consumed | `borrow_escape.lat` | `E3001/DOUBLE_CONSUME` | reported as a consume, not as `E3002/borrow` |
| capture matrix: `Fn` (read-only capture, called twice) | `capture_fn.lat` | clean | §4.5 |
| capture matrix: `move` by value | `capture_move.lat` | clean | §4.5 |
| capture matrix: mutation without `move` | `capture_mut_no_move.lat` | `E2007/CAPTURE` | §4.5's table row: mutation requires `move` |
| `CaptureCert` forgery | `crates/lattice-core/src/cert_check.rs`, `a_forged_capture_certificate_is_rejected` | rejected (5 forgeries) | unmentioned capture, borrow claimed for `move`, move-out claimed as borrow, mutation claimed as non-mutating, non-`Send` capture in a spawned closure |

## D-28 — the swap's IR does not compile

`lat build corpus/suite1_4/swap.lat --target llvm` fails, and this is the §14.1
program:

```
◄ ⚠ REJECT swap.lat:1 [E5005/CLANG]: clang failed: /tmp/sw.ll:8:19:
  error: '%v0' defined with type 'ptr' but expected 'i64'
    8 |   %off1 = mul i64 %v0, 8
```

The emitted function takes **one** parameter where the source has three
(`own Arr[u64, 2]`, `Fin[2]`, `Fin[2]`), and the value it uses as the index is
that array pointer. The VM computes the same program correctly, so the defect is
in the Surface → LIR → LLVM path, not in the checker.

Consequences for this suite, stated plainly:

- **"0 runtime bounds checks" is only half-measured.** The checker emits no
  guard — that is what the test asserts — but the IR that would have carried the
  proof does not verify, so "the guarded program runs without a check" cannot be
  claimed yet. `@POST`-style postcondition checking on the native artifact is
  likewise unavailable (suite 11–13 territory).
- The `Fin`/`Nat` parameters disappearing from the signature is the visible
  symptom; `crates/lattice-lir/src/erase.rs` classifies both as ghost types,
  while §4.1 says they are stored as `u64`. Removing them from that list alone
  did not change the emitted signature, so the value numbering is involved too.

Attempting the fix without understanding the renumbering would have been a guess
dressed as a fix; the row is recorded instead, and the test pins the exact
symptom so the fix is verifiable.

## Still open after this suite

- `FnOnce`/`FnMut` as *inferred* closure kinds are not distinguished in a
  user-visible way: what is checked is the capture mode (§4.5's matrix), and a
  call that consumes the closure twice is caught by ownership, not by a kind
  mismatch.
- Recovery-on-error `Result` (§14.5) is measured in the §14 corpus, where it is
  still `E3001` for D-20 (divergence-insensitive ownership) — this suite does not
  add a second fixture for it, because the corpus row is the sharper measurement.
