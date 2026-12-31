# Diagnose a code

`lat check` names the code and the site. This table says what the code is
*for* and what move satisfies it. It is generated from
`lattice-tool/src/explain.rs`, and `crates/lattice-cli/tests/docs.rs` fails if the
two disagree, so a code the checker can emit always has an entry here.

A subcode (`E3002/BORROW_ESCAPE`) narrows its code: read the row for the code and
the message for the subcode. The subcodes themselves are enumerated in
`lattice_ast::subcodes::ALL`.

`lat check --json` carries the same information per diagnostic: `code`,
`subcode`, `message`, `goal`, `counterexample`.

| Code | Name | What it enforces | The move that satisfies it |
|---|---|---|---|
| `E1001` | `LEX` | the source is not tokenisable: invalid UTF-8, a malformed number, or a reserved name used as a normal one. | fix the character or literal; a reserved word cannot name an item. |
| `E1002` | `PARSE` | the grammar rejects the text: a decision point of §3.1, an unknown attribute, or a bad `extern` ABI string. | read the reported token: the message names the construct that was expected there. |
| `E1003` | `MACRO` | a surface invocation does not expand to parsable items, or expansions nest past the depth limit. | make the expansion produce whole items; pass a smaller token tree when the depth is the problem. |
| `E1004` | `NAME` | a name is unknown, ambiguous, shadowing a primitive or a core name, or names an item that is not part of a dependency's `pub` surface (`NOT_VISIBLE`, SPEC §1.3.1/§3.2). | import the item explicitly, rename the local to stop shadowing, or ask the package to export the item as `pub`. |
| `E1005` | `CFG` | `#[cfg]` asks about a fact this build does not define. | add the fact to `[features]` in `lat.toml` or drop the guard. |
| `E1006` | `PACKAGE` | a package operation cannot be completed: module missing, version conflict, unsupported edition. | `lat mod why <module>` shows the requirement chain, then adjust `[dependencies]`. |
| `E2001` | `TYPE` | two types are not the same, a type is uninhabited where a value is needed, or a closed existential `any T` would need an open implementation set (`OPEN_SET`, D-118 §3A). | make the expected type explicit (`let x: T = …`); `lat view --core` shows the inferred types. For `OPEN_SET`: use `some T` (a hidden, monomorphised parameter), or keep every implementor of `T` in the program and never load one through `bind`. |
| `E2002` | `NOT_COPY` | a non-`Copy` value is copied: a `own` binding, a resource, or a `&mut`. | move it instead of copying, or take `&T`/`&mut T` where the value is only read/mutated. |
| `E2003` | `NOT_POD_CABI` | a `repr`/`#[export]`/bind position requires `Pod` or `CAbi` and the type is not. | give the type `#[repr("C")]` and only `Pod` fields, or move it out of the C surface. |
| `E2004` | `EXHAUSTIVE` | a `match` does not cover every variant of the scrutinee. | add the missing arms, or a final `_ => …` if the default is genuinely the intent. |
| `E2005` | `NOT_SEND` | a value crosses a strand boundary but is not `Send`. | move only `Send` data across; keep the handle on the strand that owns it. |
| `E2006` | `NOT_SYNC` | a value is shared between strands but is not `Sync`. | wrap the shared part in `SyncCell`/`Atomic`, or share an immutable view. |
| `E2007` | `MUT_BORROW` | one `&mut` is aliased, or a value is mutated through a `&`. | end the first borrow before taking the second; mutate through `&mut`, `SyncCell` or `Atomic`. |
| `E2008` | `DERIVE` | the closed derive family cannot do what was asked: unknown derive, bad placement, borrowed or unsupported field. | check the derive list against §12.2; drop the derive from the type or change the field type. |
| `E3001` | `DOUBLE_CONSUME` | an `own` value is used after it was consumed, or consumed while a borrow of it is live. | consume exactly once: return it, pass it on, or drop the program's last use. |
| `E3002` | `BORROW` | a view outlives its owner, or an erased value reaches a runtime position. | narrow the view's lifetime with `scope`, or copy the data before the owner goes away. |
| `E3003` | `LEAK` | an `own` value is not consumed on some path, or a `Region`/`LockLevel`/future is dropped unreturned. | consume it on every path, including the early `return`, `break` and `?` exits. |
| `E3004` | `SECRET_LEAK` | a secret flows into a public or observable position, directly or through a schema. | declassify explicitly with a capability, or keep the secret inside the trust boundary. |
| `E3005` | `CAPABILITY` | a declared `eff` has no `&Cap` at the call site, a capability exceeds the import ceiling, or `provides` is misused (not on a root, for a kind the root does not declare, for a kind no `#[provider(k)]` trait serves, or reaching the kind around that trait). | pass the capability the effect needs (`lat mask` lists which are present), or — at a root — name a provider whose trait serves the kind and reach the kind only through that trait. |
| `E3006` | `LOCK_ORDER` | a rank obligation between lock levels is unprovable. | order the acquisitions by rank, or declare the ranks so the obligation follows. |
| `E3007` | `CONCURRENCY` | a blocking operation sits in an async segment, a guard is held across `.await`, or a token escapes its strand. | await outside the lock, or move the blocking work to its own strand. |
| `E3009` | `CLEANUP` | an abortable future (`abort`/`race`/`timeout`) captures a type without `Cleanup`. | make the captured type `Cleanup`, or keep it out of the abortable region. |
| `E4001` | `CONTRACT` | a `requires`/`ensures`/lemma obligation of a trait implementation does not hold. | strengthen the precondition, weaken the postcondition, or prove the missing fact. |
| `E4002` | `PROOF` | an obligation could not be discharged; the residual goal is attached to the diagnostic. | supply the missing fact as `requires`, an `assert`, or a lemma — the goal names exactly what is missing. |
| `E4003` | `ASSERT` | an `assert` is not provable from the facts in scope. | add the fact that makes it true, or remove the assert if it was a debugging aid. |
| `E4004` | `BOUNDS` | an index, overflow, shift, cast or `alloc` size obligation fails or is unprovable. | state the bound (`requires i < n`), or use the checked library form. |
| `E4005` | `TERMINATION` | a fold or recursion has no decreasing measure, or a `while` loop misses its `inv`. | give the measure (`decreases`) or the invariant the loop needs to be accepted. |
| `E4006` | `SEPARATION` | a region interval overlaps where it must be separate, or an `Mmio`/region bound is missing. | make the intervals disjoint, or declare the region the access belongs to. |
| `E4007` | `COST` | three rules are implemented. `COST_UNBOUNDED`: a declared `time`/`work` bound that does not grow with a parameter the body loops over (or recurses on). `COST_UNDERDECLARED` (D-01): a constant `time`/`work` bound below the cheapest execution of the lowered body in §4.7 weighted Core operations, calls substituted with inferred minima. `COST_BELOW_DERIVED` (D-135): a literal bound below the bound the body derives, judged only where that derivation is exact — a straight-line body with exact callees; elsewhere the derivation is an upper estimate and a tighter declaration may still be true. Symbolic bounds and `mem` peaks are otherwise not measured; `FP_UNCERTIFIED` is not issued (§4.7, D-109). | name the parameter in the bound (`cost(time <= n, …)`), or make the trip count a constant; a `requires` mentioning the parameter leaves the growth question to the solver (`E4002`). For `COST_UNDERDECLARED`: raise the bound to at least the stated minimum, or simplify the body. For `COST_BELOW_DERIVED`: take the derived bound (`<= auto`) or make the worst path cheaper. |
| `E4008` | `COST_UNDERIVABLE` | the cost of an operation cannot be derived at all. | use an operation with a cost model, or declare the cost of the callee. |
| `E5001` | `RAW_ESCAPE` | §7.1 surface is used where it is not allowed, or not implemented in this build. | remove the raw operation; reach the bytes through an `extern "C"` bind or a stdlib type. |
| `E5002` | `FFI_BOUNDARY` | a bind block breaks §7.2: path/SONAME library, raw pointer in a safe signature, missing `#[out]` pairing. | declare the prototype exactly as the header does; the preflight compares them. |
| `E5003` | `HEADER_MISMATCH` | clang rejects the prototypes declared for a bind block, or they disagree with the header. | make the declaration match the header; the diagnostic carries clang's own words. |
| `E5004` | `SHIM` | a Rust shim, a blacklisted crate, or unjustified runtime `unsafe` is in the build. | replace the shim with a real bind, or declare the cost the shim hides. |
| `E5005` | `BACKEND` | the backend failed: LLVM/clang/llc error, alloc under `--freestanding`, unsupported target. | read the backend message; `--triple` and `--freestanding` change what the backend can do. |
| `E5006` | `ERASURE` | internal lowering lost an invariant on well-typed input — this is a compiler bug, never a program error. | report it with the program; there is no program-side fix. |
| `E6001` | `CHOR_LOCALITY` | a choreography step runs on a node that does not own the data. | move the step to the owning node, or send the value first. |
| `E6002` | `CHOR_KOC` | a remotely observable split lacks `send_tag`. | name the tag the split sends, so both sides agree on the message. |
| `E6003` | `CHOR_SHAPE` | escrow is not conserved across a split, or a tensor/`grad` shape disagrees. | make the split's escrow sum to the parent, or fix the shape. |
| `E6004` | `DIFF_TARGET` | a diff target is impure, not `Diff`, or captures state. | differentiate a pure function of the parameters only. |
| `E7001` | `DEAD_DECL` | a public declaration nothing can reach (POLICY, strict profile). | remove it, or make the module that needs it public as well. |
| `E7002` | `USELESS_VALUE` | a value is produced and discarded (POLICY, strict profile). | drop the binding, or use the value; `_ =` is not a discard in this language. |
| `E7003` | `HOLLOW` | a wrapper adds no invariant over what it wraps (POLICY, strict profile). | give the wrapper a real invariant, or use the inner type directly. |
| `E7004` | `VACUOUS_WRAPPER` | a type exists only to forward one call (POLICY, strict profile). | call the inner item directly. |
| `E7005` | `EXTERN_IN_APP` | an application package declares an `extern` block (POLICY). | move the bind into a library package and depend on it. |
| `E7006` | `CLONE` | `Clone` is derived where a move or a borrow would do (POLICY, strict profile). | borrow instead of cloning; derive `Clone` only where a copy is the intent. |
| `E7007` | `SCHEMA_COUPLING` | two modules share a data schema they do not own (POLICY). | give the schema one owner and let the other import it. |
| `E7008` | `LOSSY_ERROR` | an error path throws information away (POLICY, strict profile). | propagate the error type as it is, or map it with the cause preserved. |
| `E7009` | `PRIMITIVE_OBSESSION` | a primitive stands in for a domain type (POLICY). | introduce the newtype and make the invalid states unrepresentable. |
| `E7010` | `UNREACHABLE_ARM` | a `match` arm cannot be reached (POLICY, strict profile; §8). | delete the arm — non-exhaustiveness is `E2004` in every profile. |
| `E7012` | `DISCONNECTED` | a public function has no dataflow dependency on its module's anchors (POLICY, ARCH-BASIS pass 2). | connect it to the module's data, or move it to the module it belongs to. |
| `E7013` | `TRAP_SITE` | an undischarged trap site is reachable from a public function of a `lib` package (POLICY, strict). | prove the obligation, or use the explicit `checked_*`/`wrapping_*` form. |
| `E7014` | `TYPE_FORM` | a signature or field type is neither atomic nor an applied `type` name: over `[quality] type_budget` tokens (`/TYPE_BLOAT`), or the same composite type written twice in one module (`/TYPE_REPEAT`; a head applied only to the item's own type parameters is not a repetition) (POLICY, strict). | write the `type` declaration the message proposes and use its name; `lat fmt --types` does that mechanically where the name needs no parameters. |
| `E8001` | `BUNDLE` | a `.latb` bundle fails its signature, version or PCC check. | rebuild the bundle from the source, and verify with the key it was signed with. |
| `E8002` | `RUNTIME_CAP` | `--caps` does not cover the effects the program declares. | pass the missing capability, or remove the effect from the program. |
| `E8003` | `LATR_TOO_OLD` | a `.latr` trace predates v3, so replay cannot claim determinism. | re-record the trace with this build. |
| `E8004` | `LOCK` | the lockfile is stale, does not match the tree, or names a missing source. | `lat mod tidy` to regenerate it, then commit the lockfile with the change. |
| `E8005` | `VENDOR` | the vendor tree is missing or disagrees with the lockfile. | `lat mod vendor` to re-materialise it from the lock. |
| `E8006` | `FETCH` | a fetch failed: no git, no network, an unresolved ref, or an offline miss. | run online once to fill the cache, or point `LAT_SCRATCH`/the cache at a populated directory. |

Exit codes, for reference: `0` clean, `1` rejected or a test failed, `2` the
command line was wrong or internal lowering broke (`E5006`), `3` this build cannot
answer (§15.2) — a missing test, a missing C frontend, an absent backend.
