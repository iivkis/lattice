//! What a diagnostic code means and what to do about it.
//!
//! `lat check` names the code and the site; it cannot also say what the code is
//! *for*, because that is reference knowledge, not a property of one program.
//! An LLM (or a person) reading `E3002/BORROW_ESCAPE` needs the same two things
//! every time: what the checker is enforcing, and the moves that satisfy it.
//! That knowledge lives here, once, and is published as `docs/tools/DIAGNOSTICS.md`
//! (checked against this table by `crates/lattice-cli/tests/docs.rs`) and as the
//! MCP `EXPLAIN` tool.
//!
//! Every code in [`ErrorCode::ALL`] has an entry — a code the checker can emit
//! and cannot explain is a gap in the interface, and the test says so.

use lattice_ast::diag::ErrorCode;

/// One code's meaning and the way out.
pub struct Entry {
    pub code: ErrorCode,
    /// What the checker is enforcing, in one sentence.
    pub means: &'static str,
    /// The concrete move that satisfies it.
    pub fix: &'static str,
}

const fn e(code: ErrorCode, means: &'static str, fix: &'static str) -> Entry {
    Entry { code, means, fix }
}

/// The catalog, in §15.1 numeric order.
pub const TABLE: &[Entry] = &[
    e(ErrorCode::Lex, "the source is not tokenisable: invalid UTF-8, a malformed number, or a reserved name used as a normal one.", "fix the character or literal; a reserved word cannot name an item."),
    e(ErrorCode::Parse, "the grammar rejects the text: a decision point of §3.1, an unknown attribute, or a bad `extern` ABI string.", "read the reported token: the message names the construct that was expected there."),
    e(ErrorCode::Macro, "a surface invocation does not expand to parsable items, or expansions nest past the depth limit.", "make the expansion produce whole items; pass a smaller token tree when the depth is the problem."),
    e(
        ErrorCode::Name,
        "a name is unknown, ambiguous, shadowing a primitive or a core name, or names an item \
         that is not part of a dependency's `pub` surface (`NOT_VISIBLE`, SPEC §1.3.1/§3.2).",
        "import the item explicitly, rename the local to stop shadowing, or ask the package to \
         export the item as `pub`.",
    ),
    e(ErrorCode::Cfg, "`#[cfg]` asks about a fact this build does not define.", "add the fact to `[features]` in `lat.toml` or drop the guard."),
    e(ErrorCode::Package, "a package operation cannot be completed: module missing, version conflict, unsupported edition.", "`lat mod why <module>` shows the requirement chain, then adjust `[dependencies]`."),
    e(ErrorCode::Type, "two types are not the same, a type is uninhabited where a value is needed, or a closed existential `any T` would need an open implementation set (`OPEN_SET`, D-118 §3A).", "make the expected type explicit (`let x: T = …`); `lat view --core` shows the inferred types. For `OPEN_SET`: use `some T` (a hidden, monomorphised parameter), or keep every implementor of `T` in the program and never load one through `bind`."),
    e(ErrorCode::NotCopy, "a non-`Copy` value is copied: a `own` binding, a resource, or a `&mut`.", "move it instead of copying, or take `&T`/`&mut T` where the value is only read/mutated."),
    e(ErrorCode::NotPodCabi, "a `repr`/`#[export]`/bind position requires `Pod` or `CAbi` and the type is not.", "give the type `#[repr(\"C\")]` and only `Pod` fields, or move it out of the C surface."),
    e(ErrorCode::Exhaustive, "a `match` does not cover every variant of the scrutinee.", "add the missing arms, or a final `_ => …` if the default is genuinely the intent."),
    e(ErrorCode::NotSend, "a value crosses a strand boundary but is not `Send`.", "move only `Send` data across; keep the handle on the strand that owns it."),
    e(ErrorCode::NotSync, "a value is shared between strands but is not `Sync`.", "wrap the shared part in `SyncCell`/`Atomic`, or share an immutable view."),
    e(ErrorCode::MutBorrow, "one `&mut` is aliased, or a value is mutated through a `&`.", "end the first borrow before taking the second; mutate through `&mut`, `SyncCell` or `Atomic`."),
    e(ErrorCode::Derive, "the closed derive family cannot do what was asked: unknown derive, bad placement, borrowed or unsupported field.", "check the derive list against §12.2; drop the derive from the type or change the field type."),
    e(ErrorCode::DoubleConsume, "an `own` value is used after it was consumed, or consumed while a borrow of it is live.", "consume exactly once: return it, pass it on, or drop the program's last use."),
    e(ErrorCode::Borrow, "a view outlives its owner, or an erased value reaches a runtime position.", "narrow the view's lifetime with `scope`, or copy the data before the owner goes away."),
    e(ErrorCode::Leak, "an `own` value is not consumed on some path, or a `Region`/`LockLevel`/future is dropped unreturned.", "consume it on every path, including the early `return`, `break` and `?` exits."),
    e(ErrorCode::SecretLeak, "a secret flows into a public or observable position, directly or through a schema.", "declassify explicitly with a capability, or keep the secret inside the trust boundary."),
    e(ErrorCode::Capability, "a declared `eff` has no `&Cap` at the call site, a capability exceeds the import ceiling, or `provides` is misused (not on a root, for a kind the root does not declare, for a kind no `#[provider(k)]` trait serves, or reaching the kind around that trait).", "pass the capability the effect needs (`lat mask` lists which are present), or — at a root — name a provider whose trait serves the kind and reach the kind only through that trait."),
    e(ErrorCode::LockOrder, "a rank obligation between lock levels is unprovable.", "order the acquisitions by rank, or declare the ranks so the obligation follows."),
    e(ErrorCode::Concurrency, "a blocking operation sits in an async segment, a guard is held across `.await`, or a token escapes its strand.", "await outside the lock, or move the blocking work to its own strand."),
    e(ErrorCode::Cleanup, "an abortable future (`abort`/`race`/`timeout`) captures a type without `Cleanup`.", "make the captured type `Cleanup`, or keep it out of the abortable region."),
    e(ErrorCode::Contract, "a `requires`/`ensures`/lemma obligation of a trait implementation does not hold.", "strengthen the precondition, weaken the postcondition, or prove the missing fact."),
    e(ErrorCode::Proof, "an obligation could not be discharged; the residual goal is attached to the diagnostic.", "supply the missing fact as `requires`, an `assert`, or a lemma — the goal names exactly what is missing."),
    e(ErrorCode::Assert, "an `assert` is not provable from the facts in scope.", "add the fact that makes it true, or remove the assert if it was a debugging aid."),
    e(ErrorCode::Bounds, "an index, overflow, shift, cast or `alloc` size obligation fails or is unprovable.", "state the bound (`requires i < n`), or use the checked library form."),
    e(ErrorCode::Termination, "a fold or recursion has no decreasing measure, or a `while` loop misses its `inv`.", "give the measure (`decreases`) or the invariant the loop needs to be accepted."),
    e(ErrorCode::Separation, "a region interval overlaps where it must be separate, or an `Mmio`/region bound is missing.", "make the intervals disjoint, or declare the region the access belongs to."),
    e(
        ErrorCode::Cost,
        "three rules are implemented. `COST_UNBOUNDED`: a declared `time`/`work` \
         bound that does not grow with a parameter the body loops over (or recurses \
         on). `COST_UNDERDECLARED` (D-01): a constant `time`/`work` bound below the \
         cheapest execution of the lowered body in §4.7 weighted Core operations, \
         calls substituted with inferred minima. `COST_BELOW_DERIVED` (D-135): a \
         literal bound below the bound the body derives, judged only where that \
         derivation is exact — a straight-line body with exact callees; elsewhere \
         the derivation is an upper estimate and a tighter declaration may still be \
         true. Symbolic bounds and `mem` peaks are otherwise not measured; \
         `FP_UNCERTIFIED` is not issued (§4.7, D-109).",
        "name the parameter in the bound (`cost(time <= n, …)`), or make the trip count \
         a constant; a `requires` mentioning the parameter leaves the growth \
         question to the solver (`E4002`). For `COST_UNDERDECLARED`: raise the \
         bound to at least the stated minimum, or simplify the body. For \
         `COST_BELOW_DERIVED`: take the derived bound (`<= auto`) or make the \
         worst path cheaper.",
    ),
    e(ErrorCode::CostUnderivable, "the cost of an operation cannot be derived at all.", "use an operation with a cost model, or declare the cost of the callee."),
    e(ErrorCode::RawEscape, "§7.1 surface is used where it is not allowed, or not implemented in this build.", "remove the raw operation; reach the bytes through an `extern \"C\"` bind or a stdlib type."),
    e(ErrorCode::FfiBoundary, "a bind block breaks §7.2: path/SONAME library, raw pointer in a safe signature, missing `#[out]` pairing.", "declare the prototype exactly as the header does; the preflight compares them."),
    e(ErrorCode::HeaderMismatch, "clang rejects the prototypes declared for a bind block, or they disagree with the header.", "make the declaration match the header; the diagnostic carries clang's own words."),
    e(ErrorCode::Shim, "a Rust shim, a blacklisted crate, or unjustified runtime `unsafe` is in the build.", "replace the shim with a real bind, or declare the cost the shim hides."),
    e(ErrorCode::Backend, "the backend failed: LLVM/clang/llc error, alloc under `--freestanding`, unsupported target.", "read the backend message; `--triple` and `--freestanding` change what the backend can do."),
    e(ErrorCode::Erasure, "internal lowering lost an invariant on well-typed input — this is a compiler bug, never a program error.", "report it with the program; there is no program-side fix."),
    e(ErrorCode::ChorLocality, "a choreography step runs on a node that does not own the data.", "move the step to the owning node, or send the value first."),
    e(ErrorCode::ChorKoc, "a remotely observable split lacks `send_tag`.", "name the tag the split sends, so both sides agree on the message."),
    e(ErrorCode::ChorShape, "escrow is not conserved across a split, or a tensor/`grad` shape disagrees.", "make the split's escrow sum to the parent, or fix the shape."),
    e(ErrorCode::DiffTarget, "a diff target is impure, not `Diff`, or captures state.", "differentiate a pure function of the parameters only."),
    e(ErrorCode::DeadDecl, "a public declaration nothing can reach (POLICY, strict profile).", "remove it, or make the module that needs it public as well."),
    e(ErrorCode::UselessValue, "a value is produced and discarded (POLICY, strict profile).", "drop the binding, or use the value; `_ =` is not a discard in this language."),
    e(ErrorCode::Hollow, "a wrapper adds no invariant over what it wraps (POLICY, strict profile).", "give the wrapper a real invariant, or use the inner type directly."),
    e(ErrorCode::VacuousWrapper, "a type exists only to forward one call (POLICY, strict profile).", "call the inner item directly."),
    e(ErrorCode::ExternInApp, "an application package declares an `extern` block (POLICY).", "move the bind into a library package and depend on it."),
    e(ErrorCode::Clone, "`Clone` is derived where a move or a borrow would do (POLICY, strict profile).", "borrow instead of cloning; derive `Clone` only where a copy is the intent."),
    e(ErrorCode::SchemaCoupling, "two modules share a data schema they do not own (POLICY).", "give the schema one owner and let the other import it."),
    e(ErrorCode::LossyError, "an error path throws information away (POLICY, strict profile).", "propagate the error type as it is, or map it with the cause preserved."),
    e(ErrorCode::PrimitiveObsession, "a primitive stands in for a domain type (POLICY).", "introduce the newtype and make the invalid states unrepresentable."),
    e(ErrorCode::UnreachableArm, "a `match` arm cannot be reached (POLICY, strict profile; §8).", "delete the arm — non-exhaustiveness is `E2004` in every profile."),
    e(ErrorCode::Disconnected, "a public function has no dataflow dependency on its module's anchors (POLICY, ARCH-BASIS pass 2).", "connect it to the module's data, or move it to the module it belongs to."),
    e(ErrorCode::TrapSite, "an undischarged trap site is reachable from a public function of a `lib` package (POLICY, strict).", "prove the obligation, or use the explicit `checked_*`/`wrapping_*` form."),
    e(ErrorCode::TypeForm, "a signature or field type is neither atomic nor an applied `type` name: over `[quality] type_budget` tokens (`/TYPE_BLOAT`), or the same composite type written twice in one module (`/TYPE_REPEAT`; a head applied only to the item's own type parameters is not a repetition) (POLICY, strict).", "write the `type` declaration the message proposes and use its name; `lat fmt --types` does that mechanically where the name needs no parameters."),
    e(ErrorCode::Bundle, "a `.latb` bundle fails its signature, version or PCC check.", "rebuild the bundle from the source, and verify with the key it was signed with."),
    e(ErrorCode::RuntimeCap, "`--caps` does not cover the effects the program declares.", "pass the missing capability, or remove the effect from the program."),
    e(ErrorCode::LatrTooOld, "a `.latr` trace predates v3, so replay cannot claim determinism.", "re-record the trace with this build."),
    e(ErrorCode::Lock, "the lockfile is stale, does not match the tree, or names a missing source.", "`lat mod tidy` to regenerate it, then commit the lockfile with the change."),
    e(ErrorCode::Vendor, "the vendor tree is missing or disagrees with the lockfile.", "`lat mod vendor` to re-materialise it from the lock."),
    e(ErrorCode::Fetch, "a fetch failed: no git, no network, an unresolved ref, or an offline miss.", "run online once to fill the cache, or point `LAT_SCRATCH`/the cache at a populated directory."),
];

/// The entry for `code`.
pub fn entry(code: ErrorCode) -> &'static Entry {
    TABLE
        .iter()
        .find(|e| e.code == code)
        .expect("every code in `ErrorCode::ALL` has an entry")
}

/// `docs/tools/DIAGNOSTICS.md`'s table, generated from [`TABLE`] and compared with
/// the document by `crates/lattice-cli/tests/docs.rs`, so the two cannot drift.
pub fn markdown() -> String {
    let mut out = String::from(
        "| Code | Name | What it enforces | The move that satisfies it |\n|---|---|---|---|\n",
    );
    for e in TABLE {
        out.push_str(&format!(
            "| `{}` | `{}` | {} | {} |\n",
            e.code.code(),
            e.code.name(),
            e.means,
            e.fix
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_code_has_exactly_one_entry() {
        for code in ErrorCode::ALL {
            let hits = TABLE.iter().filter(|e| e.code == *code).count();
            assert_eq!(hits, 1, "{}", code.code());
        }
        assert_eq!(TABLE.len(), ErrorCode::ALL.len());
    }

    #[test]
    fn entries_say_what_and_how() {
        for e in TABLE {
            assert!(e.means.len() > 20, "{} explains nothing", e.code.code());
            assert!(e.fix.len() > 15, "{} has no move", e.code.code());
        }
    }
}
