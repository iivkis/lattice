# Review log

> **Как читать этот файл.** Этапы и датированные измерения ниже — исторический
> журнал, а не текущий статус реализации. Актуальные числа и открытые границы —
> в [`STATUS.md`](STATUS.md); расхождения со спекой — в
> [`DEVIATIONS.md`](DEVIATIONS.md). Предисправительные findings сохранены в
> [`REVIEW-FINDINGS.md`](REVIEW-FINDINGS.md). Номер ветки здесь не
> фиксируется: актуальная ветка и её коммит — в `STATUS.md`. Упоминания удалённого `corpus/spec/` и теста
> `corpus14` ниже относятся только к историческим снимкам, а не к текущему
> no-legacy корпусу. Старые зелёные таблицы этапов 22/23 — исторические снимки;
> текущее поведение unresolved enum и актуальные measurements описаны в
> [`STATUS.md`](STATUS.md) и D-63.

## Этап 23 — host export/native result ABI (2026-12-26)

**Scope:** §7.1 multi-value C exports and native `main -> Result`, with the
caller-owned aggregate representation shared by LIR and LLVM. The specification
now names the generated `<symbol>_result` C layout and trailing result pointer;
the user confirmed `void f(..., f_result *out)` and the typed native `Result`
status mapping. This does not claim cross-target conformance or close the
historical §14 corpus.

Найдено и исправлено:

1. Internal single-aggregate returns no longer return a pointer to a
   callee-local `alloca`; callers own storage and memory-backed fields are
   copied. Multi-value exports use `void <symbol>(..., <symbol>_result *out)`
   with `retN` fields in return order. C structs are copied by value and array
   fields use C array declarators; unsupported erased/16-bit-float result fields
   fail closed.
2. Native `main` accepts one `Result[T,E]`. `Ok` returns status `0`; integer and
   boolean `Err` payloads use the documented C `i32` conversion, and other error
   payloads use status `1`. The shim reads caller-owned result storage.
3. Regression coverage: `par.rs` 20 tests (including a real C caller), variants
   13 tests (including native `Result` and aggregate returns), and an LIR array
   header test. Manual shared-library array probe returned `abc 7`.

Исторические измерения на рабочем дереве `arena/5f420625-lattice` (не текущий
снимок; актуальные результаты — в `STATUS.md`):

| Проверка | Исторический результат |
|---|---|
| `cargo fmt --all -- --check` | чисто в том снимке |
| `cargo clippy --workspace --offline --all-targets -- -D warnings` | без ошибок в том снимке |
| `cargo test --workspace --offline --all-targets --no-fail-fast` | **808 passed, 0 failed, 54 harness** |
| `lat audit-repo` | **10 checks, 0 failed** |
| `lat test --suite all` | **33/33 dispatcher suites passed** |
| `lat conformance --op-matrix all --fp-mode strict` | **13266/13266**, host LLVM compared |
| `lat conformance --op-matrix all --fp-mode fast` | **13728/13728**, host LLVM compared |
| `scripts/native-check.sh` | **ok**; `llvm-as` absent (optional) |
| `git diff --check` | чисто |

В историческом снимке `corpus/spec/14.6_window_energy.lat` имел `check = 0`,
но native build был красным из-за generic/slice lowering и invalid phi IR. Сам
fixture и его матрица удалены по no-legacy; текущие нормативные примеры извлекаются
из спецификации тестом `normative_examples`. Этот pass фиксирует host ABI evidence
только, не full §16 Required evidence, cross-target/bf16 conformance или закрытие
D-62 и остальных open items.

---

## Этап 22 — generic enum payload и §11.1 erasure (2026-12-26)

**Scope:** nested type arguments, const-generic expressions, known-enum erasure
and the native behavior of enum payload patterns. Нормативный текст спецификации
не менялся; `VariantGet` в §11.1 L4 сопоставлен с существующим Core `Project` +
`LitVal::Sym` и typed LIR `Field`, а не с новым параллельным opcode.

Найдено и исправлено:

1. Payload projection раньше терял variant и generic arguments, а erasure
   могла подставлять opaque fallback layout. Теперь `LayoutEnv` содержит
   variants/generics, substitution рекурсивна для type/const arguments, а known
   enum с unresolved layout отклоняется `E5006/LIR_INVALID`, если projection
   достигает erasure, вместо частичного кода. `lat check` остаётся surface-only;
   `run` и LLVM-IR build проверяют LIR инвариант для исполняемых instances.
2. `?` через `From` терял аргументы `Result[T, E]` у `Err`; теперь полный тип
   сохраняется, и `from_try` снова проходит.
3. Native probe `named_scalars` выявил отдельный дефект short-circuit `&&`/`||`:
   join parameter не получал incoming value с short-circuit edge. Обе ветви
   передают typed bool в join; invalid phi больше не генерируется. VM и native
   дают 1 для `named_scalars` и 5 для truth-table probe.
4. Fixed-buffer construction/length regression сохранена: allocation capacity
   и runtime `u64` length header agree в VM/LLVM; unresolved capacity по-прежнему
   отклоняется `E5006/BUFFER_CAPACITY`.

Исторические измерения на рабочем дереве `arena/5f420625-lattice` (не текущий
снимок; актуальные результаты — в `STATUS.md`):

| Проверка | Исторический результат |
|---|---|
| `cargo fmt --all -- --check` | чисто в том снимке |
| `cargo clippy --workspace --offline --all-targets -- -D warnings` | без ошибок в том снимке |
| `cargo test --workspace --offline --all-targets --no-fail-fast` | **805 passed, 0 failed, 54 harness** |
| `crates/lattice-cli/tests/variants.rs` | **12 passed** |
| `lat test --suite all --json` | **33/33 dispatcher suites passed** |
| `lat conformance --op-matrix all --fp-mode strict --json` | **13266/13266**, native_checked=13266 |
| `lat conformance --op-matrix all --fp-mode fast --json` | **13728/13728**, native_checked=13728 |
| `lat audit-repo --root . --json` | **passed=true, 10/10 checks** |
| `scripts/native-check.sh` | IR, clang, native executable, entry ABI, archive и VM==LLVM: **ok** |

Generic probes дают VM/native `16`, `2`, `3`, `16` для payload, const-only,
const-expression и nested случаев. В историческом снимке unresolved probe
возвращал 0, потому что executable monomorphisation omits uninstantiated
template. Последующее исправление добавляет validation-only core для unresolved
enum constructor/projection: текущие `run` и LLVM-IR build возвращают 1 с
`E5006/LIR_INVALID`, а closed instances продолжают работать. Это focused
evidence для closed instantiations и fail-closed enum erasure, а не заявка на
полное §16 Required evidence, общую monomorphisation или cross-target
conformance; границы записаны в `DEVIATIONS.md` D-63.

---

## Этап 1 — фундамент (`lattice-ast`, `lattice-parser`)

Проверено:

* **Грамматика (§3.1).** Реализованы все продукции `Item`/`ItemBody`, `Clauses`,
  `Block`/`Stmt`, `Expr` (включая `try … else`, `?`, `.await`, замыкания,
  `for`/`while`/`fold`/`par`, `alloc`/`try_alloc`/`send`, `send_tag`),
  `Pattern`, `Type` (моды `own`/`&`/`&mut`, лайфтаймы, `impl`/`exists`),
  `ContractExpr` с кванторами и связками, `Proof`, `syntax`/`macro` с захватом
  token-tree. Три точки принятия решений (§3.1 (a)–(c)) реализованы явно и
  задокументированы в шапке `parser.rs`.
* **Согласованность со спекой на её же примерах.** Все §14-программы
  (14.1, 14.2, 14.4, 14.6, 14.7, 14.8, 14.9, 14.10) парсятся без диагностик
  (`tests/parse_examples.rs`).
* **Лексер (§2.1).** XID-идентификаторы, maximal-munch для `'a'`/`'a`, числа с
  разделителями/суффиксами/экспонентой, `E1001/LEX_FLOAT_FORM` для `1.` и `.5`,
  `E1001/INT_LIT_RANGE|FLOAT_LIT_RANGE`, UTF-8 строки/байт-строки, `#<64hex>` и
  `#ident`, Unicode-алиасы только в контрактах (флаг токена), `//`-комментарии.
* **Ошибки (§15.1).** Полный каталог `E1001…E8003` с именами, подкодами,
  порядком приоритета §15.1.1 и JSON/CEGSS-рендерингом.
* **Адресация (§2.4/§5).** `DOMAIN_CANON/WIRE/SIG`, `FORMAT_VERSION=3`,
  SHA-256 (проверен на векторах FIPS), каноническое кодирование Core
  (DFS-порядок регионов, de Bruijn-перенумерация значений, `call #H`).
* **Манифест (§1.2).** `lat.toml`/`lat.lock`, отказ от `profile = "off"`,
  участие `[arch]/[quality]/[runtime]` в `canonical_hash`.

Найдено и исправлено в ходе ревью:

1. `1.` / `.5` давали 0 диагностик — добавлено в лексер (позже `.5` перенесён в
   парсер, чтобы не ломать легальный доступ `tx.0`; см. `DEVIATIONS.md`).
2. Зависание парсера на `#[a, b]` внутри `extern`-блока (нет гарантии прогресса
   в `skip_to_sync` при закрывающей скобке) — исправлено, добавлены проверки
   прогресса во всех циклах по элементам.
3. `const n: Nat` в generic-параметрах и `impl Fn(..)` в типах не парсились
   (`const`/`impl` — жёсткие ключевые слова).
4. `self: own Self` трактовался как `self`-приёмник — исправлено (только если
   следующий токен `,`/`)`).
5. Секвенция `&& forall(k: …) => …` (спека §14.1) не парсилась: квантор
   разрешён в операндах контракта.
6. `#[blocking, replayable]` из §7.2 не соответствовал EBNF (требовались
   скобки); принят как шорткат «одна директива на имя», отмечено в
   `DEVIATIONS.md`.
7. `inv <ContractExpr>` у `stream fn` без скобок (§3.1 `StreamClauses`).
8. `eval_silent` не восстанавливал позицию при «успешном, но отвергнутом»
   разборе — приводило к ошибкам на `xs[lo..hi]`.

Остаётся на следующие этапы: семантическое разрешение `TypeArg` по таблице
символов (сейчас эвристика парсера), проверка арностей атрибутов сверх схемы.

---

# Stage 2 review — TCB-Core (`lattice-core`) and certifying solvers (`lattice-solver`)

Scope of this stage: SPEC §6 in full (§6.1 TCB-Core, §6.2 `ProofCert` variants,
§6.3 solver completeness boundaries and budgets), plus the exact arithmetic IR
in `lattice-core::term` that every certificate is expressed in.

## Delivered

`lattice-core` (`#![forbid(unsafe_code)]`, no I/O, no JSON, no solver or
backend dependency; **2 701 LoC excluding tests**, budget 4 000):

| module | contents |
|---|---|
| `term.rs` | exact `Fraction` (i128, normalised, `Ord`), `LinExpr`, `RLinExpr`, `Constraint` (`expr ≤ 0`), `VarRange`, `Goal` + `context_constraints()`, `Interval` |
| `linear_ifc.rs` | `Label` (Public/Secret join), `EffectSet` (inclusion, difference), `Residual` (declare/consume/borrow/join/`finish`/`disjoint_with`), `BindState`, `BorrowGraph`, `check_flow`, `check_control_label` |
| `nbe.rs` | `Fuel` (deterministic step budget), `Ghost` expression IR, `Value`, `Shape` with C11 `size`/`align`/`offset_of`, `round_up`, `NbeEnv::eval`/`eval_index`, `NbeError` |
| `cost.rs` | `Monomial`, multivariate `Poly` (add/sub/mul/scale/substitute), `Cost` (time/work/peak-mem, `seq`, `branch_max`), `Iter_*` facts (`iter_count`, `body_runs`), `Progress`, `CostCert` (expanded difference, coefficient-nonnegativity check) |
| `cert_check.rs` | all ten `ProofCert` variants (`FarkasLia` with branch tree, `BitInterval`, `SetNorm`, `ArrFrame`, `SepInterval`, `CongChain`, `CostMonotone`, `ConstEval`, `AxiomApp`, `Compose`) plus `VisibilityCert`, `PredicateCert` (§4.1 rules), `CaptureCert`, `EffectCert`, `StrandCert`, `FfiBoundaryCert`, `ProofCertBundle` + `verify_bundle` (PCC) |

`lattice-solver` (untrusted; every certificate is re-checked before it leaves
the crate):

| module | contents |
|---|---|
| `simplex.rs` | exact Phase-I simplex with Bland's rule, slack/surplus + artificial basis, deterministic `Budget` (steps, never wall-clock) |
| `linarith.rs` | λ-space LP for Farkas weights, contradiction weights, rational models with free-variable encoding, integer counterexample search |
| `omega.rs` | branch-and-cut `LiaTree` construction (`lia`), bounded exhaustive branching (`smt`/`bv` integer core), self-check before emission |
| `interval.rs` | interval propagation from ranges and single-variable hypotheses, `BitInterval` construction for masks/truncation/shifts/`mid_half`/`bitlen`/`popcnt` |
| `bmc.rs` | bit-vector unrolling: interval facts first, then bounded branching; refuses widths outside 1..=64 |
| `tactics.rs` | `auto` cascade (lia → bit → bv → sep/cost/set/cong), per-tactic entry points, `E2002/UNPROVABLE` vs `E4002/SOLVER_BUDGET` |
| `counterexample.rs` | `Reject` with `E-code/SUB` label, CEGSS line formatting (`◄ ⚠ REJECT file:line [CODE/SUB]: goal \| CE: …`) |

## Defects found and fixed during this stage

1. `Fraction::new` normalised the numerator sign onto the *denominator*
   (`den: sign.abs() * den / g`), producing `1/-1` — every rational comparison
   and `Ord` was therefore wrong. Fixed to `den.abs()/g` with the sign carried
   by the numerator.
2. `LinExpr::scale_fraction` ignored the numerator whenever `den == 1`, so
   integer Farkas weights produced unscaled combinations (silently wrong
   certificates). Replaced with an unconditional exact multiply.
3. Simplex normalisation negated rows to make the right-hand side positive
   without flipping the slack sign, turning `x + y ≥ 5` into `x + y ≤ 5`. Rows
   now carry a `±1` surplus/slack coefficient, and the artificial basis starts
   feasible.
4. The Phase-I reduced-cost row was accumulated with the wrong sign (and
   without the `c_j` term), so every LP was reported infeasible. Rebuilt as
   `z_j = c_j − Σ_{artificial basic} a_ij`.
5. The integer negation of a goal was encoded as `−g − 1 ≤ 0` (i.e. `g ≥ −1`)
   instead of `−g + 1 ≤ 0` (`g ≥ 1`), which produced bogus counterexamples.
6. `LiaTree::Branch` originally demanded that the cut be derivable by a
   non-negative scaling of the hypotheses; that is *not* how integer case splits
   work and made every genuine branch unprovable. The rule is now the honest
   one: a split is only accepted on a variable declared integer-valued.
7. `Farkas` could not express the strict/integer step (`2x ≤ 1 ⊢ x ≤ 0`).
   Added `goal_weight`, the multiplier of the negated goal `g ≥ 1`, with the
   contradiction rule `Σλh − w(g−1) = C > 0`.
8. `Goal::context_constraints()` was introduced so that declared range facts are
   part of the certificate context in a normative order shared by solver and
   TCB; previously solver and checker could index different hypothesis lists.
9. `CaptureCert` accepted a `move` capture for a closure without `move`;
   now rejected (`E2001`).
10. `BitRule` used positional indices into an environment map, which made
    certificates ambiguous. Replaced with named sources and exact interval
    equality (over-claiming rejects).

## Verification

```
cargo test -p lattice-ast                            7 passed
cargo test -p lattice-parser                         9 passed (lexer)
cargo test -p lattice-parser --test parse_examples  10 passed
cargo test -p lattice-core                          28 passed
cargo test -p lattice-solver                        25 passed
cargo test -p lattice-solver --test certificates    10 passed
cargo build --workspace                              0 warnings, 0 errors
```

Negative tests are part of the suite on purpose: forged Farkas weights,
over-strong bit bounds, overlapping separation intervals, unsound cost claims,
fake predicate derivations, inverted FFI slot order and off-by-one index bounds
must all reject, and each does.

## Deliberate boundaries (matching §6.3, not papered over)

- `lia` is complete for the Presburger fragment via Farkas + integer case
  splits; nonlinear goals reject with the residual (`E2002/NONLINEAR` is
  reserved for the expansion-side detection).
- `bit` proves the *generated* fragment (intervals, masks, truncation, shifts,
  `bitlen`, `popcnt`, `mid_half`); arbitrary 64-bit tautologies reject.
- `cost` proves `declared ≥ inferred` by coefficient-wise non-negativity of the
  expanded difference — sound, not complete for goals needing variable
  non-negativity reasoning.
- `arr` certificates model read-over-write with an unknown base array; aliasing
  of `unsafe` regions is delegated to `sep` (§6.3).
- Cuts are integer case splits; full Chvátal–Gomory cut generation is *not*
  claimed (the boundary is documented in `crates/lattice-solver/src/omega.rs`).

## Open items carried forward

- `ProofCertBundle` serialisation (binary `.latb` section layout) is deferred to
  the LIR/VM stage, where the bundle format is fixed (§11.4).
- `AxiomApp` currently checks instantiation against the goal exactly; polymorphic
  lemma schemas will be needed once `std` lemmas exist (§12.3).

---

# Stage 3 review — `lattice-expand` (SPEC §3.2–§3.4, §4.4–§4.5, §7.2, §8)

Scope of this stage: the whole expansion pipeline — `#[cfg]` elision, sandboxed
macros, item/visibility/coherence collection, type facts and predicate
certificates, bind blocks with their C-ABI boundary certificates, capture
analysis, effect inference and attachment, Surface → Core lowering, and the
policy gates `E7001`–`E7012`.

## Delivered

* **`cfg.rs` — `#[cfg]` (§3.2).** `TargetFacts` (os, arch, freestanding, test,
  features); `#[cfg]` is recognised both as the parser's generic `#[cfg(...)]`
  attribute and as `Attr::Cfg`, with `#[cfg(a, b)]` read as `a && b`. Unknown
  facts are `E1005/CFG_UNKNOWN_FACT`, never silently false. `item_enabled`
  reports "no cfg at all" distinctly from "cfg false", so elision is countable.
* **`macros.rs` — sandboxed macros (§3.4).** Rule matching over token trees with
  typed holes (`ident`, `ty`, `expr`, `path`, `pat`, `tt`, `block`, `group`,
  `literal`), separators (`$( … ),*`), depth bound 64
  (`E1003/MACRO_DEPTH`), token and item budgets (`E1003/MACRO_BUDGET`), and
  hygiene for template binders (`fn`/`let`/`for`/`own` positions). Expansion
  re-parses with the real parser, so expanded code is subject to every later
  gate — macros cannot smuggle `unsafe`, binds or terminators.
* **`name.rs` — items, modules, visibility, coherence (§3.2).** Duplicate items
  (`E1004/DUPLICATE_ITEM`); `impl` coherence keyed by `(trait, self_ty)` so an
  inherent `impl` in another module is `E1004/COHERENCE`; glob imports carry the
  `E1004` obligation rather than being resolved by guesswork; visibility
  certificates are minted per use site and re-checked by
  `lattice_core::check_visibility`.
* **`types.rs` — type facts (§4.1).** Struct/enum/opaque tables, alias
  expansion, `Fin[n]`/`Nat[lo..hi)` index bounds, C11 layout (`size`/`align`/
  offsets) for `#[repr("C")]`, the derived predicates `Copy/Pod/CAbi/Send/Sync/
  Zeroize/Diff` through `lattice_core::derive_predicate`, and derived linearity
  (linear unless `Copy`; `own T` and the token types are always linear).
* **`bind.rs` — bind blocks (§7.2).** Logical `lib=` names only
  (`E5002/FFI_BOUNDARY`); `header=` required unless `"none"`; `#[blocking]`
  demands `cost(time ≥ 100, work ≥ 100)` (`E5004/BLOCKING_COST`); the canonical
  return-slot order (C return, then `#[out]` parameters, then pass-through `own`
  returns) is emitted as an `FfiBoundaryCert` and re-checked by the TCB; inputs
  are admitted only when C-ABI clean, with nullable-pointer forms
  (`Option[&CStr]`, `Option[own T]`) and `Secret[T]` exclusively under
  `#[accepts_secret]`. The `clang -fsyntax-only` preflight generates the
  prototype/sentinel unit and reports `Unavailable` honestly when no C compiler
  is installed.
* **`capture.rs` — closure capture (§4.5).** Free variables, moves, mutations and
  borrows; `CaptureMode` distinguishes the legal `Move`/`Copy`/`Borrow` from the
  illegal `IllegalMoveWithoutMove`/`IllegalMutWithoutMove`; spawns additionally
  require `Send` (`E3002/NOT_SEND`). The TCB re-checks every certificate via
  `lattice_core::check_capture`.
* **`effects.rs` — effect inference and attachment (§4.4).** `eff(…)` is an upper
  bound; the reachable capability set comes from `&Cap[c]` parameters, `self`
  and state parameters. Public, async, export, stream and chor functions must
  declare; private ones infer. Every claim becomes an `EffectCert` that the TCB
  re-checks (`E3002`).
* **`lower.rs` — Surface → Core (§3.3, §6.1).** Real SSA: `CoreRegion.params`,
  `Jmp { target, args }` and `Br { cond, then_args, then_region, else_args,
  else_region }`; every function is hashed with `canonical_fn`. Ghost facts are
  kept as linear hypotheses (index ranges `0 ≤ i < n`, unsigned `≥ 0`,
  `Nat[lo..hi)`, guard refinements, and `.len()` as `#len(expr)`), so a
  `for i in 0..xs.len()` loop discharges `xs[i]` without user help. Obligations
  are `Index, Overflow, DivZero, Shift, Cast, Alloc, Progress, Assert, LockRank,
  Contract`, each tagged `<kind>#<n>` with its tactic and (when applicable) its
  `CertSite`. Terminator-context violations are diagnosed, never repaired.
* **`gates.rs` — policy (§8).** `strict` (default) enables `E7001`–`E7010` and
  `E7012`; `standard` enables only `E7001`–`E7003` and `E7005`. Findings are
  filtered by profile and stable-sorted by (code precedence, span, message), so
  two conforming implementations report identical verdicts.
* **`check.rs` — the driver (§3.3).** One deterministic pass: cfg elision →
  macro expansion → item/visibility/coherence → type facts → binds → effects →
  lowering (which performs capture analysis) → policy. Nested modules are
  flattened for effects and lowering, so a whole crate is covered from its root.

## Defects found and fixed during this stage

1. `Op` had no integer comparison or boolean negation, while lowering needs both
   — `Op::Cmp(CmpPred)` and `Op::Not` added to Core with their family names.
2. `#[cfg]` attributes arrive from the parser as `Attr::Plain { name: "cfg" }`,
   so the elision stage silently kept every item. Fixed by interpreting the
   argument list as the `&&`-conjunction in `cfg::attr_cfg`.
3. `#[bind(...)]` sits on the `Item`, not on the `ExternBlock`, so every block
   looked unattributed and was rejected. Fixed by merging the item's attributes.
4. Macro expansion forced every nested group's delimiter to `{`, turning `fn f()`
   into `fn f{}`. Fixed by preserving each group's own delimiter.
5. Item-level `name!(…)` invocations required a missing `;` production from the
   parser; `ITEM!(…) ;` now parses.
6. Rule hygiene renamed *every* template identifier (`u32` → `u32__m0`), changing
   meaning instead of protecting it. Now only template binders are marked.
7. Capture analysis counted parameters and `let`-bound locals as captures. Fixed
   by skipping names already in scope.
8. `let _ = e;` parses `_` as `Pattern::Bind`, not `Pattern::Wild`, so `E7002`
   never fired. Both spellings are now treated as a discard.
9. `Lowerer`'s diagnostics were dropped: lowering errors were collected on the
   lowerer and never harvested by the driver. Fixed via `take_diags`.
10. `is_linear` reported `own SqliteDb` as `Copy`; `own T` is now linear by
    construction.
11. Two §14 fixtures used `Option<T>`/`Result<T, E>` angle brackets, which §3.1
    does not admit; the fixtures now use the normative `[…]` form.
12. A product of two variables cannot be expressed in the linear fragment, so the
    multiplication-overflow obligation is generated only when one side is a
    literal constant; otherwise the skip is recorded instead of pretending.

## Verification

```
cargo test -p lattice-ast                            7 passed
cargo test -p lattice-parser                         9 passed (lexer)
cargo test -p lattice-parser --test parse_examples  10 passed
cargo test -p lattice-core                          28 passed
cargo test -p lattice-solver                        25 passed
cargo test -p lattice-solver --test certificates    10 passed
cargo test -p lattice-expand                        46 passed
cargo test -p lattice-expand --test corpus           2 passed  (10 §14 fixtures)
cargo test --workspace                              137 passed
cargo build --workspace                             0 warnings, 0 errors
```

The corpus driver is the acceptance test for this stage: all ten §14 fixtures
parse, expand and lower, each producing Core functions with canonical hashes and
a reachable entry region, and every obligation tag is unique per function.
Negative tests are part of the suite: unknown cfg facts, macro depth, duplicate
items, out-of-module `impl` coherence, non-`pub(crate)` visibility, non-CAbi
bind slots, `#[blocking]` without axiom cost, mutation captures without `move`,
non-`Send` spawn captures, undeclared effects, missing capability tokens, dead
declarations, discarded `Result`s, vacuous wrappers and seven-scalar signatures
must all reject, and each does.

## Deliberate boundaries (documented, not papered over)

- **Macro holes are single tokens.** `$x:expr`/`$x:ty` capture one token tree
  rather than a full parse; repetitions are supported on the pattern side, not
  in rule bodies. This keeps the expander inside its budget and is recorded in
  `macros.rs`.
- **Policy gates are syntactic** where a dataflow question would be needed:
  `E7006` compares normalised skeletons, `E7008` compares constant images without
  running `lia`, `E7012` uses signature dataflow only. They are policy, and the
  spec's traceability table (§8) assigns exactly this granularity.
- **`E7004` isomorphism** is judged without cross-unit callee signatures; the
  gate fires on one-call bodies with no contract plus the raw-`c_int` shape.
- **The clang preflight is skipped** when no C compiler is present (`lat check`),
  and is reported as `Unavailable` rather than silently passing. `lat build` runs
  it unconditionally (§7.2).
- **Nonlinear obligations** beyond literal-constant products (above) are not
  generated; `E2002/NONLINEAR` remains the solver-side rejection.

## Open items carried forward

- Trait resolution and monomorphisation (§3.2 stage 5) are not implemented:
  generic instantiations lower as calls with their type arguments recorded.
- `stream fn` state and `chor fn` locality are lowered structurally (state
  parameters become region parameters) but the §9 locality certificates
  (`E6001`–`E6003`) are not yet minted.
- Obligation *solving* is wired to `lattice-solver` but the driver currently
  emits requests; bundling them into `ProofCertBundle`s belongs to stage 4 with
  LIR.

## Этап 4 — LIR, runtime, exec, VM

Проверено (248 тестов в рабочем пространстве, сборка без предупреждений):

* **`lattice-lir` (§11.1).** Стирание Core → LIR реализовано как отображение
  «что переживает стирание»: исчезают `Ghost`/`Assert`/`CapCheck`, токены
  (`Cap`, `LockLevel`, `Region`, `CellTicket`, `Mmio` со статической базой), у
  которых нет ни размера, ни `layout` (`LayoutEnv::layout` возвращает `None`,
  а `&Cap[c]` исчезает вместе с адресатом). Остаются `repr("C")`-раскладки,
  `#[export]`-таблицы, безопасные C-трамплины для bind’ов с возвратом буфера,
  `ExplicitZeroize` для временных `Secret`. Имена LIR-инструкций сохраняют
  коды Core (`addWrap`, `cmp:Lt`, `bit:Shl`, `fAdd`), `Cast` хранит типы
  источника и цели, поэтому `erase(core)` детерминирован и хешируется под
  `DOMAIN_CANON` (`LirFn::compute_hash`, `LirProgram::hash`).
  Стек-промоушен: `PromotePlan`/`plan_frame` — `Arr ≤ 4096 B` на стек
  (`alloca`, выравнивание 64), остальное на кучу; ровно на границе 4096
  промоушен срабатывает, на 4097 — нет.
* **Асинхронность.** На каждую `async fn` — одна `$poll`-функция, регионы
  разрезаны по `Suspend`, состояние будущего = слоты живых через `await`
  локальных (`state_slots`), возврат `poll` — закодированное состояние (§11.1).
* **`lattice-runtime` (§12.6).** Формат `.latr` v3: магия `LATR`, версия,
  seed, число записей; запись — `seq, cap, worker, kind, payload_hash, ret,
  out_bufs, synthetic_handle_id`, `seq` **глобальный** (один мьютекс на run).
  Проверки: непустая плотная последовательность с 1, совпадение счётчика и
  тела, отказ на «мусор» и на обрезанный файл — без «починки». v2 читается
  (`Replay::read_v2`), но детерминизм не заявляется: `E8003/LATR_TOO_OLD`,
  `TraceError::TooOld::is_fatal() == false`. Бюджет: 855 строк, ни одного
  `unsafe` (`#![forbid(unsafe_code)]` вместо единственного аудированного
  модуля — FFI-шим приедет вместе с `dlopen` в этапах 5–7).
* **`lattice-exec` (§12.6).** Три режима: `Single`, `Deterministic`,
  `Multi`; `is_replayable()` истинно только для `Deterministic`. Ридапция
  задач — «порядок возобновления = порядок приостановки», паника задачи
  возвращается как `TaskError::Panic`, а не как abort процесса; бюджет шагов
  отделён от семантики (`TaskError::Budget`). `Multi` — пул воровства работы
  на `Mutex+Condvar`, `join()` ждёт опустошения счётчика и `shutdown()`
  пожинает потоки. Каналы — FIFO с ёмкостью и `close`; `RankedMutex` +
  `HeldRanks` проверяют убывание рангов и дают `E3006/LOCK_RANK`; колесо
  таймеров упорядочено по `(дедлайн, порядок вставки)`; `VirtualClock` не
  идёт назад; `SplitMix64` воспроизводим. Бюджет: 1097 строк, `unsafe`
  запрещён.
* **`lattice-vm` (§11.1, §11.4).** PCC-шлюз: конверт `.latb` v3
  (`FORMAT_VERSION=3`, `canonical_hash`, `lir_hash`, `manifest_hash`, маска
  `caps`, наличие бандла, payload, `optional_sig`), подпись Ed25519 над
  `DOMAIN_SIG ‖ всё, кроме подписи`. Два входа: `--trusted-pubkey`
  (`E8001/BAD_SIG`, `E8001/UNSIGNED`) или полная проверка TCB через трейт
  `Tcb` (по умолчанию `NoTcb` честно отказывает:
  `E8001/PCC_UNAVAILABLE`). Маска ⊆ `[capabilities] allowed`, `--caps` ⊆
  маски, иначе `E8002`. `check_lir` сверяет `lir_hash` с загруженной
  программой (`E8001/LIR_MISMATCH`). Интерпретатор LIR: арена с 64-байтовым
  выравниванием и учётом живости блоков (double free, use-after-free,
  переполнение — `Trap`, а не UB), `ExplicitZeroize` реально зануляет,
  арифметика проверяет границы типа (кроме `Wrap`), деление на ноль —
  `Trap::DivisionByZero`, бюджет шагов — `E4003`, глубина вызовов — 256,
  строгий IEEE-754 с канонизацией qNaN, `sNaN` → тот же qNaN.
* **Ed25519 сделан вручную** (SHA-512 + 256-битная арифметика + расширенные
  координаты Эдвардса). Проверен на векторах RFC 8032 (1 и 2 — и открытый
  ключ, и подпись), на арифметике точек (B, 2B, 3B, 8B сверены с эталоном),
  на отклонении неканонического скаляра, битой подписи, неверного ключа и
  подменённого сообщения.

Найдено и исправлено в ходе ревью:

* формула удвоения точки (`dbl-2008-hwcd`) содержала `A − B` вместо `B − A`;
  поймано сверкой `2B` с эталонным значением;
* `fneg(0)` возвращал `p` вместо `0`, из-за чего инвариант «все элементы поля
  < p» ломался на тождестве;
* `r` и `k` в подписи считались по первым 32 байтам SHA-512 вместо полного
  512-битного дайджеста — подпись не совпадала с RFC 8032;
* `EraseOptions::default()` давал `zeroize_secrets = false`, то есть
  `Secret`-временные не занулялись по умолчанию; теперь `Default` включает
  зануление (это не опция, а §11.1);
* `Layout::aggregate`-тест ожидал 12 байт для `{u8, u32}` — в C11 это 8;
  тест исправлен, а «12 байт» закреплено на `{u8, u32, u8}`;
* `Cast` терял типы (`from`/`to` были заглушкой `u64 → u64`), `Construct`
  терял аргументы, литералы вообще не доезжали до LIR. Всё три исправлено,
  `erase(core)` теперь несёт достаточно информации для исполнения и для
  сравнения хешей.

## Теорема о детерминизме повтора (проверено на уровне тестов)

`tests/replay.rs` фиксирует условие §12.6: детерминированный исполнитель
(`ExecutorMode::Deterministic`) + внешние источники `#[replayable]` (PRNG с
заданным seed, виртуальные часы, колесо таймеров) ⇒ повтор наблюдает те же
`seq` и те же `payload_hash`. Тот же прогон с другим seed расходится ровно в
первой записи `random`; файл с дырой в `seq` не считается трассой
(`SequenceGap`); v2-трасса даёт `VerifiedWithoutClaim`; параллельный прогон
по-прежнему даёт одну глобальную нумерацию без пропусков.

## Осознанные границы этапа 4

- **Payload конверта непрозрачен.** `.latb` несёт `lir_hash` и байты
  payload; загрузчик исполняет программу, собранную в памяти, и сверяет её
  хеш (`check_lir`). Байткод-сериализация LIR приедет с `lattice-tool`
  (этап 6), поэтому сейчас «несовпадение» ловится хешем, а не парсером.
- **`Tcb` — трейт, а не готовая реализация.** Полная проверка
  (`canonical_hash`, `erase(core)==lir`, бандл сертификатов) собирается в
  `lattice-tool`; в VM намеренно стоит `NoTcb`, который отказывает, вместо
  заглушки, которая «проверяет успешно».
- **Ed25519 без защиты от тайминг-атак.** Арифметика не константного
  времени; это зафиксировано в шапке модуля и не влияет на корректность
  (проверка подписи открытых данных).
- **`.latr` пишется в текстовом виде.** Это осознанно: трасса читаема,
  диффится построчно и не требует бинарного парсера; формат версионирован,
  и переход на бинарный v4 не сломает чтение v3.
- **Без `unsafe` в `lattice-runtime`.** §11.1 разрешает один аудированный
  модуль под `dlopen`; он появится вместе с реальными bind-вызовами, а до
  тех пор запрет `unsafe` строже спеки.

## Этап 5 — backend, choreographies, дифференцирование

324 теста в рабочем пространстве, сборка без предупреждений.

* **`lattice-diff` (§10).** `#[diff] fn f` материализуется как `f::grad`:
  прямой проход строит ленту прималов (она нужна для `x·y`, `x/y`, `sqrt`,
  `exp`, `ln` и для ветки, которую реально прошёл `Select`), обратный —
  накапливает котангенты. Правила: сложение/вычитание/умножение/деление,
  `FMA` (одно правило на узел), `sqrt`/`exp`/`ln`, `Sum` как свёртка
  (котангент каждой ветви = котангент свёртки), `Select` — производная
  *исполненной* ветки. Проверено против центральной разности
  (`|g_ad − g_fd| ≤ max(1e-5, 1e-5·|g_ad|)` из §11.3) на составных телах,
  и точными символическими значениями там, где они целые.
  Недифференцируемое отвергается с `E6004/DIFF_TARGET`: `floor`/`ceil`/
  `trunc`/`round` (нулевая производная п.в. и разрыв в изломе),
  float↔int касты, управление по сравнению, эффектные и захватывающие
  замыкания. Форма — `E6003/SHAPE`, и она проверяется по графу, а не по
  запуску: у `Reshape` обе формы хранятся в узле.
  Revolve: `S = min(N, max(1, ceil(log2(N+1))))`, равномерные чекпойнты,
  план — детерминированная функция `N`; проверено, что число снапшотов не
  превышает бюджет, пик памяти `O(log N)`, а прямой проход покрывает все шаги.
* **`lattice-chor` (§9).** Типизированные локации: `Located { node, linear,
  moved }`, провенанс композиционный (результат вызова наследует узел вызова,
  а не имя). Законы проверяются в порядке спецификации: локальность `E6001`
  (значение `T@a` использовано на `b` без `send`; аргумент вызова не на узле
  вызова; параметр/возврат на необъявленном узле), KoC `E6002` (удалённо
  наблюдаемый `match` без предшествующего `send_tag` *именно этому* узлу;
  тег не тому узлу не засчитывается), эскроу-линейность `E6003` (одно
  пересечение; ветки считаются по максимуму, потому что исполняется одна).
  EPP даёт по одной локальной функции на узел: `send` → `Send` у источника и
  `Recv` у адресата, `send_tag` → `SendTag`/`RecvTag`, узловые вызовы
  остаются на своём узле, ветка, целиком `Skip`, не размножается; узел,
  говорящий с партнёром, получает `eff(net)` (§9: EPP инжектирует `net`).
  Если закон нарушен — проекций нет вообще.
* **`lattice-llvm` (§11.2).** LIR → LLVM IR с opaque pointers: агрегаты живут
  в памяти, раскладка — в `getelementptr`. Инварианты из спеки реализованы
  как код, а не как комментарий: `align 64` на всех аллокациях,
  `llvm.ctlz`/`cttz`/`ctpop`, `llvm.fptosi.sat` для float→int, `llvm.memset`
  для `ExplicitZeroize`, `llvm.minimum`/`maximum` для `fmin`/`fmax`
  (NaN-распространяющие, как требует §11.3), `fp-contract=off` в strict и
  `attributes #0 = { "fp-contract"="fast" "reassoc"="nsz" }` в fast.
  **`checked` арифметика понижается до обычной операции** — предусловие
  несёт сертификат, а не runtime-ветка; это закреплено тестом
  (`!ir.contains("with.overflow")`).
  Тулчейн: `Toolchain::detect()` честно сообщает, чего нет; отсутствие
  clang/opt — `E5005/BACKEND` без VM-fallback. Поскольку `opt` в этой среде
  нет, добавлен локальный структурный верификатор IR (использование до
  определения, блок без терминатора, непарные скобки, дубли определений),
  который работает всегда, а `opt -passes=verify` подключается, когда он есть.

Найдено и исправлено в ходе ревью:

* в обратном проходе VJP дети узла индексировались как «последние
  `n_children` записей ленты»; для нетривиальных поддеревьев это неверно
  (поймано тестом на `Sum` и на ветке), теперь у каждого узла ленты есть
  явный список индексов детей;
* `select` в тесте был записан как `x > 1`, а семантика узла — «ненулевое
  условие берёт `then`»; тест приведён к реальной семантике, а семантика
  задокументирована;
* в IR-эмиттере `fptosi.sat` собирался как `llvm.fptosi.sat.i32.double`
  вместо `…i32.f64` (суффикс типа брался из IR-имени, а не из манглера);
* `Reshape` без формы не мог дать `E6003` — форма стала частью узла, и
  проверка стала статической;
* в `koc.rs` узел `match` определялся заглушкой `"a"`; теперь он берётся из
  таблицы локаций, которую ведёт `locality`, а `Env` несёт список
  объявленных узлов (заодно ловятся `send`/`send_tag` на необъявленный узел).

## Осознанные границы этапа 5

- **Тензорный путь AD узкий.** Скалярный (`f64`) VJP полон; `matmul`/`reshape`
  над тензорами представлены в графе и проверяют формы, но скалярный
  вычислитель их отвергает — полноценный тензорный VJP требует `core::Tensor`
  из stdlib (этап 6).
- **Revolve — расписание, а не исполнитель.** Плана чекпойнтов достаточно для
  проверки памяти/рекомпьютации; сам forward-over-reverse цикл по шагам
  подключается вместе с `fold` в lowering.
- **IR проверяется структурно, а не LLVM.** `opt -passes=verify`
  подключается автоматически, но в этой среде LLVM нет, поэтому
  «зелёный» результат даёт локальный верификатор; отсутствие тулчейна
  честно отражается как `E5005` на нативных целях.
- **EPP не генерирует Core-функции.** Проекции — это типизированные
  локальные операции (`LocalOp`), готовые к lowering; пере-верификация
  проекций в `lattice-core` появится вместе с генерацией Core из
  хореографии (этап 6, `lattice-tool`).

## Этап 6 — инструментальный контракт и CLI (`lattice-tool`, `lattice-cli`)

379 тестов в рабочем пространстве, сборка без предупреждений.

* **Один конвейер на все команды.** `lattice-cli::pipeline::analyze` —
  единственный путь: лексер → парсер → `expand_module` → обязательства →
  сортировка. `lat stats`, `lat view`, `lat mask` и `lat doc` смотрят ровно
  на ту программу, которую проверяет `lat check`, поэтому отчёт не может
  разойтись со сборкой. Обязательства прогоняются тем же солвером: отказ
  превращается в диагностику `E4002`/`E4003`/`E4004` с `CE` из модели.
* **Порядок диагностик (§15.1.1).** `E1 → E5(bind) → E2 → E3 → E4 → E6 → E7 →
  E5(backend) → E8`, внутри класса — по номеру, затем по позиции. E5
  разделён: `E5002`/`E5003` — это bind-preflight, `E5005` — backend, и спека
  ставит их в разные места очереди.
* **CEGSS одним форматом.** `lat check` печатает
  `◄ ⚠ REJECT <file>:<line> [CODE/SUB]: goal | CE: model` — строка, номер
  которой считается по символам источника (не по байтовому смещению), а
  `goal`/`CE` берутся из диагностики, с честным `-`, когда модели нет.
  `--first` укорачивает только показ, не саму проверку.
* **`--json` — контракт §13, а не дамп.** `{code, subcode, span{file, line,
  col, end_line, end_col}, message, goal, counterexample, residual,
  cert_ref}`; JSON написан руками (фиксированный порядок полей, без serde),
  потому что контракт — это *порядок и написание*, а не удобство сериализации.
* **`lat` (§15.2).** `check` (`--json`, `--first`), `build`
  (`--target llvm|llvm-ir|c-lib|c-shared`, `-o`, `--fp-mode`, `--triple`,
  `--freestanding`, `--quiet`), `run` (`--entry`, `--caps`, `--arg`),
  `test` (`--suite`), `view` (`--ssmf`/`--human`), `stats`, `mask`
  (`surface|файл`, `--stats`), `doc` (`-o`), `format` (`--check`, `--write`).
  Коды возврата: 0 — чисто, 1 — отказ или упавший тест, 2 — ошибка
  командной строки. Неизвестный флаг — ошибка, а не тихое значение по
  умолчанию: опечатка не должна становиться настроением сборки. Флаг,
  который команда принимает, но не читает, — тоже ошибка: у `run` нет
  `--json` (§15.2 его не перечисляет), а `--emit-header`, `--sign-key`,
  `--trusted-pubkey`, `--std-dir`, `--runtime-dir` не реализованы вовсе и
  отвергаются. Проверка — таблица команд в `Args::validate` и тест
  `run_rejects_a_flag_it_does_not_implement`.
* **`lat format` — по токенам.** Формат работает на потоке токенов, поэтому
  не может изменить смысл: он решает только, где стоит пробел. Правила
  фиксированы (4 пробела, не более одной пустой строки, 100 колонок для
  переноса по запятой), закреплены свойством `format(format(x)) == format(x)`
  и тестом «поток токенов до и после совпадает».
* **`lat view --ssmf`** переименовывает регионы и значения плотно (`y0`,
  `x0`, …) и печатает терминаторы этими же именами — внутренние SSA-номера
  не утекают даже в `br`/`jmp`.
* **`lat doc`** берёт `///`-блоки из источника по `item.span`: в AST
  комментариев нет (лексер их выбрасывает, §2.1), поэтому документирование —
  свойство текста, а не узла. Пустая строка между комментарием и элементом
  отрывает документацию; публичность берётся из `vis.is_public()`.
* **`lat mask`** — 23 семейства опкодов в фиксированном битовом порядке;
  `from_name` принимает и имя семейства, и настоящие строки `Op::family()`
  (`chan_send`, `arc_new`, `matmul`, …) — таблица выписана явно, чтобы новый
  опкод нельзя было «случайно» отнести к семейству по написанию.
* **`lat test`** находит `#[test]` в расширенных элементах и исполняет их в
  VM: успех — отсутствие исключения и `()`/`true` в качестве результата.

Найдено и исправлено в ходе ревью:

* **`erase` терял арифметику, операндом которой был параметр.** Стирание
  восстанавливало Core-id параметров позиционной догадкой `value i == param
  i`, но lowering выдаёт значение параметра *до* узла-заметки
  `Ghost { note: "param a" }`, поэтому реальные id идут вперемешку с
  заметками (`0, 2` при параметрах `a, b`). Инструкция с неотображённым
  операндом молча выбрасывалась — `fn add(a, b) { a + b }` стирался в
  `ret` без сложения, а VM возвращал `()`. Теперь параметры
  восстанавливаются по графу: это значения, использованные как операнды, но
  нигде не определённые (ни инструкцией, ни параметром региона), в порядке
  возрастания id = в порядке объявления. Ручной Core с позиционной
  конвенцией даёт тот же ответ, поэтому обе конвенции совпадают; на это
  добавлен end-to-end тест `lat run` → `42`.
* `lat view --ssmf` печатал терминатор через `Debug`, то есть сырыми id
  (`-> Ret([4])`), хотя сам модуль обещает не показывать внутренние номера;
  терминаторы теперь рендерятся именами представления.
* `lat view` (human) печатал типы через `{:?}`, вываливая `Type { kind: Path
  { … } }`; используется `Type::describe()`.
* `lat mask --stats` считал семейства по строкам `Op::family()`
  (`chan_send`), а печатал канонические имена — счётчики не сходились с
  заголовком; семейство теперь нормализуется через `OpcodeFamily::from_name`.
* `lat format` ставил пробел перед `(` в объявлении (`fn f (x: u32)`), терял
  отступ после `{` и оставлял лишние пустые строки; правила поправлены и
  закреплены идемпотентностью.
* `lat check --json` печатал байтовые смещения (`start`/`end`) вместо
  требуемого §13 объекта `span` со строками и колонками; формат приведён к
  контракту, а `line_col` считает символы.

## Осознанные границы этапа 6

- **`--target lbc` не эмитится.** `.latb`-контейнер собирается пайплайном
  этапа 4 (упаковка/подпись/PCC), но отдельного LBC-бэкенда в этом этапе нет;
  команда говорит это прямо, а не пишет пустой файл.
- **`lat coalesce`/`lat mcp`/`lat lsp` не реализованы как процессы.** Общий
  с ними контракт §13 (`check --json`, `GET_MASK`-подобные ответы) уже
  отдаётся `lat mask --stats`, `lat stats --json` и `lat check --json`;
  сами серверы LSP/MCP — отдельная работа поверх этого JSON.
- **`lat test --suite N`** разбивает найденные `#[test]` по 32 корзинам
  (позиция по модулю), потому что приёмочных сьютов §16 (по 32 группам) в
  репозитории ещё нет; когда появятся, отображение станет явным.
- **`lat doc` рендерит generic-аргументы как `Path[...]`**: полноценный
  рендер требует `Expr::describe` в `lattice-ast`, которого пока нет.
- **`lat build` без тулчейна.** `llvm-ir` пишется всегда (структурный
  верификатор IR), нативные цели без clang дают `E5005/BACKEND` — как и в
  этапе 5.

## Этап 7 — финальное ревью и трассируемость заявок

394 теста в рабочем пространстве, сборка без предупреждений, `lat audit-repo`
— 9 проверок, 0 падений.

* **`lat audit-repo` (§16 сьют 30, §6.1).** Аудит проверяет *свойства
  репозитория*, а не программы: бюджеты LoC по метрике §12.6 (без тестов),
  `#![forbid(unsafe_code)]` в каждом корне crate'а (для бинарного crate —
  `main.rs`), отсутствие `unsafe`-блоков и `unsafe fn/impl/trait` вне
  комментариев, отсутствие внешних зависимостей, отсутствие флагов-послаблений
  §15.2 и наличие корпуса §14. Каждая проверка — измерение, а не утверждение
  «выглядит нормально»: проверка, которую нельзя выполнить, падает с причиной.
  `--json` отдаёт `{passed, checks[], loc{}, unsafe_sites[], names_only[],
  external_deps[]}`.
* **Проверка достижимости диагностик.** Аудит читает таблицу кодов из
  `lattice-ast/src/diag.rs` (источник — генератор, а не переписанный список) и
  ищет места, где код действительно создаётся: `ErrorCode::X` или строка в
  `Reject` солвера, вне тестов, комментариев, самого таксономического файла и
  таблицы соответствия в CLI. Результат: **41 из 50** кодов порождается;
  9 объявлены в `NAMES_ONLY` и проверяются **в обе стороны** — незадекларированный
  непорождаемый код и порождаемый код, попавший в список, одинаково валят аудит.
  Это и есть механизм, который не даёт `STATUS.md` разойтись с кодом.
* **`STATUS.md`.** Заявки Appendix C переписаны в терминах *этой* реализации:
  «в модели», «частично», «условие соблюдено», «НЕ ЗАЯВЛЕНО». Отдельно
  сказано, что `VM ≡ LLVM` побитово не установлено, стресс-прогоны TSan/ASan
  не выполнялись, а γ-модель `fast`-FP не измерялась.
* **`DEVIATIONS.md`.** 14 записей с указанием раздела спеки, фактического
  поведения и последствий, каждая помечена «не сделано» или «осознанно».
  Ни одна не меняет семантику молча: где правило не проверяется,
  соответствующая диагностика отсутствует, а не подменяется успехом.
* **`README.md`.** Заменена заглушка шаблона на описание проекта, команд и
  раскладки crate'ов со ссылками на `STATUS.md`/`DEVIATIONS.md`/`REVIEW.md`.

Найдено и исправлено в ходе ревью:

* **`lattice-runtime` описывал себя неверно.** Док-комментарий утверждал, что в
  crate'е есть «один `unsafe`-модуль `ffi` для `dlopen`», но ни модуля, ни
  `unsafe` не было. Комментарий приведён к правде, а crate получил
  `#![forbid(unsafe_code)]` — теперь заявление «`unsafe` в проекте нет»
  проверяется аудитом, а не берётся на слово.
* три crate'а (`lattice-solver`, `lattice-expand`, `lattice-runtime`) не
  объявляли `#![forbid(unsafe_code)]`; добавлено, бинарь `lat` — тоже.
* первые версии аудита **проходили сами себя**: таблица `FORBIDDEN_FLAGS` и
  список игл `unsafe {` в `audit.rs` засчитывались как находки. Теперь
  исключение ровно одно — сам файл аудита, — оно названо в детали проверки, а
  тесты-фикстуры подтверждают, что тот же текст в другом файле валит аудит.
* `NAMES_ONLY` в первом прогоне считался «порождающим» для всех девяти кодов
  (строки вида `"E2004"` внутри самого аудита); исключение файла исправило
  измерение с «50 из 50» на честные «41 из 50».
* проверка `#![forbid]` смотрела только на `src/lib.rs` и не видела
  бинарный crate `lattice-cli`; теперь корнем считается `lib.rs` или `main.rs`.

## Осознанные границы этапа 7

- **`STATUS.md` — снимок, не инвариант.** Числа тестов и LoC меняются; инвариант
  — команды и аудит (D-14).
- **Аудит не запускает сборку.** `lat audit-repo` читает исходники, но не
  вызывает `cargo`: он не заменяет `cargo test` и не утверждает, что
  тесты прошли — это делает прогон, на который он ссылается.
- **`stdlib/` и сьюты §16 остаются невыполненными** (D-01, D-02), и это
  записано в `STATUS.md` как отсутствие, а не как готовность.

## Этап 8 — начало библиотеки (`stdlib/core`, §12.1) и найденные при этом дефекты

402 теста в рабочем пространстве, сборка без предупреждений, `lat audit-repo`
— 9 проверок, 0 падений.

* **`stdlib/core/`** — первый слой библиотеки §12: `Option`/`unwrap_or`,
  `Result`/`Either`/`Ordering`, фундаментальные трейты (`Copy`, `Send`, `Sync`,
  `Public`, `CAbi`, `Diff`, `Zeroize` — производные маркеры §4.1, и `Clone`,
  `Free`, `Default`, `Eq`, `Ord`, `From`, `Into`), восемь чистых функций в
  `numeric.lat`. Все файлы обязаны проверяться: `cargo test -p lattice-cli
  --test stdlib` гоняет по ним `lat check` (включая `--json` = `[]`), так что
  библиотечный файл, переставший проверяться, не пройдёт мимо.
* **Границы записаны заранее.** Алгоритмы, требующие `fold` с убывающей мерой,
  не написаны: обязательства меры для таких форм пока отвергаются, и
  «написать sort, который не проверяется» было бы хуже, чем честная дырка.
  Это зафиксировано в `DEVIATIONS.md` (D-01) и в `stdlib/README.md`.

Три дефекта компилятора, найденные написанием библиотеки (а не чтением кода):

* **`usize`/`isize` не были `Copy`.** В `lattice-core::cert_check::SCALARS` не
  хватало двух примитивов, поэтому `usize` считался *линейным*, и
  `mid(lo, hi) { lo + (hi - lo) / 2 }` отвергался как `E3001/DOUBLE_CONSUME`.
  Спека (§4.1) требует `Copy` для всех примитивов; список дополнен, тест
  перебирает все 12 примитивов.
* **Проверка делителя не имела смысла, а литеральный делитель не исключался.**
  Обязательство `DivZero` строилось как `-d - 1 <= 0`, то есть `d >= -1`;
  контрпример выходил `#v2=-2`, а `x % 2` не проходил вовсе. Теперь случаев три:
  литеральный ненулевой делитель решается на lowering'е (обязательства нет),
  нулевой литерал даёт заведомо ложную цель (`1 <= 0`), беззнаковый
  переменный — цель `d >= 1` (и контрпример `d=0`, то есть по делу), а
  знаковый переменный отвергается с текстом «нужен знаковый страж: `divisor != 0`
  не линеен», потому что дизъюнкцию `d ≥ 1 ∨ d ≤ -1` линейное обязательство
  выразить не может — приближать её молча нельзя.
* **Документация терялась после любого не-ASCII символа.** `docs_before`
  принимал байтовое смещение спана за индекс в массиве `char`, поэтому у
  `Option` в `stdlib/core/option.lat` (после тире в шапке модуля) `///`-блок
  «отклеивался». Разбор переведён на байты, добавлен регрессионный тест:
  смещение спана — байты, и это уже второй раз, когда смешение байтов и
  символов дало тихую ошибку (первый — в нумерации строк CEGSS).

## Осознанные границы этапа 8

- **Слой `core` — объявления и простые тела.** Контракты (`requires`/
  `ensures`) выписаны только там, где они действительно доказываются
  (`abs_diff`, `mid`); постусловия со сложными формами (`min_u64`) пока
  отвергаются — это ограничение проверки контрактов, а не библиотеки.
- **`std`/`stdx` не начаты** (D-01): коллекции, текст, итераторы и OS-сервисы
  требуют `fold`/рекурсии с мерами и `sys`-биндингов, то есть упираются в те же
  обязательства и в отсутствие clang.
- **`#[example]` и валидация `cost`/`eff`** из §12.4 не реализованы: подпись
  элемента достижима (`lat doc`), пример и проверка стоимости — нет.

## Этап 9 — обязательства меры `fold` и первый реальный `std` (§7, §12.2)

**Задача.** Без проверяемой меры `fold` нельзя написать ни один цикл: любая
функция с `fold` либо отвергалась, либо (хуже) принималась по вакуумному
обязательству. Это блокировало `sort`/`search`/`gcd`/`sha256` и весь слой `std`.

**Что было не так.** `lower_fold` порождал единственное обязательство
`Progress` — цель `-m <= 0` в регионе выхода, без гипотез входа. То есть
доказывалось `m >= 0` в контексте, где про состояние не известно ничего:
для беззнакового состояния это верно тривиально (обязательство слишком слабое),
для знакового — ложно (слишком сильное), а **убывание не проверялось вообще**:
`meas(n - i, LINEAR)` и `meas(n - i, HALF)` принимались одинаково, `Decay`
разбирался и никуда не шёл. `Stmt::Next` прыгал на заголовок без подстановки
меры и без проверки арности.

**Что сделано.** Четыре обязательства, ровно по индукции:

1. `loop invariant holds at entry` — инвариант подставлен начальными
   значениями слотов и доказывается в контексте `requires`;
2. `fold measure non-negative under the invariant` — `m >= 0` **на входе**;
3. `fold invariant is preserved` — `inv` после подстановки значений `next`,
   в контексте гипотез пути (`if i < n` даёт `i < n`) и самого инварианта;
4. `fold measure decreases` — `m' - m + 1 <= 0` для `LINEAR`, `2*m' - m <= 0`
   для `HALF`, тоже под гипотезами пути.

Инвариант предполагается **только после** того, как доказан на входе, — иначе
это была бы не индукция, а пожелание. Подстановка `next` одновременная
(`next x = y, y = x` — обмен, а не `y = y`). `let` внутри тела `fold`
запоминается как определение и подставляется вместе со слотами, иначе `mid`
оставался свободной переменной и `mid < hi` было недоказуемо. Деление на
положительный литерал переписывается в новую переменную `q` с точными
аксиомами пола: `k*q <= a <= k*q + k - 1`; имя переменной — каноническая
линейная форма числителя, так что одно и то же деление в мере и в `next` —
одна и та же неизвестная (иначе убывание доказывалось бы о разных величинах).

**Семь дефектов, найденных этой работой** (ни один не был виден из чтения кода):

* **`a[mid]` разбирался как тип-аргумент.** Парсер сначала пробовал
  `parse_type` на содержимом `[...]` (для `ptr.vec_load[64]`), а `mid`
  синтаксически тоже тип, поэтому индекс превращался в `Tuple([])`, и
  обязательство границ не имело о чём говорить. Теперь решение принимает
  *приёмник*: `Field`/`MethodCall` — тип-аргумент, значение — индекс.
  Регрессионный тест: `an_index_with_a_name_is_an_index_not_a_type_argument`,
  `a_builtin_still_takes_its_type_argument`.
* **Обязательства индекса не могли пройти никогда.** `ObligationKind::Index`
  шёл в тактику `arr`, у которой нет модели read-over-write (`ob.arr == None`),
  и она отвергала с «missing its read-over-write model». Проверка границ —
  арифметика: при отсутствии модели тактика уходит в обычный `auto`-каскад.
* **`#len(a)` не был связан с `n`.** Для `a: Arr[T, n]` длина — это аргумент
  типа, но гипотезы `#len(a) = n` не было, поэтому `a[mid] < n` было
  недоказуемо в принципе. Добавлено в `push_binding_facts` вместе с `#len >= 0`.
* **`Fin[n]`/`Nat[..]`: символические границы терялись.** `index_bound` читал
  только `TypeArg::Const`, а `Fin[n]` парсится как `TypeArg::Type`. Из-за этого
  `i: Fin[n]` не давал `i < n`, а `own Arr[T, n]` — длину. Введён
  `type_arg_expr`.
* **`Fin`/`Nat`/`Int` считались линейными.** `is_linear` смотрел на «holds
  `Copy`», а про эти скаляры таблица ничего не знала, поэтому второй `i` в теле
  давал `E3001/DOUBLE_CONSUME`. Это целые скаляры (§4.1) — теперь `Copy`.
* **`arr[i]` потреблял `own`-массив.** Индексация — чтение через заимствование
  (§4.3), поэтому `let arr = arr.with(i, v)` после чтения элементов легален;
  `safe_swap` из §14.1 перестал отвергаться. Перенос *элемента* из массива
  собственных значений по-прежнему не моделируется — записано в границах.
* **Состояние заимствований не изолировалось по ветвям `if`.** Гипотезы
  сохранялись/восстанавливались, а `env` — нет: `if i == j { arr } else { … }`
  отвергался как двойное использование, потому что `arr` «потреблялся» в
  then-ветви. Ветви теперь начинают с одного состояния, а на слиянии
  связанное в любой ветви считается связанным.

Плюс один дефект устойчивости: **паника в симплексе на больших константах**
(`requires n <= 4294967295` + равенство длин роняло `Fraction::add` по
переполнению `i128`). Арифметика поиска сертификата переведена на проверяемые
операции: переполнение означает «сертификата нет» (`BudgetExceeded`), а не
завёрнутый вес. Завёрнутый вес — это неверный сертификат, поэтому компромисса
здесь нет; тест `huge_bounds_do_not_panic_the_certificate_search`.

**Результат.** `stdlib/std/`: `search.lat` (`binary_search` с `HALF`),
`sort.lat` (`selection_sort` — два вложенных счётных `fold`),
`numeric.lat` (`pow10`, `sum_to`, `gcd` через вычитание, `factorial`). Все
проверяются, все с проверенной мерой; `E4002` теперь означает то, что написано
в спеке: цикл, который не доказан. Тестов: 402 → **413** (`--test fold` — шесть
случаев «принято/отвергнуто» по каждому обязательству).

### Осознанные границы этапа 9

- **Мера — линейная форма над слотами и параметрами.** `len(a)`, `a.len()`,
  поля и приведённые выражения линеаризуются; произведение двух переменных —
  нет. Поэтому `n*n - i*i` как мера не выражается (счётчик — выражается).
- **`let` внутри `fold` даёт определение, но не призрак-переменную.** Связь
  `mid = lo + (hi - lo)/2` предполагается равенством (она верна по
  построению), а не доказывается; это единственное место, где гипотеза
  добавляется без обязательства, и она добавляется только для `let` внутри
  тела `fold`.
- **Деление моделируется аксиомами пола, а не оператором.** Для отрицательного
  числителя аксиомы — ослабление (они верны и для `floor`); через беззнаковое
  состояние отрицательный числитель не достигается, но если появится знаковая
  арифметика с делением, это надо пересмотреть.
- **Рекурсия без меры.** Обязательство меры привязано к `fold`; рекурсивная
  `fn` его не получает, поэтому в проверенной библиотеке её нет (D-01).
- **Ветвление и присваивание не сливаются в φ-узел.** После `if` связанное
  состояние — объединение «связано в любой ветви», а значение присвоенной
  внутри ветви переменной остаётся входным: присваивание в ветви — известное
  ограничение lowering'а, а не проверки (в библиотеке не используется).

## Этап 10 — `for`/`while` (§3.3): семантика, обязательства и три дефекта исполнения

### Что сделано

- `for i in lo..hi with (s…)` понижается в регионы `for.head` / `for.body` /
  `for.exit` с состоянием, параметрами блока и обратным ребром, несущим слоты.
  Границы `lo`/`hi` вычисляются один раз (до головы), мера — `max(hi - lo, 0)`,
  инвариант входа — `(lo <= i && i <= hi && inv_s) || (i == lo && hi < lo)`.
- `while (c) with (s…) meas(m, DECAY) inv(P)` — те же обязательства. Шаг
  проверяется **целиком** на обратном ребре (`step_obligations`): обновление
  состояния `i = i + 1; k = k - 1;` сохраняет `i + k == n`, хотя первое
  присваивание само по себе — нет; проверка по отдельным присваиваниям
  отвергала корректные циклы. Пер-присваивание остаётся только для слота,
  присвоенного внутри `if`/`match`, где целого обновления не существует.
- Присваивание индексу цикла отвергается: `E3002/NOT_ASSIGNABLE`
  (правило §3.3 «`i` не присваиваем»). Код `E3002` вышел из `NAMES_ONLY` —
  аудит это увидел и потребовал правки, что и было сделано.

### Найденные и исправленные дефекты

1. **Окружение VM было региональным.** После каждого `Jmp`/`Br` машина
   собирала `env` только из параметров целевого региона и теряла все
   доминирующие значения — отсюда `E5005/VM: LIR value %N is undefined` на
   любом ветвлении. Теперь `bind_params` *дополняет* общефункциональную карту.
2. **Выход `fold` типизировался по первому слоту.** `done acc` на слоте `u64`
   с пустым параметром выхода давал `()`; тип берётся из выражения `done`
   (`FoldSpec.done_ty`).
3. **`else if` затирал терминатор.** Внешний `if` ставил `Jmp` на join даже
   тогда, когда вложенный `if` уже установил свой терминатор, — цепочка
   `else if` уходила на join вместо вложенного условия (бесконечный цикл).
   Проверка идёт по терминатору *целевого* региона, а не текущего.
4. **Запись обновления состояния терялась при закрытии блока тела.**
   `pop_scope` выбрасывала записанное присваивание слота как обычный `let`,
   поэтому на обратном ребре мера «после шага» совпадала с мерой «до»
   и корректный `while` отвергался как не убывающий. Теперь обновление
   состояния хранится отдельно от `let`-определений и не является
   областью видимости.
5. **Обязательство меры `while` не выставлялось вовсе.** Вызов
   `decrease_obligation` стоял внутри ветки, которая выполнялась только при
   отсутствии терминатора у тела, поэтому `while (k > 0) … meas(k) { k = k + 1 }`
   принимался. Обязательства шага теперь выставляются независимо от того,
   чем закончилось тело, и дублирования с `step_obligations` нет.

### Проверка

```
lat run /tmp/lat/if1.lat --entry f --arg 5                 # 6
lat run /tmp/lat/fold1.lat --entry pow10 --arg 3           # 1000
lat run /tmp/lat/gcd.lat --entry gcd --arg 12 --arg 18     # 6
lat run /tmp/lat/g1.lat --entry g1 --arg 1 --arg 1         # 1
lat run /tmp/lat/g2.lat --entry g2 --arg 4                 # 8
```

`crates/lattice-cli/tests/loops.rs` фиксирует и проверки (`for`-инвариант в
точке присваивания, недопустимость присваивания индексу, доступность стража
`i < n` для обязательства индексации, `while`-инвариант), и исполнение
(`fold` с `done`, цепочка `else if`, `if` в позиции значения).

### Осознанная граница этапа 10

Исполнение цикла, тело которого читает значение извне, по-прежнему не
работает: параметры регионов не прошиты (D-15). Проверка при этом полная —
именно поэтому тесты этапа разделены на «проверяется» и «исполняется», а не
выдают одно за другое.

## Этап 11 — воспроизводимое окружение и первый измеренный срез `VM ≡ LLVM`

### Задача

Среда разработки не содержит `clang`/`lld`, поэтому нативные цели (§11.2) и
дифференциальная проверка (`§11.4`, D-11) были недоступны: `lat build --target
llvm|c-lib|c-shared` возвращал `E5005/BACKEND`, и это было записано как D-05.
Требование этапа: если окружению не хватает пакетов — упаковать проект в образ
и запускать/тестировать через него.

### Что добавлено

- `Containerfile` — три стадии: `toolchain` (rust + `clang`/`lld`/`llvm` +
  libc), `test` (**весь** конвейер проверки выполняется при сборке образа: fmt,
  build, test, `audit-repo`) и `runtime` (образ с `lat` в `ENTRYPOINT` и
  smoke-тестом, который ничего не утверждает сверх того, что умеет код).
- `scripts/test-in-container.sh` — `verify` (по умолчанию), `image`, `run`,
  `shell`; рантайм `podman` → `docker` → `CONTAINER_RUNTIME`; без рантайма
  скрипт завершается с кодом 2 и печатает, как поставить podman и как прогнать
  набор нативно.
- `scripts/native-check.sh` — по строке на возможность тулчейна: есть ли
  clang-драйвер, эмитится ли IR, компилируется ли он, собирается ли и
  запускается ли нативный exe, и совпадает ли ответ с VM. Отсутствие тулчейна
  печатается как `skipped`, а не как успех.
- `.containerignore`, `scripts/smoke.lat`, `scripts/branchy.lat` — входные
  данные обеих проверок.

### Ограничение этой среды и что вместо образа

В песочнице нет ни `podman`, ни `docker`, ни `buildah`, а сеть открыта только к
`pypi.org`/`github.com` — реестр образов и зеркала Debian недостижимы
(`registry-1.docker.io` и `deb.debian.org` не отвечают), прав root тоже нет.
Поэтому образ здесь **не собирался**; вместо этого clang-драйвер получен из
`pypi` (`ziglang` → `zig cc`) и все шаги `native-check.sh` выполнены им.

### Найденный и исправленный дефект

`lat build --target llvm` не собирал **ничего**: обёртка `main` эмитировала
`call void @entry()` без аргументов независимо от сигнатуры и прикрепляла
`!lat.entry !0`, не определяя `!0`. clang отвечал `use of undefined metadata
'!0'`, и путь не покрывался ни одним тестом. Обёртка теперь повторяет сигнатуру
входа (нулевые аргументы, результат отбрасывается), `!0` определяется, а вызов
закреплён двумя unit-тестами.

### Проверка

```
IR compiler                  clang     (zig cc через обёртку `clang`)
emit IR (single region)      ok
compile IR (clang)           ok
emit IR (two regions)        rejected (known gap, D-15)
native exe (clang)           ok — built and exits 0
vm == llvm (clang)           ok (7)
vm run pow10(3)              ok (1000)
```

`lat build scripts/smoke.lat --target c-lib` даёт `.a`, собранный с C-обвязкой
бинарник печатает `7`, и `lat run … --arg 3 --arg 4` печатает `7` — это
**первый измеренный срез** `VM ≡ LLVM`; заявлением §11.4 он не является и в
документах так не назван. `cargo test --workspace` — 425 тестов, 0 падений,
`lat audit-repo` — 9/0.

Сам `Containerfile` проверен линтером (`hadolint` 2.17, из `pypi`): 0 замечаний —
он разбирается, и предупреждения, которые были (`DL3008` о пинах пакетов,
`DL4006` о `pipefail`), либо исправлены, либо отключены с объяснением.
Собранный образ здесь получить нельзя (нет рантайма и нет сети до реестра), и
это записано в D-05, а не спрятано.

## Этап 12 — CI: один job, измеренный, без костылей

### Задача

Контейнерный путь (этап 11) требует рантайма, которого в этой среде нет, а
`zig cc` — обходной путь. Требование: убрать обходные пути из *тестирования* и
сделать минималистичный, но эффективный CI в GitHub.

### Что сделано

`.github/workflows/ci.yml` — один job `fmt · test · audit` на `ubuntu-latest`:

1. `cargo fmt --all -- --check` (~1 с);
2. `cargo test --workspace --all-targets` (425 тестов, ~13–27 с);
3. `cargo run -p lattice-cli --bin lat -- audit-repo --root .` (~1 с);
4. `scripts/native-check.sh` — что умеет `clang` раннера (§11.2/§11.4): IR,
   компиляция, нативный exe, `VM ≡ LLVM` на одном срезе.

Плюс `concurrency: cancel-in-progress`, `timeout-minutes: 15`,
`RUSTFLAGS=-D warnings` (нулевые предупреждения — заявление репозитория),
`CARGO_NET_OFFLINE=true` (нулевые внешние зависимости — тоже заявление) и
`CARGO_PROFILE_DEV_DEBUG=0`/`CARGO_PROFILE_TEST_DEBUG=0`.

### Что показали прогоны

Первая версия (checkout v4, `dtolnay/rust-toolchain`, `Swatinem/rust-cache`,
отдельный шаг build) — **58 с**. Разбор по шагам через API:

| Шаг | Время |
|---|---|
| установка тулчейна | 12 с |
| восстановление кеша | 1 с (кеш: **936 байт**) |
| build | 22 с |
| test | 15 с |

Отсюда два вывода, оба применены: установка тулчейна не нужна (на образе
раннера уже есть актуальный stable — версия печатается в лог), а кеш `target/`
для проекта без зависимостей бесполезен: свежесть cargo считается по mtime, а
свежий checkout новее всего восстановленного. Итог — **35–45 с** и ни одного
стороннего action'а, кроме `actions/checkout@v5`.

Отдельным одноразовым workflow (затем удалён) на железе GitHub измерена цена
отладочной информации: холодная сборка тестовых целей 21 с с ней и 13 с без неё
(−38%); `target/` — 508 МБ против 96 МБ локально. Числа перенесены сюда, файл
удалён.

### Найденные по ходу дефекты

- `actions/checkout@v4` тянет Node 20, а раннеры уже ругаются на это аннотацией
  в каждом прогоне — обновлено до `v5`.
- Первая версия ставила тулчейн и кеш «на всякий случай»: 12 с и 1 с на каждом
  прогоне за нулевую пользу. Эффективность здесь — это *измерение*, а не
  привычка.

### Границы

- **Логи workflow из этой среды не читаются**: `results-receiver.actions.githubusercontent.com`
  недоступен, поэтому тайминги шагов берутся из API (`/actions/jobs/{id}`), а не
  из вывода шагов. Сами прогоны видны через `gh run list/watch`, и все они
  зелёные.
- **Обязательный статус-чек не включён**: branch protection требует прав
  администратора репозитория, а доступ интеграции — 403. То есть CI *запускается*
  на каждый push и PR, но «красный запрещает merge» пока держится на дисциплине.
- `lat audit-repo` в CI проверяет код, а не текст `STATUS.md`; числа в
  документах остаются снимком (D-14).

## Этап 13 — регионы, которые действительно передают значения (D-15), и SSA в бэкенде

### Задача

D-15 был записан как «параметры регионов не прошиты»: `lat check` доказывал
обязательства, но `lat run` для цикла с накоплением уходил в бюджет шагов, а
`lat build --target llvm-ir` отклонялся с `use of undefined value %R2`. Симптомы
выглядели как три независимых дефекта (VM, стирание, эмиттер), и это
действительно три слоя — но причина одна: регион читал значения, которых ему
никто не передавал.

### Что сделано

- **`lattice-expand::sew` — построение SSA после lowering.** Неподвижная точка по
  регионам: значение, прочитанное в регионе и определённое вне его, получает
  свежий параметр, использования переписываются на него, а каждое ребро
  дополняется одним аргументом на параметр. Чтения в аргументах терминатора —
  то есть обратное ребро цикла — считаются такими же чтениями: `for` передавал
  в голову аккумулятор, которого в его регионе не было.
- **`lower_if` сливает ветви как φ.** Переменная, о которой ветви спорят,
  становится параметром точки слияния; каждая ветвь передаёт своё значение, а
  литерал материализуется *внутри* ветви (после выхода из неё константа попала
  бы не в тот регион). Терминатор ставится в тот регион, где реально оказался
  контроль, поэтому вложенный `if` в хвосте ветви больше не оставляет висячую
  точку слияния.
- **`lattice-lir::erase` выбрасывает аргумент вместе с параметром.** Параметр
  типа `()`/токен стирается (у него нет представления во время исполнения), но
  его аргумент оставался и сдвигал все последующие на слот — `for` с `if` внутри
  связывал `()` с аккумулятором.
- **LLVM-бэкенд: `phi` по настоящим рёбрам и типы операндов.** Параметр региона
  эмитируется как `phi` над входящими рёбрами (одна запись на предшественника),
  а не как `phi [ 0, %R<сам себя> ]`; сравнение типизируется по операндам
  (`icmp sgt i1 %v0, %v1` было следствием того, что тип результата сравнения —
  `bool`); `()` получил представимый тип (`add void 0, 0` — не IR); регион, в
  который никто не ветвится (`else if` оставляет такие), не эмитирует `phi`
  без предшественника.
- **Структурная проверка IR стала доминантно-корректной.** Метки блоков больше
  не считаются значениями (`br label %R2` — это метка), а `phi` может ссылаться
  вперёд на блок, который определит значение (обратное ребро). Заодно проверка
  ловит то, что раньше проскакивало: `phi`, называющий собственный блок, и
  параметр без входящего ребра.
- `scripts/native-check.sh`: «emit IR (two regions)» перестал быть известным
  пробелом и стал обязательной проверкой, добавлена «emit IR (loop)» на новом
  `scripts/loopy.lat`. Отладочные дампы — `LAT_DUMP_CORE`, `LAT_DUMP_PRE`,
  `LAT_DUMP_ERASE`, `LAT_DUMP_IR`, `LAT_TRACE_VM`.

### Проверка

```
lat run <if: x > 3 ? x + 1 : x> --arg 5          # 6
lat run <for 0..4, acc += i>                     # 6
lat run <for 0..n, if i % 2 == 0 { acc += i }> 6 # 6   (n = 7 → 12)
lat run <while k > 0, i++, k-- >  --arg 5        # 5
lat run pow10 --arg 3                            # 1000
lat run gcd --arg 12 --arg 18                    # 6
lat build scripts/loopy.lat --target llvm        # собирается clang'ом
```

`crates/lattice-cli/tests/regions.rs` — шесть тестов: захват в одной ветви, в
обеих, вложенный `if`, `for` с накоплением, `while`, и проверка формы
эмитированного IR (`phi` по рёбрам, типизированный `icmp`, отсутствие
самоссылающегося `phi`).

### Осознанная граница этапа 13

Сравнение значений разной ширины по-прежнему не расширяется (`pow10(n: u32)`):
VM считает верно, LLVM-бэкенд отклоняется clang'ом с внятным текстом — D-17.
Это уже не про передачу значений, а про унификацию типов операндов.

## Этап 14 — операция знает свою ширину (D-17)

### Задача

Проверка типов принимала `b + a` при `b: u64`, `a: u32`. Дальше ширины никто не
следил: lowering отдавал операнды как есть, бэкенд получал
`add i64 %v1, %v0` с операндом `i32` и clang такое отвергал, а VM считала
(её значения безтиповые). Два потребителя одного и того же Core расходились —
ровно тот класс дефекта, который D-15 закрыл для *значений*, но не для *типов*.

### Что сделано

- **Унификация операндов при lowering.** `unify_operands`/`coerce_to` вставляют
  явный `Op::Cast` на узкую сторону, так что Core, стирание, VM и бэкенд видят
  одну и ту же ширину. Правила расширяющие (целые → к большему, равные ширины
  с разной знаковостью → следующая знаковая, целое против вещественного →
  вещественное).
- **Литерал берёт тип контекста (§2).** `a + 1` при `a: u32` — это `u32`, а не
  `i64`: иначе функция, объявленная `-> u32`, возвращала `i64`. Вещественный
  литерал при этом не оцеличивается: `a < 2.5` при `a: u64` идёт в `f64`.
- **`sew` не перезаписывает известные типы** (вывод заполнял операнды типом
  результата, и `u32`-параметр превращался в `u64`-параметр региона).
- **Бэкенд:** `trunc`/`zext`/`sext`/`fpext`/`fptrunc`/`ptrtoint`/`inttoptr` по
  ширине и знаковости вместо одного `trunc` на все случаи; вещественная
  константа вводится `fadd …, 0.0`, а не `add double …, 0`.
- **Обязательства называют то же, о чём говорят гипотезы.** Цель сдвига
  (`amount < bits`) уходила в bit-vector тактику и отклонялась всегда, включая
  `a << 3`; теперь её решает LIA, и она сформулирована через исходное выражение,
  поэтому `requires n < 64` её доказывает. Так же для `a / b` с `requires b >= 1`.
- **`lat run --arg` читает значение по типу параметра**: `--arg 3` для `f64` —
  это `3.0`, а не `Int(3)`, на котором ломалась любая вещественная операция.
- **`Trap::Overflow`** вместо `Unsupported("300 does not fit in u8")`.

### Проверка

```
lat run <b + a, b: u64, a: u32> --arg 3 --arg 10        # 13
lat run <b < a>                 --arg 30 --arg 10       # true
lat run <a << b, requires b < 64> --arg 1 --arg 3       # 8
lat run <a + 1, a: u32>         --arg 41                # 42
lat run <a < 2.5, a: u64>       --arg 2                 # true
lat run <a + 1.5, a: u64>       --arg 2                 # 3.5
lat run <f64 * 2>               --arg 1.5               # 3
lat run pow10 --arg 3                                   # 1000 (и нативный билд)
lat build <все перечисленные> --target llvm             # clang принимает IR
```

`crates/lattice-cli/tests/numeric.rs` — 7 тестов: смешанные ширины (в обе
стороны и по знаковости), литерал в контексте, `fold` с узким параметром, `for`
с узкой границей, вещественный аргумент, вещественный литерал, форма IR
(`zext`/`sext`/`sitofp`/`fcmp olt double`, отсутствие `= add double`).

### Осознанная граница этапа 14

На 64 битах смешение `u64`/`i64` остаётся `i64` — расширять некуда, и это
зафиксировано в правиле вывода (`common_numeric`). Неявное *сужение* не
появляется: сужение — по-прежнему явный `as` с обязательством диапазона (§5).

## Этап 15 — корпус §14 как измерительный прибор (D-18)

### Задача

«0 из 10 программ §14 проходят» — это не метрика, а симптом: непонятно, где
дефект компилятора, где пробел чекера, где неверная фикстура, а где ошибка
самой спеки. Пока этого нет, любое «починили» ничего не значит.

### Что сделано

- **Корпус с корнями.** Все десять программ §14 объявлены так, как они и
  задуманы — библиотечными элементами (`pub`), иначе срабатывает §8/E7001 на
  функцию, которую в фикстуре никто не вызывает. Сверено с текстом спеки:
  восемь фикстур дословны, у §14.8 нормализованы угловые скобки (E-03), у
  §14.10 — только переносы строк.
- **Минимальные воспроизведения** (`corpus/min/`, 10 файлов) — по одному на
  причину, а не на программу: `copy_let_bound`, `copy_tuple_bound`,
  `copy_struct_bound`, `divergent_free`, `arr_len_axiom`, `slice_bounds_goal`,
  `mid_bounds`, `unknown_callee_type`, `cap_in_stream_state`,
  `effect_without_cap`.
- **Таблица причин** (`corpus/CASES.md`) и исторический тест `corpus14`, который её
  фиксировал в том снимке: вердикт по каждой программе и каждому воспроизведению сравнивался
  с таблицей, а нечитаемая причина (воспроизведение вне таблицы) — падение.
- **Эрраты** с предложенной правкой спеки. Гипотеза «в §14.9 нет `&Cap`»
  подтверждена: добавление способности в параметры снимает `E3005`, а в
  `state(…)` — нет, потому что `effects::reachable_caps` собирает `state` из
  `Stmt::Let` тела вместо `decl.state` (D-21). После разбора §9 запись по
  §14.4 (E-01) **снята**: «`eff(net)` на уровне chor разряжается
  EPP-инъекцией», и `E3005` там встаёт на объявлении `chor fn`
  (`14.4:9:5`), а не на хелпере, — это дефект реализации D-22, связанный с
  отсутствием EPP (D-09). Действующих эррат две: E-02 (§14.9) и E-03 (§14.8).

### Главная находка

`let x = g(); x + x` отвергался как двойное потребление. Причина — не в
линейности: результат вызова типизировался **именем кале** (`x: g`), а не его
объявленным результатом. Тем же дефектом объяснялись `let (rc, st, db) = …`
(элемент кортежа получал тип кортежа), `Some(st)` (payload получал тип `Option`)
и `Result[u64, u64]`, читаемый дважды (`Copy`-вывод §4.2 для `Option`/`Result`/
`Either` в TCB отсутствовал). Исправлено (D-18); §14.1 и §14.10 проходят
целиком. Регрессии — `crates/lattice-cli/tests/linearity.rs`, 15 тестов: позитивы —
скаляр из вызова, кортеж `Copy`, структура `Copy`, `Result[Copy,Copy]`, кортеж
со `own`-компонентом, результат метода трейта, результат builtin (`mid`),
payload `Option` и `Either`, перезапись `Copy`-биндинга; негативы — `E3001`
дважды, `E3001` на компоненте `own`-кортежа, `E3003` при перезаписи живого
`own`, линейный `Result` с `own`, структура с `own`-полем. Не покрыт
сознательно: `mmio.read[u32]` — это D-21a (у builtin нет объявленной
сигнатуры), и `corpus/min/unknown_callee_type.lat` держит его как открытый.

### Чего этап не сделал

Открытые причины не «залечены»: `#len`/срез/`mid` (D-19), дивергентные ветви
(D-20), сигнатуры встроенных операций и `&Cap` в `state` (D-21). Следующие шаги
идут в этом порядке, потому что от них зависят §16-сьюты: 1–4 после D-18 уже
можно ставить, 8–10 требуют D-19, 31 требует загрузчика `lat.toml` (D-06).

## Этап 16 — манифест как единственный источник настроек (D-06 сузился)

### Задача

`lat.toml` парсился, но не читался: профиль, бюджет решателя, executor и
способности были фиксированными константами в коде, а `lat check lat.toml` — не
работал. Это делало §1.2 декоративным: манифест не мог повлиять ни на один
вердикт.

### Что сделано

Один загрузчик (`crates/lattice-cli/src/settings.rs`) для `check`, `build`,
`run` и `test`: поиск `lat.toml` вверх от аргумента (программа или сам
манифест), умолчания §1.2 без манифеста, диагностика `E1002/MANIFEST` на битом
файле вместо паники. Применение: `kind`/`role`/`profile` → `CrateShape` §8;
`[solver] budget_steps` → бюджет обязательства (§6.3, шаги, не время, поэтому
вердикт детерминирован); `[runtime]` → `lat run`, где `deterministic = true`
означает однонитевое расписание (§12.6); `[capabilities] allowed` → верхняя
граница `--caps` с `E8002` при превышении, а без `--caps` выдаётся ровно
разрешённое.

### Как это проверено

`crates/lattice-cli/tests/manifest.rs` — девять тестов, по одному на пункт
приёмки: поиск вверх (тот же исходник с манифестом проходит, без манифеста
отвергается `E7001`/`E7004`), `lat check lat.toml` компилирует `entry`,
умолчания без манифеста (профиль `strict`), `profile = "off"` — `E1002` от
парсера, CLI-переопределения нет (`--profile` — ошибка использования), бюджет
1 против 20 000 (`E4002` против «доказано», с побитово одинаковым выводом при
повторе), `[runtime]` доходит до `run` через `settings::resolve_run` (три unit-теста:
умолчание = разрешённое, `deterministic` влечёт `single`, отказ вне
разрешённого), `[capabilities] allowed` как граница `--caps` — **end-to-end**:
программа с `eff(sql)` и `run --caps net` отвергается `E8002` до исполнения
(на отказе не печатается результат), а `--caps sql` печатает `7`; битые
манифесты четырёх видов — диагностика, не паника. `run --json` из тестов убран
вместе с самим флагом.

### Чего этап не сделал

`lat.lock` не читается, `[dependencies]` не собираются, программа остаётся
одним файлом: «пакет» §1.2 всё ещё не собирается (D-06 сузился, а не закрылся).
`[arch] layers` не порождает проверок сверх `role`.

## Этап 17 — шесть мелких исправлений и один дефект, найденный по дороге

Пункт 5 (сьюты, §15.2) по договорённости отложен: сначала то, что делает
измерения пригодными для чтения.

1. **Номера PR сверены с git.** В отчёте PR #13 был назван `3ec65db`, а #14 —
   `9333e23`; на самом деле #13 — merge `4534551b52fcc4d7ae974ff1ef9af83aa56f89a5`,
   #14 — merge `9333e2361ca4c5acf3643989c48a57a9eef323a3` (squash `3ec65db`),
   #15 — merge `ff6cdd8c7331e7687843fe0ff286eece1f0fe225` (squash `14b955a`).
   Проверено `gh pr view 13/14/15 --json mergeCommit` и `git log origin/main`.
2. **D-22 разделён (см. `DEVIATIONS.md`).** `reachable_caps` стал обёрткой над
   `declared_reachable_caps` и добавляет `net` только при `decl.chor.is_some()`.
   §14.4 проходит `lat check`; `corpus/min/effect_without_cap.lat` по-прежнему
   `E3005`, то есть правило не ослаблено. Проекция в Core — D-09, открыт.
3. **Два счётчика причин** — в `corpus/CASES.md`: реализационные дефекты
   (6 причин, 7 строк) и нерешённые решения спеки (E-02, 1 строка). 14.9
   единственная программа в обоих списках, и остаётся там до принятия E-02.
4. **`run --json` убран.** Флаг, который никто не читает, делал «команда есть»
   похожим на соответствие; теперь `Args::validate` сверяет флаги с таблицей по
   командам, и `run --json` — ошибка использования (код 2). Настройки `run`
   считает `settings::resolve_run`, покрытый тремя unit-тестами, а граница
   `[capabilities] allowed` проверяется end-to-end: `eff(sql)` + `--caps net` →
   `E8002` **до** исполнения, и тест утверждает, что результат не напечатан.
5. **«Выбранные умолчания»** — `HELP`, `STATUS.md`, `REVIEW.md` и новая эррата
   E-04: §1.2 задаёт пример, но не норму, поэтому `executor = "multi"`,
   `deterministic = false`, `budget_steps = 20000` и
   `allowed = [stdio, env, clock]` — выбор реализации с предложенной правкой
   спеки.
6. **LoC в `STATUS.md`** — не «≈30 500», а измерение с командой: 41 019 строк в
   `crates/*/src`, из них 28 250 без внутрикрейтовых тестов.

### D-23: литерал в хвосте функции терялся

Писался end-to-end тест на `E8002`, и отказ было не отличить от успеха:
`pub fn seven() -> u64 { 7 }` «выполнялась» и печатала пустую строку. Причина не
в способностях: `value_list`, собиравший хвостовое выражение, любой не-`()`
литерал превращал в `vec![]`, потому что терминаторы несут только SSA-значения,
а материализация литерала в ghost-const осталась заглушкой (`let _ = l;`).
Следствие видно и в бэкенде: `define i64 @lat_seven()` с `ret void` внутри.

Исправление — одна ветка: литерал материализуется так же, как операнд
арифметики. Тесты `crates/lattice-cli/tests/returns.rs` (5): значение в VM для
хвостового литерала, для `return 9`, для литерала в ветви, пустота для `()`, и
`ret i64` в IR. Это тот случай, когда «программа отработала без ошибок» было
ложью, которую поймал тест на отказ.

### Исторические измерения этапа

- 478 тестов, 0 падений (`cargo test --workspace`);
- `lat audit-repo --root .` — 9 проверок, 0 падений;
- в том снимке `lat check corpus/spec/14.4_atomic_transfer.lat` был чист; корпус
  3/10 по `check` (build — 0/10, см. этап 21). Fixture удалён по no-legacy;
- `scripts/native-check.sh` — зелёный (IR, clang, VM ≡ LLVM на срезе).

## Этап 18 — инвентарь §15.2: контракт построчно, а не «команда есть»

Пункт 5 начат с инвентаря, потому что все следующие сьюты (31, 1–4, 11–13)
ссылаются на команды, и без таблицы «есть / частично / заглушка / нет» любая
формулировка вида «verify-bundle работает» остаётся непроверяемой.

`docs/cli-inventory.md` перечисляет **каждую** команду и **каждый** флаг §15.2
(15 команд, 34 флага) с наблюдаемым кодом возврата. Итог измерения: есть 2
команды (`check`, `view`), частично 6 (`run`, `build`, `test`, `audit-repo`,
`doc`, `format`), нет 7 (`init`, `verify-bundle`, `conformance`, `mcp`, `lsp`,
`replay`, `hash`); флагов есть 14, нет 20, заглушка одна — `test --suite N`
(отбор `#[test]` по позиции mod 32, а не семантические сьюты §16).

Отдельный параграф — обратные расхождения: `stats`, `mask`,
`audit-repo --root`, `--json` у `doc`/`format`/`audit-repo`,
`format --check/--write`, `help`, `version` есть у нас и отсутствуют в §15.2.
Их судьба (эррата или удаление) — решение, а не деталь реализации.

**Таблица проверяется.** `crates/lattice-cli/tests/cli_inventory.rs` (4 теста)
утверждает обе половины: отсутствующие команды и флаги дают код 2, а
присутствующие действительно доходят до команды — иначе «инвентарь» можно было
бы улучшить правкой прозы. `scripts/cli-inventory.sh` прогоняет тест и печатает
измеренные строки для человека.

По дороге закрыто ещё одно «принято и проигнорировано»: `check --triple` и
`format --surface` принимались и ничего не делали (cross-target `#[cfg]` не
вычисляется, `--surface` — единственный режим форматирования). Теперь оба
отвергаются кодом 2 и стоят в таблице как отсутствующие, пока не реализованы;
`--triple` у `build` остаётся рабочим.

## Этап 19 — сьют 31 (§16): грамматика и конфигурация, измеренные построчно

Второй шаг пункта 5 после инвентаря. Сьют 31 — это список из четырёх
элементов, поэтому получился каталог `corpus/suite31/` с фикстурой на каждый
пункт, таблица в `corpus/suite31/README.md` и три теста
(`crates/lattice-cli/tests/suite31.rs`), которые пинят вердикт *и* код
диагностики.

### Что было сломано и исправлено

1. **`#[cfg]`-выражения не парсились вообще.** `parse_attrs` узнавал атрибут
   через `at_kw("cfg")`, а `cfg` — не hard keyword (§2.2), поэтому ветка
   полного `CfgExpr` не выполнялась никогда: работал только «сахар» общей формы
   `#[cfg(a, b)]` через запятую. Теперь `cfg` узнаётся по написанию, парсится
   полная грамматика §3.1 (`!`, `&&`, `||`, скобки, левая ассоциативность), а
   запятая осталась сахаром конъюнкции. Проверки: `cfg_expr.lat` (с приоритетом
   и скобками) и четыре unit-теста вычисления, которые уже были.
2. **`§3.1 (a)` не проверялась.** Парсер принимал block-like выражение в позиции
   оператора без `;` — и значение молча выбрасывалось. Спека говорит: тип такого
   оператора обязан быть `()` или `!`. Парсер этого не видит (типов ещё нет),
   поэтому появился `Stmt::Value(Expr)` — отдельный узел для «block-like без
   `;`», — и проверка в lowering: `E2001/VALUE_STMT` с именем типа. Плюс
   `E1002` для прочих выражений без `;` (это уже было).
3. **`check --triple` не существовал**, поэтому cross-target `#[cfg]` нельзя было
   измерить: факты всегда были `linux`/`x86_64`. Теперь трипл разбирается в
   четыре нормативных факта (`TargetFacts::from_triple`, шесть unit-тестов),
   неизвестный трипл — ошибка использования (код 2), а `cfg_target.lat` и
   `cfg_dead_root.lat` дают **разные вердикты на одном файле** для linux и
   windows. Это же сняло строку «`check --triple` — нет» из инвентаря.
4. **Мультифайл не отказывал.** `mod helper;` (внешний файл) молча считался
   пустым модулем, а `[dependencies]` — пустым графом, и пакет «проверялся».
   Теперь оба случая отвергаются громко (`E1002/MODULE_FILE`, `E1002/MANIFEST`),
   в тексте — D-06; инлайн-`mod` продолжает работать, потому что это один файл.

### Два новых дефекта, найденных сьютом

- **D-25** — макрос в позиции выражения распознаётся, но не раскрывается
  (`E1003/UNEXPANDED`); раскрытие item-вызовов работает и проверено гигиеной.
- **D-26** — вызов необъявленной функции не диагностируется: `check` чист,
  `build` пишет вызов необъявленного символа, `run` падает `E5005`. Наивное
  исправление проверено экспериментом и отвергнуто: оно ломает 9 фикстур,
  потому что вызовами являются ещё конструкторы вариантов и структур; нужен
  проход разрешения имён. Дефект записан, а не замаскирован.

### Измерения этапа

- 486 тестов, 0 падений; `lat audit-repo` 9/0;
- сьют 31: 15 строк таблицы зелёные, 1 заблокирована (мультифайл, D-06) —
  и заблокирована отказом, а не молчанием;
- инвентарь §15.2 обновился сам: `check` из «частично» стал «есть»
  (15 флагов из 34), потому что `--triple` больше не «принят и проигнорирован».

## Этап 20 — сьюты 1–4: владение и типы на живых фикстурах

Третий шаг пункта 5. Сьют 1–4 состоит из четырёх пунктов, поэтому получилось
`corpus/suite1_4/` (9 фикстур), таблица в `corpus/suite1_4/README.md` и три
теста `--test suite1_4`.

### Что измерено

- **§14.1 swap без проверок границ**: чекер не порождает ни `icmp`, ни `br`, ни
  ловушки — это утверждение теста, а не прозы. Но IR, на котором проверка
  *отсутствует*, не верифицируется (см. D-28), поэтому заявка сужена до
  «проверка не порождается», без «и программа работает».
- **Негативы**: `E3001/DOUBLE_CONSUME` (двойное потребление),
  `E3003/LEAK` (перезапись живого биндинга), `E3001` на заимствование после
  потребления владельца (классифицировано как потребление, не `E3002` — это
  записано, а не замазано).
- **Матрица захвата**: `Fn` (перечитывающий захват, два вызова), `move` по
  значению, и обязательный `move` при мутации (`E2007/CAPTURE`).
- **`CaptureCert`**: пять подделок отвергаются — захват не упомянут; `move`
  заявлен как заимствование; перемещение из тела заявлено как заимствование;
  мутация заявлена как неизменяющий захват; не-`Send` захват в spawn-замыкании.

### Два новых дефекта

- **D-27** — неиспользованный `own`-биндинг (включая неиспользованный
  параметр) утечка, но не диагностируется: ловится только перезапись.
  Ряд написан так, чтобы упасть, когда это исправят.
- **D-28** — `lat build --target llvm` на §14.1 падает: эмитится один параметр
  вместо трёх (`own Arr`, `Fin`, `Fin`), а индексом служит указатель на массив.
  VM считает правильно, значит дефект в тракте Surface → LIR → LLVM. Причина
  сужена: `Nat`/`Fin` объявлены стираемыми, хотя §4.1 хранит их как `u64`;
  однако удаление их из списка подпись не изменило — замешана перенумерация.
  Поэтому запись с точным воспроизведением, а не «поправил, вроде лучше».

### Измерения этапа

- 490 тестов, 0 падений; `lat audit-repo` 9/0; `fmt` и `native-check.sh` зелёные;
- сьют 1–4: 7 строк зелёные, 1 отрицательная (D-27), 1 половинная (D-28);
- §16: 2 из 32 сьютов измерены (31 и 1–4).

## Этап 21 — D-28: стирание по вхождению, и какой слой терял параметр

Задание этапа: исправить D-28 **не** подкруткой перенумерации, а стиранием по
вхождению, и до этого показать тестом, на каком слое теряется параметр. Плюс три
мелких правки первым коммитом того же PR.

### Мелочи (первый коммит)

- **Инвентарь §15.2 был не разбиением**: 16 команд из 15, потому что категория
  «заглушка» из флагов добавлялась в сумму команд и считала `test` дважды.
  Теперь команды — разбиение 2 + 6 + 7 = 15, флаги — 14 + 1 + 19 = 34, а
  `build --target lbc` помечен как отсутствующее **значение**, не 35-й флаг.
  Суммы держит `tests/cli_inventory.rs::the_categories_are_a_partition`, включая
  сверку с прозой файла.
- **LoC подписан по имени**: 41 389 — все строки `crates/*/src` с
  внутрикрейтовыми тестами (сырая величина), 30 934 — сумма `lat audit-repo`,
  то есть метрика §6.1/§12.6 без тестов; разница названа тестами.
- **Корпус §14 — две колонки**: `check` 3 из 10, `build` **0 из 10**. «3/10» без
  слова *check* заявляло бы и бэкенд.
- **Сьют 31 переформулирован**: измерено cfg-вычисление по триплу,
  cross-codegen — нет (ни один тест не сравнивает код под другой трипл).

### Диагноз по слоям (до правки)

`corpus/d28/` — пять программ на матрицу {`Fin` как индекс, `Fin` только в
доказательстве, `const n` только в `Arr[T, n]`, `len()` константы, `Fin` в поле
структуры}. Каждая читается тремя слоями: Core (`view --human`), LIR
(`view --lir` — новый диагностический флаг, иначе среднего слоя не видно), LLVM
IR (`build --target llvm-ir`).

Результат: параметр терялся на слое **стирания**. Core всегда имел оба
параметра, LIR — один, перенумерация лишь исполняла уже принятое решение,
подставляя `0` вместо исчезнувшего операнда индекса. Причин оказалось четыре:

1. `is_erased_type` стирает `Fin`/`Nat` безусловно против §4.1/§11.1;
2. `Op::Read`/`Op::Write` брали индекс как `unwrap_or(0)` — молча;
3. тип элемента фабриковался как `Struct{size: 8}` (то есть `ptr` в IR);
4. `lower_index` брал элемент массива из `u8`-заглушки для получателя
   `own Arr[…]`/`&Arr[…]`, не смотря сквозь `Own`/`Borrow` — шаг 1 байт, `load i8`.

### Что сделано

- стирание по вхождению: параметр стираемого типа остаётся, если его значение
  используют **выживающие** инструкции (`Ghost`/`Assert`/`CapCheck`/`Send`/… не
  в счёт) и у типа есть runtime-представление (`Fin`/`Nat` → `u64`);
- `index_of` больше не подставляет `0`: отсутствующий индекс считается в
  `EraseReport::dropped_indices` (поле было объявлено и не заполнялось);
- `elem_lir_ty`: ключ примитива даёт машинный скаляр;
- `elem_of` в `lower_index`: элемент берётся сквозь `own`/`&`/срез.

Измерено: `fin_index.lat` → `define i64 @lat_at(ptr %v0, i64 %v1)` с
`mul i64 %v1, 8` и **зелёным** `--target llvm`; `fin_proof_only.lat` →
`define i64 @lat_head(ptr %v0)` (стирание осталось стиранием);
`swap.lat` → три параметра и правильные индексы, но модуль всё ещё невалиден.

### Что осталось и почему это не D-28

- **D-29** — `LirInstr::Call` не типизирован: каждый аргумент и результат `i64`,
  поэтому `arr.set` уезжает в `call i64 @lat_Arr__set(i64 %v0, …)` с `%v0: ptr`.
  Значит §14.1 всё ещё красный по `build`, и колонка `build` остаётся 0/10.
- **D-30** — `[const n: u64]` не подставляется в `Arr[T, n]` (`[u64; 0]`).
- **D-31** — обращение к полю структуры — вызов необъявленного символа, а
  параметр-структура стирается целиком.
- **D-32** — `len()` массива с константной длиной не сворачивается: читается
  «поле длины» по смещению 0 и загружается как `ptr`.

Все четыре воспроизводятся фикстурами `corpus/d28/`, а тест
`the_rows_outside_d28_are_still_red_and_named` падает, когда они исправятся, —
иначе «D-28 fixed» молча превратилось бы в «§14.1 собирается».

### Измерения этапа

- 494 теста, 0 падений; `lat audit-repo` 9/0; `fmt` чистый;
- §14: `check` 3 из 10, `build` 0 из 10 (14.1 теперь падает на D-29);
- §16: 2 из 32 сьютов измерены; сьют 31 — cfg-by-triple, cross-codegen нет.

---

## Conformance pass — 2026-12-25 (исторический снимок)

Нормативный источник: `docs/LATTICE_v3.0.6_SPEC.md` (§11.3/§11.4/§16), а не
прежние комментарии или описания PR.

- Исправлен exact binary-rational absolute comparison: wide exponent alignment
  больше не превращается в approximate `f64` fallback или неопределённый `None`.
  Добавлена regression на shift 126 бит.
- Fast matrix теперь содержит 36 ordered scalar reduction γ cases
  (`fadd`/`fmul`, f32/f64, `seq`/`tree`, lengths 2–4), с проверкой hypotheses
  §11.3 и exact reference. Four-input samples намеренно различают evaluation
  order. Native harness сохраняет structured `LirInstr::Reduce`; VM и LLVM
  lowerят его через общий `reduction_plan`, а C ABI передаёт до четырёх операндов.
- Strict matrix дополнена теми же ordered reduction cases с independent IEEE
  reference. Текущие host results: strict 13266/13266, fast 13728/13728,
  `native_checked == cases.len()`, `unchecked: []`, exit 0 при доступном clang.
- `cargo test --workspace --offline --all-targets --no-fail-fast`: 713 passed,
  0 failed, 53 harness; Clippy `-D warnings` and fmt pass. The earlier audit and
  `native-check.sh` pass is historical; this run does not recheck those gates.
  Native/export probe: `main` 20+22 → 42, missing arg → 2; static and
  shared C libraries called from C successfully. `--freestanding` remains red
  on this host because the clang wrapper rejects `none-none-eabi`.
- Source-level valued `par` now preserves lane order, single-lane unwrapping and
  unit-only statement discard. Disjoint-footprint and scalar-borrow regressions
  pass in VM and native code. The VM records a deterministic `Schedule` with the
  exact `par:N` payload hash; real one-record v3 traces replay for `par:1`/`par:2`,
  and a tampered payload is rejected (`tests/par.rs`, D-54).
- Internal multi-value tuple returns now use caller-owned result storage in LLVM
  and preserve every return as `Value::Agg` in the VM. Erased capability/unit
  components are removed without shifting surviving fields or returns in Core/LIR
  metadata, VM values and LLVM/native execution; `Fin`/`Nat` keep their runtime `u64` representation and
  unknown `variant` retains its opaque fallback. The owned-scalar tuple entry
  prints `20, 22`; ordinary pair and erased-component probes return `42` in VM and
  native. Exported multi-value C ABI remains explicitly rejected as
  `E5001/RAW_ESCAPE` (D-55). This is not a multi-value C ABI/sret implementation.
- Monoid `AxiomApp` retains exact goal/lemma law matching and rejects the
  arithmetic vacuum. `&mut T` is no longer `Copy`, and direct/method call arguments implicitly
  reborrow while ordinary `let` moves still reject a later use (D-56).
- Multi/replay library tests and the existing partial semantic suite tests pass;
  this is not a 33/33 §16 claim. TSan/ASan stress, byte-identical replay for
  suites 23–24, aarch64/bf16, source-level tensor/`par_map`/`par_reduce` lowering
  and source reduction monoid `AxiomApp` certificates remain open. `lat test
  --suite all` without a source file returned a usage error at that snapshot. The
  later dispatcher runs the 33 groups; current results and its boundary are in
  `STATUS.md`. `lat test --json`
  now emits the §15.2 suite object for success, test failures and compile rejections;
  this does not implement source-less semantic suite dispatch.
