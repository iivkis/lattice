# Состояние реализации LATTICE (спека v3.0.6)

## Текущий снимок — 2026-12-25 UTC

Ветка: `arena/be64848f-lattice`; измерения выполнены на коммите
`3438000b28ff861a6185d4042659eacc44ddea5b`
(`fix: trap undischarged checked arithmetic overflow`). Базовый коммит:
`33fd4aedb2e508317f314d3e451fa68c223bffa4`. Нормативный источник —
[`docs/LATTICE_v3.0.6_SPEC.md`](docs/LATTICE_v3.0.6_SPEC.md), SHA-256
`7f2f845694a711931169abdf6e58b682bb4653c848fdad78e05ef3fdeea0e9ee`
(2032 строки).

Это текущий статус, а не архивный журнал. Исторические этапы и предисправительные
доказательства сохранены в [`REVIEW.md`](REVIEW.md), [`REVIEW-FINDINGS.md`](REVIEW-FINDINGS.md)
и ранних записях [`DEVIATIONS.md`](DEVIATIONS.md); здесь они не дублируются как
актуальные утверждения.

### Измеренная проверка

В этой среде выполнены следующие проверки:

| Проверка | Результат |
|---|---|
| `cargo fmt --all -- --check` | чисто |
| `cargo clippy --workspace --offline --all-targets -- -D warnings` | без ошибок и предупреждений |
| `cargo test --workspace --offline --all-targets --no-fail-fast` | **781 passed, 0 failed, 53 harness** |
| `lat test --suite all` | **33/33 semantic suites passed, 0 failed**; это dispatcher, а не полное Required evidence §16 |
| `lat audit-repo --root . --json` | **10 проверок, passed=true**; **47/58** codes raised, **11** `NAMES_ONLY` |
| `lat conformance --op-matrix all --fp-mode strict --json` | **13266/13266**, `native_checked=13266`, `green` |
| `lat conformance --op-matrix all --fp-mode fast --json` | **13728/13728**, `native_checked=13728`, `green` |
| `scripts/native-check.sh` | IR, native executable, entry ABI, статический archive и VM == LLVM: **ok**; `llvm-as` absent (optional) |

Нативные проверки выполнены через установленный clang-совместимый driver
(в этом снимке `clang 18.1.6`, Zig bootstrap). `llvm-as` отсутствует; это
optional-проверка, текстовый IR проверяется in-process. Полного соответствия
§11.4/§16 не заявляется: проверен host target, а не cross-target/bf16,
TSan/ASan stress и весь обязательный корпус §16.

Отдельно измерена legacy matrix в [`corpus/CASES.md`](corpus/CASES.md):
**3/10 check-clean и 1/10 build-clean** для файлов `corpus/spec/`. Эти файлы
не являются дословными копиями текущих normative §14-блоков (D-61), а §14.11/
§14.12 не имеют файлов в этой matrix. Эти счётчики не являются conformance claim
ни для текущего spec, ни для §16; residual FFI bracket forms учтены отдельно в
D-62.

Для закоммиченного implementation HEAD `3438000` GitHub CI также зелёный:
push run `51868269312` и pull_request run `51868273960`. Эти runs не включают
последующие незакоммиченные правки документации.

### CLI §15.2

| Что | Текущее состояние | Где проверяется |
|---|---|---|
| Команды | **3 полностью** (`check`, `view`, `hash`), **13 частично**, **0 отсутствуют**; всего 16 | `crates/lattice-cli/tests/cli_inventory.rs`, [`docs/cli-inventory.md`](docs/cli-inventory.md) |
| Измеренные пары команда+флаг | **31 present / 0 stub / 3 absent** из 34 | тот же тест; три absent — `run --fp-mode`, `run --trusted-pubkey`, `build --sign-key` (принимаются без эффекта) |
| Мета-флаги | `--help [--json]` и `--version`; это не команды §15.2 | unit-тесты CLI |
| Дополнительные инструменты | `stats` и `mask` — помощники §13 вне 16 команд; `--arg`, `--root`, `--quiet`, `format --check/--write` — явно задокументированные расширения; `doc --json`/`format --json` влияют только на диагностики | [`docs/cli-inventory.md`](docs/cli-inventory.md) |

`lat --version` печатает `lat 3.0.6`; старые команды `lat version` и `lat help`
больше не являются поддерживаемой поверхностью. `lat mod replace`,
`dropreplace` и `release-check` по-прежнему возвращают exit 3.

### Диагностики и аудит

`ErrorCode::ALL` содержит **58 кодов**. Статический `audit-repo` видит
**47 из 58**; **11** остаются в `NAMES_ONLY`:
`E1006`, `E2004`, `E3004`, `E3009`, `E4001`, `E4006`, `E4007`,
`E4008`, `E7013`, `E8005`, `E8006`. `E4003` больше не входит в этот список.
Сканер исключает `lattice-cli`, поэтому этот список — не полная метрика выдачи
диагностик во всём репозитории.

Аудит также проверяет LoC-бюджеты, запрет `unsafe`, отсутствие внешних
зависимостей и relaxation-флагов, константы формата и наличие corpus §14.

### Что реализовано

- 14 крейтов workspace без внешних зависимостей; offline-сборка и тесты.
- Surface/Core/LIR lowering, проверка ownership/IFC/effects/cost, сертификаты
  и solver-tactic pipeline.
- VM, replay v2/v3, PCC containers, LLVM IR и native executable/static/shared
  libraries; для поддерживаемых entry-сигнатур `main` получает фактические
  process arguments и возвращает result.
- Checked operational arithmetic: undischarged overflow в `Add`/`Sub`/`Mul`/`Neg`
  сохраняется как explicit checked trap в VM и LLVM; discharged operations lower to
  plain operations. Contractual violations и solver-budget exhaustion
  остаются statically rejected. Trap marker входит в Core display и canonical/
  skeleton hashes (D-58).
- `lat check`, `build`, `run`, `test`, `view`, `hash`, `doc`, `format`, `mcp`,
  `lsp` (базовый JSON-RPC/diagnostics), `audit-repo` и частичные package,
  bundle, replay и conformance команды.
- `lat.lock`/manifest loader, local path requirements и root `[replace]` —
  частично; `#[derive]` — частично; `format!`/`print!` — validation без
  раскрытия; source `par` и внутренние multi-return ABI — частично.

### Открытые границы

Подробности и обоснования — в [`DEVIATIONS.md`](DEVIATIONS.md), особенно D-33
и далее:

1. Полное `std`/`stdx`, все `#[example]` и validation cost/eff §12.4 не сделаны.
2. Полные semantic suites §16 не покрыты; 33/33 dispatcher не заменяет их
   Required evidence. Открыты TSan/ASan stress, byte-identical replay для
   suites 23–24 и source-level tensor/`par_map`/`par_reduce` lowering.
3. `mod replace`, `dropreplace`, `release-check`, загрузка импортов из
   `vendor/`, полная MVS/git/lock/vendor semantika и сьюта 33 остаются
   неполными (D-39).
4. `verify-bundle` проверяет доверие по ключу, но не выполняет полный шаг
   «caps ⊆ манифест» и TCB-verifier (D-38).
5. `replay` не имеет CLI-флага записи трассы; не все VM-события покрыты (D-48).
6. `conformance` green на host не закрывает aarch64/bf16, source tensor
   lowering и моноидные `AxiomApp` certificate для source reduction functions
   (D-49/D-51).
7. `lsp` частичен: framing, initialize, full-sync и diagnostics есть;
   hover/completion и остальные LSP-возможности не анонсируются.
8. `build --target lbc` не эмитится; `run --fp-mode`,
   `run --trusted-pubkey` и `build --sign-key` принимаются без эффекта.
   `lat --version` печатает версию workspace, но ещё не заявляет обязательный
   уровень conformance L1/L2/L3.
9. Языковые разделы v3.0.6 не сверены полностью: quantified/implication
   contracts в legacy fixture §14.2 (D-60), расхождение legacy corpus fixtures
   с текущим normative §14 (D-61), residual angle-bracket FFI forms (D-62),
   `scope`, `for-in`, §14.10a/§14.11/§14.12, Appendix I и часть §11.1 остаются
   открытыми. `TRAP_OP` реализован для undischarged checked
   `Add`/`Sub`/`Mul`/`Neg`; `DivZero`, `Shift`, `Cast`, `Index` и `Alloc`
   остаются вне операционной audit coverage (D-58).
10. Native `main` result ABI по-прежнему принимает только void, bool и integer
    results. Поэтому legacy fixture §14.6 с `Result[f64, u32]` проходит `check`,
    но отклоняется native build с `E5005/ENTRY_ABI` (D-59); export multi-value
    C ABI также остаётся неполным (D-55).
11. CLI не запускает FFI header preflight: fresh probe с несуществующим header
    для legacy §14.10 всё ещё даёт `lat check --json` `[]` (D-08). Реальная
    header валидация и `E5003/HEADER_MISMATCH` не заявляются для этого path.

Оценка поверхности — примерно **35–50%**, но точный процент по языку §3–§14
не посчитан. Числа выше являются снимком команды проверки, а не инвариантом
спецификации (D-14).
