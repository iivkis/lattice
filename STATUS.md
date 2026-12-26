# Состояние реализации LATTICE (спека v3.0.6)

## Текущий снимок — 2026-12-25 UTC

Ветка: `arena/be64848f-lattice`; базовый коммит:
`33fd4aedb2e508317f314d3e451fa68c223bffa4`. Нормативный источник —
[`docs/LATTICE_v3.0.6_SPEC.md`](docs/LATTICE_v3.0.6_SPEC.md), SHA-256
`29abb00fb0de19dcf30bfbbd6847fb081bb87bb945b3ca2c784969325d1acf11`.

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
| `cargo test --workspace --offline --all-targets --no-fail-fast` | **731 passed, 0 failed, 52 harness** |
| `lat test --suite all` | **33/33 dispatcher suites passed**; это dispatcher, а не полное Required evidence §16 |
| `lat audit-repo --root . --json` | **10 проверок, passed=true** |
| `lat conformance --op-matrix all --fp-mode strict --json` | **13266/13266**, `native_checked=13266`, `green` |
| `lat conformance --op-matrix all --fp-mode fast --json` | **13728/13728**, `native_checked=13728`, `green` |
| `scripts/native-check.sh` | IR, native executable, entry ABI, статический archive и VM == LLVM: **ok** |

Нативные проверки выполнены через установленный `clang`-driver (`zig cc`).
Полного соответствия §11.4/§16 не заявляется: проверен host target, а не
cross-target/bf16, TSan/ASan stress и весь обязательный корпус §16.

### CLI §15.2

| Что | Текущее состояние | Где проверяется |
|---|---|---|
| Команды | **3 полностью** (`check`, `view`, `hash`), **13 частично**, **0 отсутствуют**; всего 16 | `crates/lattice-cli/tests/cli_inventory.rs`, [`docs/cli-inventory.md`](docs/cli-inventory.md) |
| Измеренные пары команда+флаг | **31 present / 0 stub / 3 absent** из 34 | тот же тест; три absent — `run --fp-mode`, `run --trusted-pubkey`, `build --sign-key` (принимаются без эффекта) |
| Мета-флаги | `--help [--json]` и `--version`; это не команды §15.2 | unit-тесты CLI |
| Дополнительные инструменты | `stats` и `mask` — помощники §13 вне 16 команд; `--arg`, `--root`, `--quiet`, `format --check/--write` — явно задокументированные расширения | [`docs/cli-inventory.md`](docs/cli-inventory.md) |

`lat --version` печатает `lat 3.0.6`; старые команды `lat version` и `lat help`
больше не являются поддерживаемой поверхностью. `lat mod replace`,
`dropreplace` и `release-check` по-прежнему возвращают exit 3.

### Диагностики и аудит

`ErrorCode::ALL` содержит **58 кодов**. Статический `audit-repo` видит
**46 из 58**; **12** остаются в `NAMES_ONLY`:
`E1006`, `E2004`, `E3004`, `E3009`, `E4001`, `E4003`, `E4006`, `E4007`,
`E4008`, `E7013`, `E8005`, `E8006`. Сканер исключает `lattice-cli`, поэтому
этот список — не полная метрика выдачи диагностик во всём репозитории.

Аудит также проверяет LoC-бюджеты, запрет `unsafe`, отсутствие внешних
зависимостей и relaxation-флагов, константы формата и наличие corpus §14.

### Что реализовано

- 14 крейтов workspace без внешних зависимостей; offline-сборка и тесты.
- Surface/Core/LIR lowering, проверка ownership/IFC/effects/cost, сертификаты
  и solver-tactic pipeline.
- VM, replay v2/v3, PCC containers, LLVM IR и native executable/static/shared
  libraries; `main` получает фактические process arguments и возвращает result.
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
9. Языковые разделы v3.0.6 не сверены полностью: `TRAP_OP`, `scope`, `for-in`,
   §14.10a/§14.11/§14.12, Appendix I и часть §11.1 остаются открытыми.

Оценка поверхности — примерно **35–50%**, но точный процент по языку §3–§14
не посчитан. Числа выше являются снимком команды проверки, а не инвариантом
спецификации (D-14).
