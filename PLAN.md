# LATTICE v3.0.6 — план реализации

Реализация строго на Rust (workspace, 14 crates, без внешних зависимостей — TCB
обязан быть автономным, а offline-сборка это дополнительно гарантирует).
Полный прогон — в CI (`.github/workflows/ci.yml`: fmt, clippy, `cargo test
--workspace --all-targets` с `-D warnings`, `lat audit-repo`,
`scripts/native-check.sh`).
Для итерации достаточно собрать и протестировать изменённый крейт; перед
завершением изменения или чистки запускается полный workspace gate, указанный
выше и в `AGENTS.md`.

## Этапы

| Этап | Содержание | Артефакты | Ревью |
|---|---|---|---|
| 1 | Фундамент: workspace, `lattice-ast` (Span/SourceMap, токены, четырехзначная таксономия ошибок §15, Surface AST §3.1, Core SSMF AST §5, SHA-256 + каноническое кодирование §2.4/§5, `lat.toml`/`lat.lock` §1.2), `lattice-parser` (лексер §2, LL(1)-парсер §3.1, token-tree захват для макросов/syntax §3.4) | 2 crate + тесты | грамматика vs §3.1, коды ошибок vs §15.1, `#H`-константы vs §2.4 |
| 2 | TCB: `lattice-core` (`linear_ifc`, `nbe`, `cost`, `cert_check`; `#![forbid(unsafe_code)]`), `lattice-solver` (8 тактик, `ProofCert` каждого вида, детерминированные шаговые бюджеты §6.3) | 2 crate + тесты сертификатов | вакуумные доказательства, проверяемость сертификатов, бюджеты |
| 3 | `lattice-expand`: `#[cfg]`, макросы/`syntax` (sandbox, гигиена, глубина 64), видимость, разрешение трейтов/мономорфизация, захват замыканий (`CaptureCert`), проверка типов/владения/IFC/эффектов/стоимости, генерация обязательств, lowering в Core SSMF, policy-гейты §8 | crate + интеграционные тесты | Iron Gate: ни одного warning-пути, residual-равенства, E700x только POLICY |
| 4 | Исполнение: `lattice-lir` (стирание, `#[repr(C)]` layout, export-таблицы, stack promotion), `lattice-runtime` (`.latr` v3 recorder, бюджеты LoC), `lattice-exec` (single/multi executor, каналы, мьютексы с рангами, таймеры), `lattice-vm` (PCC `.latb`, интерпретатор Core) | 4 crate + тесты | VM≡спека по opcode-матрице, детерминизм replay |
| 5 | `lattice-llvm` (LIR→LLVM IR, вызов `opt`/`clang` при наличии, `E5005` без fallback), `lattice-chor` (EPP, locality/KoC/Escrow), `lattice-diff` (VJP + Revolve) | 3 crate + тесты | корректность проекций, VJP vs центральная разность |
| 6 | `lattice-tool` (stats/mask, doc, format, view, LSP/MCP JSON-контракт §13), `lattice-cli` (`lat` §15.2), `stdlib/` (`core`/`std`/`stdx` §12), §14 reference programs, приёмочные сьюты §16 | 2 crate + stdlib + suites | покрытие сьютов, `lat audit-repo` |
| 7 | Финальное ревью: полный локальный прогон, `STATUS.md`/`DEVIATIONS.md` с честными claim-статусами (Appendix C) | документация | трассируемость гарантий |

## Текущее состояние

Актуальные числа и список оставшегося — в `STATUS.md` и в `DEVIATIONS.md`,
D-33 и далее (снимок 2026-12-25 на коммите `3438000`). Кратко: CLI — 3 команды
полностью, 13 частично, 0 отсутствуют; статический аудит видит 47 из 58 кодов
и исключает `lattice-cli`; полный workspace-прогон — **781 тест в 53 целях**,
а dispatcher `lat test --suite all` сообщает 33/33 semantic suites, но это не
полное Required evidence §16. Checked arithmetic trap path для `Add`/`Sub`/`Mul`/
`Neg` завершён (D-58), но остальные operational obligations ещё не аудированы.
Следующие шаги по приоритету: оставшиеся подкоманды `lat mod` (§1.3), TCB для
`verify-bundle`, запись и остальные события `replay`, quantified/implication
contracts (D-60) и native entry result ABI (D-59), residual angle-bracket FFI
forms (D-62), cross-target/source-level conformance, полноценный `lsp`, затем
сверка языковых разделов §3–§14. Старые compatibility fixtures не восстанавливаются:
правило no-legacy из `AGENTS.md` обязательно.

## Принципы

1. **Reject-only.** Любая непроверенная обязательность — `REJECT` с CEGSS-строкой, не warning.
2. **TCB мал и безопасен.** `lattice-core` — `#![forbid(unsafe_code)]`, без I/O, без внешних crate.
3. **Сертификаты, а не флаги.** Каждый `ProofCert` проверяется пошагово в TCB.
4. **Нет паник на внешнем входе.** Любая ошибка — структурированная диагностика.
5. **Полный прогон — в CI.** Локально — только изменённый крейт; полный набор — в `ci.yml`.
