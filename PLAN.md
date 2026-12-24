# LATTICE v3.0.1 — план реализации

Реализация строго на Rust (workspace, 14 crates, без внешних зависимостей — TCB
обязан быть автономным, а offline-сборка это дополнительно гарантирует).
CI не используется: все проверки выполняются локально (`cargo test`, `cargo run -p
lattice-cli -- …`, `lat test --suite all`, `lat audit-repo`, `lat conformance`).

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

Этапы 1–7 выполнены в объёме, описанном в `STATUS.md`: реализация, инструменты
и трассируемость заявок есть; `stdlib/` (§12) и приёмочные сьюты §16 — нет,
это зафиксировано в `DEVIATIONS.md` (D-01, D-02). Числа (тесты, LoC) — снимок,
инвариант — команды из `STATUS.md` и `lat audit-repo`.

## Принципы

1. **Reject-only.** Любая непроверенная обязательность — `REJECT` с CEGSS-строкой, не warning.
2. **TCB мал и безопасен.** `lattice-core` — `#![forbid(unsafe_code)]`, без I/O, без внешних crate.
3. **Сертификаты, а не флаги.** Каждый `ProofCert` проверяется пошагово в TCB.
4. **Нет паник на внешнем входе.** Любая ошибка — структурированная диагностика.
5. **Никакого CI.** Все проверки — локальные команды, зафиксированные в `STATUS.md`.
