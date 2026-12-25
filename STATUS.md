# Состояние реализации LATTICE (спека v3.0.6)

## Актуально: v3.0.6 (ветка `arena/96a33477-lattice`)

Свежий снимок: 2026-12-25 (UTC), базовый коммит `9c105e96d204b8d3bb5653c0a9937c9f786c3753`;
работа находится в незакоммиченных правках текущего прохода. Workspace собирается
offline. В этом проходе добавлены наблюдаемые Core/LIR/LLVM/VM, replay/export и
executor регрессии, частичная поддержка path-зависимостей и root `[replace]`,
ordered scalar reduction и exact γ-bound sampling в conformance matrix. Отдельно
завершены valued `par`: порядок lane-результатов, single-lane unwrap, discard только
unit, непустой deterministic `Schedule` и replay с негативной проверкой; для внутренних
multi-return вызовов исправлен ABI, а точное сопоставление monoid law и предикаты
borrow проверены отрицательными тестами.

Свежие проверки: `cargo fmt --all -- --check` и `cargo clippy --workspace
--all-targets --offline -- -D warnings` — без ошибок и предупреждений;
`cargo test --workspace --offline --all-targets --no-fail-fast` — **729 passed,
0 failed в 53 harness**. `lat test --suite all` выполнил dispatcher и сообщил
**33/33**, но это не заменяет Required evidence из §16. `lat audit-repo --json`
вернул `passed:true` (10 проверок). `scripts/native-check.sh` прошёл IR, executable,
entry ABI и `VM == LLVM` с реальным clang. Strict matrix: **13266/13266
native-checked**; fast matrix: **13728/13728 native-checked**; обе `green`,
`unchecked: []`. Strict `/tmp/par-reduce.lat`: check `[]`, VM `202`, native exit
`202`. Fresh front-end checks: §14.10 и оба borrowed/generic `Arr::from_static`
probe вернули `[]`; generic probes выполнились со значениями `97` и `99`.

Это **не** доказательство полной conformance §11.4/§16: проверен только host
target, отсутствуют cross-target/bf16, TSan/ASan stress и другие Required evidence.
`lat build corpus/spec/14.10_sqlite_zero_unsafe_basis.lat` ещё не является зелёным:
foreign/opaque layout и неинстанцированный const-generic достигают LIR, поэтому
текущий verdict — `E5006/LIR_INVALID`; свежий
`lat check` этого fixture чист, как задекларировано в `corpus/CASES.md`. Hosted runtime
подключается для executable/shared library; static archive оставляет allocation ABI
внешнему caller, а freestanding object отклоняет allocation и не содержит hosted
`main` shim. Полного соответствия §16 не заявляется.

| Что | Сделано | Из | Где проверяется |
|---|---|---|---|
| Команды CLI (§15.2) | 3 полностью (`check`, `view`, `hash`), 13 частично (`init`, `run`, `verify-bundle`, `build`, `test`, `audit-repo`, `doc`, `format`, `mcp`, `lsp`, `mod`, `replay`, `conformance`), 0 отсутствуют | 16 | `tests/cli_inventory.rs`, `docs/cli-inventory.md` |
| Флаги CLI | 30 реализованы, source-less `test --suite` выполняет dispatcher, 3 принимаются без эффекта в измеряемой таблице | 34 | `tests/cli_inventory.rs`; полный whitelist — `lat --help --json` |
| Коды диагностик (§15.1) | 45 видит статический аудит; 13 в `NAMES_ONLY` | 58 | `lat audit-repo`, `diagnostic-reachability`; сканер исключает `lattice-cli` |
| Тесты | 729 тестов прошло, 0 падений; 53 тестовых harness, включая пример без тестов | — | `cargo test --workspace --offline --all-targets --no-fail-fast` |
| Аудит | 10 проверок, 0 падений | 10 | `lat audit-repo --json` |
| Константы формата (§2.4, §1.3.7) | 7 констант, совпадают с `docs/constants.md` | 7 | `lat hash --domain constants`, проверка `domain-constants` |
| Сьюты §16 | 33 по спеке; полностью не покрыта ни одна. Сьюта 33 (`lat mod`) частично: 22 теста в `tests/mod_pkg.rs` | 33 | `tests/` |

Что реализовано в этой версии: таксономия ошибок и константы; `lat.lock` и
манифест (обязательные `name`/`edition`, `E8004/LOCK_STALE` до компиляции);
`lat hash` (`#H` по функциям, `--regression`); `lat mcp` (JSON-RPC 2.0 по stdio:
`CHECK`, `GET_MASK`, `LIST_STDLIB`, `LIST_TRAITS`, `GET_SIGNATURE`, `GET_EXAMPLE`);
аудит `audit-repo` с проверкой констант.

**Что осталось** (детали и обоснования — `DEVIATIONS.md`, D-33 и далее):

1. `lat mod` (§1.3): реализованы 10 подкоманд (`init`, `add`, `tidy`, `upgrade`, `download`, `verify`, `graph`, `why`, `vendor`, `clean`), MVS, pseudo-версии, git-выборка, кэш, vendor и `E8004/HASH_MISMATCH` при переносе тега. Теперь частично работают path-требования и root `[replace]`: локальные пакеты хешируются и vendor-ятся, вложенные path-пути разрешаются относительно своего manifest, а замена на тот же удалённый модуль выбирает указанную версию; root replacement
поддерживает и path-требование Git-модуля; `upgrade` сохраняет path-зависимости; смена Git/path-источника при том же
version не ошибочно сообщается как перенос тега.
Не сделаны: `replace`, `dropreplace`, `release-check` (код 3), path-требования внутри Git-модулей без root replacement, импорт элементов пакета компилятором, чтение исходников из `vendor/` при сборке, `stdlib_tree`, сьюта 33 полностью. Решения и отступления — D-39.
2. `lat verify-bundle` (§11.4): шаг доверия реализован (D-38). Не сделано: шаг «caps ⊆ манифест» (команда не принимает манифест — решение по спецификации) и TCB-верификатор (`NoTcb`).
3. `lat replay` (§12.6, `.latr` v3): проверка трассы и детерминированный перезапуск с побайтным сравнением событий; `--entry` и типизированные `--arg` реализованы тем же разбором аргументов, что и у `run`. Трассы пишет только библиотека: `lat run` флага записи не имеет (§15.2). VM порождает `CapCheck` и deterministic `Schedule` для valued `par`; остальные события и source-level capability-вызовы ещё не покрыты. Позитивный replay и отклонение изменённой записи проверены. Отступление: длина не совпала → отказ. Тесты: `tests/replay.rs`, `tests/par.rs`, D-48/D-54.
4. `lat conformance --op-matrix all [--fp-mode] [--json]` (§11.4): текущая matrix содержит 13266 случая в `strict` и 13728 в `fast`; после правок оба прогона зелёные при доступном clang, все случаи проверены через LLVM. Fast выполняет 36 γ-сэмплов (`fadd`/`fmul`, f32/f64, `seq`/`tree`, lengths 2–4) с exact binary-rational reference и проверяет no-overflow/no-subnormal hypotheses; four-input samples намеренно различают sequential и tree evaluation. VM и LLVM lowerят structured `LirInstr::Reduce` через общий `reduction_plan`, а native C ABI принимает до четырёх операндов. Numeric scalar Core `Reduce` имеет structured erase path; aggregate/tensor и end-to-end source tensor lowering остаются открытыми, а source reduction functions ещё не несут моноидное side-condition `AxiomApp` certificate. Полная сьюта 20 всё ещё не закрыта: нет aarch64/bf16-матрицы. Тесты: `tests/conformance.rs`, D-49 и D-51.
5. `lat lsp` (§13) — частично реализован JSON-RPC/framing и базовые diagnostics; hover/completion и остальные LSP-возможности не анонсируются.
6. `lat mcp`: индекс покрывает только написанный `stdlib/`; `GET_EXAMPLE` возвращает ошибку, если `#[example]` нет (в репозитории таких программ пока нет, D-37).
7. `lat init` (§1.2): скелет пакета реализован; `--module` — у `lat mod init`.
8. Нормативные флаги без эффекта: `run --fp-mode/--trusted-pubkey` и `build --sign-key` (три пары в измеряемой таблице). `build --emit-header`, `test --caps`, `audit-repo --std-dir/--runtime-dir`, `format --surface/--ssmf`, `replay --entry` и `replay --arg` имеют эффекты; `view --core` печатает lowered Core. `--target lbc` — отдельное отсутствующее значение флага `--target` (exit 2). Подробности — `docs/cli-inventory.md`.
9. Статический аудит исключает весь `lattice-cli`. `E1006`, `E8005`, `E8006` остаются в `NAMES_ONLY` по этому правилу, хотя пакетный CLI выдаёт их; остальные: `E2004`, `E3004`, `E3009`, `E4001`, `E4003`, `E4006`, `E4007`, `E5001`, `E4008`, `E7013`. Это не полная метрика выдачи диагностик в рантайме.
10. **Языковые разделы v3.0.6 по коду не сверены полностью**: §3.3 (`TRAP_OP`), §12 (`format!`, `scope`, `for-in`), §14.10a/§14.11/§14.12, Appendix I-1…I-3. Сделано: сырые строки и `while` (§2, §3.3); `#[derive]` частично — `Clone`/`Eq`/`Ord`/`Default` (D-34); `Debug`/`Hash`/`Free`/`Serialize`/`Deserialize` отвергаются `E2008/DERIVE_NOT_IMPLEMENTED`; `format!`/`print!` проверяются (`FMT_SPEC`/`FMT_ARITY`/`SHADOW_BUILTIN`), раскрытие не сделано (`E1003/BUILTIN_UNLOWERED`, D-35). `?` на `Result`/`Option` исполняется; `impl From[E] for T` и конверсия через `?` реализованы (D-50); ограничения — прямой вызов `from` при нескольких реализациях и `Into`. Конструкторы вариантов и `match` по ним исполняются (D-36). Процент по языку неизвестен.
11. `lat build --target lbc` не принимается (§15.1, exit 2).
12. Версия крейта и MCP-сервера — 3.0.1, редакция спеки — 3.0.6. `lat version` печатает `lat 3.0.1`; `lat --version` сейчас возвращает exit 2 (`--version` разбирается как флаг со значением).
13. Source `par`, aggregate returns и multi-return ABI: `tests/par.rs` содержит 13 регрессий для valued/single/unit lanes, disjoint footprints, scalar borrows и implicit `&mut` reborrow, erased capability/unit components и projections, VM/LLVM/native results и replay. Внутренние tuple-return вызовы используют caller-owned result storage; VM сохраняет все returns как `Agg`. Export multi-value C ABI ещё не определён и отклоняется `E5001/RAW_ESCAPE`; `std::iter::par_map/par_reduce` и полные semantic suites 23–24 не реализованы (D-54…D-56).

**Граница conformance:** нормативный текст v3.0.6, включая §11.3/§11.4 и §16,
сохранён в `docs/LATTICE_v3.0.6_SPEC.md` (SHA-256
`29abb00fb0de19dcf30bfbbd6847fb081bb87bb945b3ca2c784969325d1acf11`). Полного
соответствия ему не заявляется. Native/export probe подтвердил `main` ABI,
static/shared C libraries и их вызов из C; freestanding object использует host
triple, если `--triple` не задаёт другой явно (`none-none-eabi` не поддерживается
installed clang wrapper). Source-level valued `par` исполняется
в CLI и проверяется в VM и LLVM, а его `Schedule` записывается в v3 trace; это не
dоказывает byte-identical replay для suites 23–24 или TSan/ASan stress. Semantic
§16 сьюты частично покрыты (`suite1_4`, `suite31`, `corpus14` и related tests);
source-less `lat test --suite all` теперь запускает dispatcher, но его 33/33 не
являются полным Required evidence §16. Загрузка пакетов компилятором, полный
lowering, `par_map/par_reduce`, export multi-value C ABI и все 33 сьюта остаются
отдельным follow-up scope. `lat test --json` выдаёт один suite object, но это не
реализует семантические сьюты §16. Arithmetic на `own u64` по-прежнему даёт
`E2001/TYPE_MISMATCH`; она не используется как доказательство disjoint-footprint
conformance.

Оценка: по измеримым признакам поверхность v3.0.6 реализована примерно на
35–50%; точный процент по языку (§3–§14) не посчитан.

---

## Исторический снимок: v3.0.1

Разделы ниже описывают состояние на v3.0.1 (490 тестов, 42/50 кодов, 30 934
LoC). Они сохранены как история и **не актуализированы**; текущие числа — в
разделе выше.


Этот файл — единственное место, где заявлены гарантии. Он отвечает на два
вопроса: **что работает** и **на каком основании** это утверждается. Там, где
основания нет, так и написано; список расхождений со спекой — в
[`DEVIATIONS.md`](DEVIATIONS.md), ход работ — в [`REVIEW.md`](REVIEW.md),
план — в [`PLAN.md`](PLAN.md).

Снимок ниже снят командой `lat audit-repo` и полным прогоном тестов; числа
могут меняться, поэтому проверяемая команда указана рядом с каждым.

## Что есть

14 crate'ов, без внешних зависимостей, всё собирается offline:

| Слой | Crate | Роль |
|---|---|---|
| Язык | `lattice-ast`, `lattice-parser` | Span/диагностики §15, токены §2, Surface AST §3, Core SSMF §5, `#H` §2.4, LL(1)-парсер §3.1 |
| TCB | `lattice-core`, `lattice-solver` | линейность/IFC, NbE, стоимость, проверка сертификатов §6.1; 8 тактик §6.2–§6.3 |
| Компилятор | `lattice-expand` | `#[cfg]`, макросы, видимость, трейты, захват замыканий, проверки §4, lowering в Core, policy §8 |
| Исполнение | `lattice-lir`, `lattice-runtime`, `lattice-exec`, `lattice-vm` | стирание §11.1, `.latr` v3, исполнители/таймеры/каналы, PCC `.latb` + интерпретатор |
| Бэкенды и анализ | `lattice-llvm`, `lattice-chor`, `lattice-diff` | LIR → LLVM IR §11.2; EPP и законы §9; VJP + Revolve §10 |
| Инструменты | `lattice-tool`, `lattice-cli` | контракт §13 (JSON, CEGSS, mask/stats/view/doc/format, `audit-repo`); бинарь `lat` §15.2 |
| Библиотека | `stdlib/core` (§12.1), `stdlib/std` (§12.2, чистые алгоритмы) | `Option`, `Result`, `Either`, `Ordering`, фундаментальные трейты, чистые числовые функции; `std` — `search`, `sort`, `numeric` с проверенной мерой `fold`; `stdx` — нет |

## Как проверить

```bash
cargo fmt --all -- --check          # форматирование
cargo build --workspace --all-targets   # 0 предупреждений
cargo test --workspace --all-targets # 490 тестов, 0 падений
cargo run -p lattice-cli --bin lat -- audit-repo --root .   # 9 проверок, 0 падений
.github/workflows/ci.yml           # то же самое на раннере GitHub: fmt, test, audit-repo, бэкенды
scripts/native-check.sh             # что умеет тулчейн хоста (IR, clang, VM ≡ LLVM)
scripts/test-in-container.sh        # то же самое, но в образе (podman/docker)
```

Гейт — CI (`.github/workflows/ci.yml`): один job, ~35–45 с, без тулчейн-экшена
и без кеша `target/` (для проекта без зависимостей они дороже, чем экономят;
измерения — в `REVIEW.md`, этап 12). На раннере есть настоящий `clang`, поэтому
нативные проверки там выполняются без локальных обходных путей.

Границы регионов теперь настоящие (D-15 исправлен на этапе 13): тело `if`
получает захваченные значения параметрами, точка слияния — параметр-φ, а ребро
цикла передаёт актуальное состояние. Поэтому `for`/`while` **исполняются** и
`lat build --target llvm` собирает ветвления и циклы: `phi` строится по реальным
ребрам, а структурная проверка IR понимает, что метка блока — не значение и что
обратное ребро цикла — законная ссылка вперёд. С этапа 14 операция знает свою ширину
(D-17): смешанные `u64`/`u32`/`i32` и вещественные операнды унифицируются
явными `Op::Cast`, литерал берёт тип контекста (§2), поэтому `fold`/`for` с
узкими параметрами и `a < 2.5` собираются нативно и считаются одинаково в VM и
в бэкенде.

Нормативный корпус §14 разобран отдельно (`corpus/CASES.md`): **harness готов,
корпус не зелёный**. Десять программ, у каждой корень; `lat check` принимает
**2 из 10** (§14.1 и §14.10, последний как check-pass без заявок про FFI),
а `lat build --target llvm` — **0 из 10**. У восьми красных строк: пять
реализационных причин — D-19a/b/c (модель `len`/среза/`mid`) и D-21a/b
(сигнатуры builtin; `&Cap` в `state`), пять уникальных строк; три пробела
фикстур (§14.4/5 — неизвестные хелперы, §14.8 — отсутствующая `&Cap`); решение
спеки — E-02 (§14.9): одна строка, которая стоит в обоих счётчиках, пока эррата
не принята. Закрыто по дороге: дефект фикстур (корни), D-18 (типизация
результата вызова), D-20 (дивергентность владения), D-22 (EPP-инъекция `net`
на уровне источника — `chor`-только), D-23 (литерал в хвосте функции терялся)
и D-26 (неизвестные вызовы). Действующих эррат три — E-02 (§14.9), E-03
(§14.8) и предлагаемая E-04 (§1.2, выбранные умолчания); E-01 (§14.4) снята
после проверки §9. Таблица проверяется тестом `cargo test -p lattice-cli --test
corpus14`, поэтому изменение вердикта на нормативной программе не может пройти
незаметно.

Манифест (§1.2) читается единым загрузчиком для `check`/`build`/`run`/`test`
(D-06 сузился): профиль, `kind`, `[solver] budget_steps`, `[runtime]` и
`[capabilities] allowed` применяются, `lat check lat.toml` компилирует `entry`,
без манифеста действуют **выбранные умолчания** (chosen defaults: профиль
`strict`, `executor = "multi"`, `deterministic = false`, `budget_steps = 20000`,
`allowed = [stdio, env, clock]`) — §1.2 их не нормирует, это предложенная
эррата E-04. Пакетной сборки (`lat.lock`,
`[dependencies]`) по-прежнему нет.

Сьюты §16 начаты с 31 (грамматика/конфиг) — это первая измеренная часть
матрицы: `corpus/suite31/` + `cargo test -p lattice-cli --test suite31`. Есть:
три точки решения §3.1 (a)–(c), все 18 soft keywords как имена, полное
`#[cfg]`-выражение с приоритетом `!` > `&&` > `||`, **cross-target `#[cfg]`**
через `check --triple` (linux/windows дают разные вердикты на одном файле),
`#[test]` запускается и падает. Честная граница: измерено **cfg-вычисление по
триплу**, **cross-codegen — нет** (сборка под другой трипл не проверяется
ни одним тестом). Заблокировано остатком D-06 (`lat.lock`, мультифайл) — и
заблокировано громко: `[dependencies]` и `mod x;` отвергаются с диагностикой,
называющей D-06. Открыто по сьюту: D-25 (макрос-выражение не раскрывается).
D-26 (вызов необъявленной функции) закрыт.
`corpus/suite31/README.md` — таблица со вердиктом на каждый пункт.

Сьюты 1–4 (владение и типы) измерены на живых фикстурах
(`corpus/suite1_4/`, тест `--test suite1_4`): двойное потребление `E3001`,
утечка при перезаписи и неиспользованный `own`-биндинг `E3003` (**D-27**),
четыре строки матрицы захвата замыканий (включая обязательный `move` при мутации)
и пять подделок `CaptureCert` — отвергаются. IR для индексного доступа не
компилировался — **D-28 исправлен** (стирание по вхождению: `Fin`/`Nat`,
использованные как индекс, остаются параметрами `u64`; слой, терявший параметр,
— стирание, это измерено тремя слоями в `corpus/d28/` и `--test d28_layers`),
но §14.1 всё ещё не собирается — уже из-за **D-29** (вызовы в LIR не
типизированы). Поэтому «0
runtime bounds checks» на §14.1 измерено наполовину: ни одной проверки не
порождается, но носитель доказательства не верифицируется; `build` — 0 из 10.

CLI (§15.2) измерен построчно в [`docs/cli-inventory.md`](docs/cli-inventory.md):
**есть 3** команды (`check`, `view`, `hash`), **частично 12** (`init`, `run`,
`verify-bundle`, `build`, `test`, `audit-repo`, `doc`, `format`, `mcp`, `mod`,
`replay`, `conformance`), **нет 1** (`lsp`); из 34 исходных флагов работают 26,
1 — заглушка (`test --suite`), 7 принимаются без эффекта. Таблица не текст, а тест: каждая
строка — утверждение в `crates/lattice-cli/tests/cli_inventory.rs`, поэтому
«команда есть» больше не выдаёт себя за «команда соответствует».

Нативные цели (§11.2) требуют `clang`/`ar`; их отсутствие — `E5005/BACKEND`, а не
тихий откат на VM. Тулчейн воспроизводим: `Containerfile` ставит
`clang`/`lld`/`llvm`, стадия `test` прогоняет весь набор при сборке образа, а
`scripts/native-check.sh` печатает по строке на каждую возможность. В среде без
пакетного менеджера `pip install --user ziglang` даёт clang-драйвер (`zig cc`),
и проверки проходят через него.

Снимок на момент написания:

- **490 тестов** в рабочем пространстве, 0 предупреждений сборки;
- `lat audit-repo`: **9 проверок, 0 падений**;
- LoC — две разные величины, и обе подписаны:
  - **41 389** — все строки Rust в `crates/*/src`
    (`find crates/*/src -name '*.rs' | xargs wc -l`), **включая**
    внутрикрейтовые `#[cfg(test)]`-модули; сырая величина, не бюджет;
  - **30 934** — сумма по крейтам из отчёта `lat audit-repo`, то есть метрика
    §12.6/§6.1 (**без тестов**); бюджеты считаются именно так:
    `lattice-core` 2746 / 4000, `lattice-runtime` 471 / 1200,
    `lattice-exec` 654 / 3000.
  Разница (10 455) — внутрикрейтовые тесты, а не «код» и не «бюджет»;
- ни одного `unsafe` в `crates/*/src`, все 14 crate'ов объявляют
  `#![forbid(unsafe_code)]`;
- ни одной внешней зависимости;
- ни одного флага-послабления (§15.2);
- **42 из 50** кодов §15 порождаются хотя бы одним модулем; 8 объявлены в
  `NAMES_ONLY` внутри аудита (см. ниже).

## Соответствие плану

| Этап | Содержание | Состояние |
|---|---|---|
| 1 | `lattice-ast`, `lattice-parser` | готово |
| 2 | `lattice-core`, `lattice-solver` | готово |
| 3 | `lattice-expand` (проверки, lowering, policy) | готово |
| 4 | `lattice-lir`, `lattice-runtime`, `lattice-exec`, `lattice-vm` | готово |
| 5 | `lattice-llvm`, `lattice-chor`, `lattice-diff` | готово |
| 6 | `lattice-tool`, `lattice-cli` (`lat`) | готово |
| 6 | `stdlib/core` (§12.1) — типы, трейты, чистые алгоритмы | частично: 4 файла, проверяются тестом `--test stdlib` |
| 6 | `stdlib/std` (§12.2) — `search`, `sort`, `numeric` | частично: 3 файла, каждый `fold` с проверенной мерой; остальное → D-01 |
| 6 | приёмочные сьюты §16 (33) | частично измерены сьюты 1–4 (`corpus/suite1_4/`), 31 (`corpus/suite31/`) и 33 (`tests/mod_pkg.rs`); полных 33/33 нет, остальные — D-02, сьют 20 не закрыт (матрица покрывает только подмножество; scalar γ sampling измерена, source tensor lowering — нет) |
| 7 | `STATUS.md`, `DEVIATIONS.md`, трассируемость заявок | готово (этот файл) |

## Заявки (§Appendix C) — честный статус

Спека заявляет статус каждой гарантии; ниже — что *в этой реализации* стоит за
заявкой. «В модели» означает: правило реализовано и проверяется сертификатом
внутри TCB, но не доказано о языке целиком.

| Заявка (§Appendix C) | Статус в реализации | Чем подтверждено |
|---|---|---|
| Линейность, separation-остатки, нет утечек/двойного использования | **в модели** | `lattice-core::linear_ifc`, `CaptureCert`/`VisibilityCert`; тесты сертификатов |
| IFC: нет прямого/непрямого потока `Secret` | **частично** | метки и правила §4.4 есть, проверка потока не порождает `E3004` → D-03 |
| Включение эффектов/способностей, звукность захвата | **в модели** | `EffectCert`, `CaptureCert`, `lattice-expand::effects/capture` |
| Верхние границы `#[cost]`, завершаемость fold/рекурсии | **в модели** | `lattice-core::cost`, `Iter_*`; границы тактик §6.3 |
| Свобода от дедлоков (только порядок блокировок) | **в модели, условно** | ранги `E3006`; каналы/CondVar исключены — как и в спеке |
| Детерминизм повтора | **THEOREM, условно** — как в §12.6 | виртуальные часы + seed + глобальная последовательность; тесты `runtime::replay`, `tests/replay.rs` |
| `VM ≡ LLVM` побитово (`strict`) | **частично измерено; глобально не заявлено** | 13266 случаев текущей матрицы сравниваются с LLVM через clang; не полный набор опкодов/целей/корпус, сьюта 20 не закрыта → D-05, D-11, D-49 |
| Границы `fast`-FP, точность AD | **частично** | VJP против центральной разности (§10 tolerance), `within_fast_tolerance`; 36 scalar reduction γ cases измерены, полный корпус §11.3 не покрыт |
| Бюджеты LoC; 0 гонок/утечек в стресс-сьютах | **бюджеты — да, стресс — нет** | `lat audit-repo`; TSan/ASan не запускались → D-02 |
| Вердикты policy §8 | **POLICY, как в спеке** | 12 кодов `E70xx`, детерминированные эвристики |
| Отсутствие багов в `unsafe` и внешних библиотеках | **NOT CLAIMED** | `unsafe` в проекте нет вовсе — это проверяется, а не заявляется |

## Диагностика §15

Таксономия полная (50 кодов в `ErrorCode`). Аудит проверяет не «объявлен ли
код», а **порождается ли он**: он читает таблицу из `lattice-ast/src/diag.rs`
и ищет места, где код действительно создаётся (`ErrorCode::X` или строка
`Reject`), исключая тесты, комментарии, сам таксономический файл и таблицу
соответствия в CLI.

Порождаются: **42 из 50** (`lat audit-repo`, `diagnostic-reachability`). Объявлены, но не порождаются (список `NAMES_ONLY` в
`lattice-tool/src/audit.rs`, проверяется в обе стороны):

| Код | Имя | Почему пока не порождается |
|---|---|---|
| `E2004` | EXHAUSTIVE | проверки исчерпываемости `match` нет |
| `E3004` | SECRET_LEAK | метки есть, поток-чек нет |
| `E3009` | CLEANUP | abortable-future'ов нет |
| `E4001` | CONTRACT | LSP-проверки трейтов нет |
| `E4003` | ASSERT | `assert` понижается, обязательство не выставляется |
| `E4006` | SEPARATION | split/merge регионов не реализованы |
| `E4007` | COST | проверка модели стоимости частичная |
| `E5001` | RAW_ESCAPE | `unsafe` запрещён самим языком (`forbid`) |

Список — обещание, а не оправдание: аудит падает, если код из списка начал
порождаться, и если порождаемый код в список попал. Так `STATUS.md` не может
разойтись с кодом незаметно.

## Чего в этом репозитории нет

Коротко (исторический снимок v3.0.1; подробности — `DEVIATIONS.md`): полного
`std`/`stdx` §12 и приёмочных сьют §16 нет; корпус §14 разобран и
классифицирован, но не проходит (D-19…D-21); `--target lbc` не эмитится;
FFI-биндинги не загружаются; хореография не генерирует Core; тензорный путь AD
узкий. В v3.0.6 `conformance`/`hash`/`mcp` уже существуют (степень реализации
указана выше); `lsp` остаётся не реализован. Локальные нативные проверки проходят
через installed clang wrapper; `conformance` сравнивает текущую матрицу с LLVM,
а `fast` с clang зелёный после γ-bound reduction sampling. Это не закрывает
полные semantic suites §16.
