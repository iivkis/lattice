# Состояние реализации LATTICE (спека v3.0.6)

Снимок текущего дерева. Каждая строка таблицы ниже — гейт, который
перезапускается одной командой, и число из его вывода; датированные числа в
доказательствах по областям — снимки на том дереве, где их снимали (`D-14`).
История — `git log`, расхождения — [`DEVIATIONS.md`](DEVIATIONS.md), замеры —
[`docs/BENCH.md`](docs/BENCH.md).

Открытых расхождений со спекой — **57** записей (14 «не сделано», 36 «частично», 7 «осознанно»)
при 56 закрытых. Это покрытие функциональности, а не классы тихих ошибок
исполнителей: известных расхождений трёх исполнителей (интерпретатор, машинный
код, native) в дереве нет, и это утверждение проверяется, а не заявляется —
`scripts/cross-check.sh`, `scripts/tri-check.sh` и `lat test --backend all`
(по умолчанию). Границы этой проверки названы в D-100: ловушка native
сравнивается как сигнал (D-58), `fib`/`string`/`structure` машинного кода не
дают и печатаются как непокрытые, вход у гейта один на программу.

Три исполнителя сравниваются на двух уровнях, и они названы по-разному
(`docs/JIT.md` §7.2), потому что цена у них разная. **Доказательство формы** —
матрица по операциям: каждая из 13 целочисленных операций и каждый из 6
предикатов на решётке 13 × 13 операндов, в машинном коде против интерпретатора,
со сравнением текста ловушки и числа шагов
(`crates/lattice-vm/tests/op_semantics.rs`, 0.42 s). **Выборка** — прогон трёх
исполнителей на девяти бенчмарках, 1309 тестах и 14 161 кейсе конформанса: она
ловит соединения (рёбра, кадры, арена, границы `Vec`), которых матрица не
покрывает. Нативная нога держится на объявленном предположении, что LLVM верно
реализует свой IR. Первый же прогон матрицы нашёл расхождение, которого не
видел ни один гейт: `bool` терял вид на выходе из региона, `vm` печатал `0`,
`jit` — `false` (D-101, закрыто).

| Проверка | Результат |
|---|---|
| `cargo fmt --all -- --check` | **чисто**: rustfmt собирается из npm-архивов дистрибутива (`scripts/rust-toolchain.sh`), `scripts/fmt-check.sh` проходит по всем **202** `.rs` файлам |
| `cargo clippy --workspace --offline --all-targets -- -D warnings` | **чисто** (clippy 0.1.99 из того же тулчейна, `scripts/clippy-check.sh`) |
| `cargo test --workspace --offline --all-targets` | **1309 passed, 0 failed, 88 harness**; включая гейты документации: `tests/deviations.rs` сверяет индекс `DEVIATIONS.md` с заголовками записей, `tests/docs.rs` — резолвинг ссылок, отсутствие сирот и таблицу `docs/DIAGNOSTICS.md`, `tests/normative_examples.rs` — вердикты §14 против таблицы `corpus/CASES.md` |
| `lat test --suite all` | **33/33** semantic suites: 67 проверок по 38 уникальным Cargo-target'ам, каждый target исполняется один раз (`acceptance.rs::distinct_targets`) |
| `lat conformance --op-matrix all --fp-mode strict` | **14161/14161**, `native_checked = 14161` |
| `lat conformance --op-matrix all --fp-mode fast` | **14623/14623**, `native_checked = 14623` |
| `lat audit-repo` | **15 checks, 0 failed**: бюджеты LoC, запрет `unsafe` (одно объявленное исключение — `lattice-jit`, D-97), отсутствие внешних зависимостей и relaxation-флагов, константы формата (§2.4), `language-purity` (§0.1(5): четыре чистых крейта без слов потребителя), `corpus/min`, четыре проверки §12.4 |
| §12.4, библиотека (D-01.7) | у **18 из 23** функций есть `#[example]` (пять `std::search`/`std::sort` заблокированы `D-30` и названы в отчёте), **19** примеров проходят `lat check` **и исполняются** до документированного ответа, у всех **23** объявлены `eff` и три измерения `cost`, **18** утверждений выведены, **5** обёрток вокруг `__lat_derive_*` помечены «не выводится» с причиной |
| `scripts/native-check.sh` | **ok**, включая `vm == llvm` на строках, строковых буферах, `Vec`, `VecDeque`, `derived`-телах, `format!` и deque; `llvm-as` отсутствует (optional) |
| `scripts/cross-check.sh` | **ok**: `lat test scripts/cross.lat --backend both` — 3/3 согласны, `tests/backend.rs` — 15 |
| `cargo test -p lattice-vm --test op_semantics` | **2/2**: 11 операций × 169 пар операндов и 6 предикатов × 169 — машинный код против интерпретатора, равные значения, тексты ловушек и число шагов; `bit:Shl`/`bit:Shr` объявлены отказом эмиттера (`REFUSED`), а не совпадением |
| `scripts/tri-check.sh` (выборка) | **ok**: девять бенчмарков, три исполнителя (`LAT_JIT=0`, `LAT_JIT=1`, `lat build --target llvm`) — stdout и статус совпали побайтово; машинный код обязателен у `arith`/`vec`/`vecset`/`deque`/`call`/`dom`/`fib` (`60000`/`80000`/`440002`/`20000`/`100000`/`79602`/`76616` шагов; `fib` — с J5), `string`/`structure` напечатаны непокрытыми; программа с переполнением умирает одинаково у vm и jit и сигналом у native (D-100) |
| `scripts/cli-inventory.sh` | **ok**: `cli_inventory` 9/9, снятые флаги возвращают exit 2 |
| `scripts/gates.sh` (полный прогон) | **passed=12 failed=0** за **79–105 с** (два прогона 2026-12-29 на этой машине; на хосте с двумя ядрами было 96 с) |
| Бюджет времени (2026-12-29) | **300 с — потолок на любую операцию**, и это проверяется, а не обещается: `tests/time_budget.rs` (4) читает лимиты из `scripts/gates.sh` и `.github/workflows/ci.yml` и падает на любом, что больше 300 с; `gates.sh` отказывает шагу с `GATE_SLOW_TIMEOUT=600` (exit 2). Замерено: гейты **79–105 с** на этой машине (2026-12-29) и **96 с** на хосте с двумя ядрами, CI job **87 с**, самый долгий единичный прогон — холодный `cargo test --workspace --all-targets` — **151 с** (87 с `rustc` + 64 с исполнения) |

## Доказательства по областям

Здесь то, что не сводится к одной строке таблицы: чем измерено и что из этого
не следует.

- Нативный драйвер в этом снимке — clang-совместимый `zig cc` (`clang 22.1.8`).
  `llvm-as` отсутствует, это optional-проверка: текстовый IR проверяется
  in-process. Прогон host target не закрывает cross-target/`bf16`, TSan/ASan
  stress и весь обязательный корпус §16 (D-02, D-49).
- CI — `.github/workflows/ci.yml`: `fmt --check` → clippy (`-D warnings`) →
  `cargo test --workspace` → `lat audit-repo` → `scripts/native-check.sh`. На
  каждом PR job зелёный целиком, включая fmt и clippy: с
  `scripts/rust-toolchain.sh` (npm-архивы дистрибутива) обе ступени есть и в
  этой среде, поэтому «проверено» здесь означает локальный прогон, а CI
  подтверждает его на другой машине и другом компиляторе.
- Старый `corpus/spec/` fixture matrix удалён в рамках no-legacy. Текущий
  [`corpus/CASES.md`](corpus/CASES.md) описывает `corpus/min/` и другие
  регрессионные сьюты; нормативные §14-программы остаются в спецификации и
  извлекаются `normative_examples.rs`; residual FFI bracket forms — D-62.

### Дифференциальный запуск: `lat test --backend vm|native|both`

Два исполнителя — самый сильный оракул проекта, но согласие проверялось вручную
(`scripts/native-check.sh` с поддерживаемым списком фикстур). Теперь `lat test
<file>` исполняет каждый `#[test]` этого файла в **обоих** исполнителях по
умолчанию, а `--backend vm|native|both` выбирает один или оба явно. Программа собирается один раз в статический архив
(`--target c-lib`), на каждый тест пишется C-драйвер, вызывающий символ
`lat_<имя>` и возвращающий код 0/1; `bool`-тест объявляется `unsigned char`,
unit-тест — `void`, потому что ABI у них разный. Наблюдение — вердикт
исполнителя, поэтому trap тоже наблюдение: падение нативно и `false`/trap в VM
сравниваются как ответы.

Расхождение — `E5005/DIVERGENCE` и exit 1; предлагавшийся в DIRECTION
`E6001/DIVERGENCE` недоступен (блок `E6xxx` занят CHOR_*/DIFF_TARGET), поэтому
взято `E5005` с подкодом. Отсутствие C-компилятора или символа теста — не «ok», а
`native: skipped` / `not cross-checked`: заявка на сравнение, которого не было,
была бы ложью, поэтому итоговая строка и `--json` печатают фактическое множество
исполнителей (`backend vm`, а не `both`). `--backend native` при недоступном
нативном исполнении — отказ (`E5005/NATIVE`), а не тихий переход на VM; `--backend
--suite all` — usage error (exit 2).

Проверялось на настоящих расхождениях, и оба закрыты: программа D-67 (вид после
`free`) теперь отвергается на `lat check` (`crates/lattice-cli/tests/views.rs`), а
программа D-75 (`u64::MAX << 1u64`) теперь согласна — `ok overflowing_shift
(vm == native)`, потому что сдвиг заворачивает в обоих исполнителях. Поэтому
«какой исполнитель действительно работал» доказывается не расхождением, а
постоянной асимметрией: derived `Debug` есть только у VM (D-65), и
`each_backend_is_really_used` строит три разных ответа на `fmt::to_string` —
VM исполняет, native отказывается (`E5005`, «no runtime for this target»),
`both` называет несделанное сравнение. Сам вердикт `DIVERGED` закреплён
юнит-тестом на `both_verdict`. Гейт: `scripts/cross-check.sh` (3/3 на
`scripts/cross.lat` — арифметика, `String`, `Vec`), тесты
`crates/lattice-cli/tests/backend.rs` (15).

### CLI §15.2

| Что | Текущее состояние | Где проверяется |
|---|---|---|
| Команды | **3 полностью** (`check`, `view`, `hash`), **13 частично**, **0 отсутствуют**; всего 16 | `crates/lattice-cli/tests/cli_inventory.rs`, [`docs/cli-inventory.md`](docs/cli-inventory.md) |
| Измеренные пары команда+флаг | **30 present / 0 stub / 4 absent** из 34 | тот же тест; четыре absent — `run --fp-mode`, `run --trusted-pubkey`, `build --sign-key` и `build --fp-mode` (retired: настройка переехала в `[quality] fp`, D-84; usage error, exit 2) |
| Мета-флаги | `--help [--json]` и `--version`; это не команды §15.2 | unit-тесты CLI |
| Дополнительные инструменты | `stats` и `mask` — помощники §13 вне 16 команд; `--arg`, `--root`, `--quiet`, `format --check/--write` — явно задокументированные расширения; `doc --json`/`format --json` влияют только на диагностики | [`docs/cli-inventory.md`](docs/cli-inventory.md) |

`lat --version` печатает `lat 3.0.6`; старые команды `lat version` и `lat help`
больше не являются поддерживаемой поверхностью. `lat mod replace`,
`dropreplace` и `release-check` реализованы и отвечают 0 (измерено 2026-12-26;
прежняя редакция этой строки называла их заглушками с exit 3 — D-86).

### Диагностики и аудит

`ErrorCode::ALL` содержит **58 кодов**. Статический `audit-repo` видит
**48 из 58**; **10** остаются в `NAMES_ONLY`:
`E1006`, `E2004`, `E3004`, `E3009`, `E4006`, `E4007`,
`E4008`, `E7013`, `E8005`, `E8006`. `E4003` и `E4001` больше не входят в этот
список: `E4001` выдаётся подкодами `derived`-тел (`DERIVED_UNDEFINED`,
`DERIVED_AMBIGUOUS`, `DERIVED_BODY`), хотя правила trait LSP по-прежнему
относятся к тому же коду и ещё не написаны.
Сканер исключает `lattice-cli`, поэтому этот список — не полная метрика выдачи
диагностик во всём репозитории.

Аудит также проверяет LoC-бюджеты, запрет `unsafe`, отсутствие внешних
зависимостей и relaxation-флагов, константы формата и наличие `corpus/min`.

### §1.3: компилятор входит в зависимость

`lat mod` (13 подкоманд, §1.3.10) держит граф, кэш и `vendor/`; отдельно стоит то,
что было открыто дольше всего: **импорт перестал быть только проверкой**. С
2026-12-26 `use "github.com/acme/httpie/client" as c;` разрешается по самому
длинному префиксу модуля в build list, пакет (каталог) разбирается и
привязывается к программе как `mod c { … }`, поэтому `c::call()` — настоящий
вызов, одинаково видимый интерпретатору, машинному коду и native-ноге
(`crates/lattice-cli/tests/pkg_load.rs`, 19 тестов; `docs/BENCH.md` §2.30,
`DEVIATIONS.md` D-39).

Измерено (`docs/BENCH.md` §2.30, release, минимум из 7): `lat check` пустой
программы — 4.8 мс; 300 функций в самой программе — 35.2 мс; те же 300 функций в
зависимости — 35.1 мс. То есть привязка стоит разбор плюс splice, а не второй
проход: цена зависимости — цена её функций. 3000 функций через загрузчик — 363.8 мс
(это цена проверки 3000 функций, что видно по равенству выше).

**Граница доверия проверяется** (2026-12-29, `lattice-expand/src/visibility.rs`):
поверхность зависимости — ровно её `pub`-элементы, и путь извне пакета, который
заканчивается на `pub(crate)`, `pub(mod)` или приватный элемент, отвергается с
`E1004/NOT_VISIBLE` — в теле, в сигнатуре, в типе поля, варианта или алиаса.
Код внутри пакета проверкой не задевается: `pub(crate)`-элемент, вызванный из
соседнего `mod` зависимости, работает. Пять тестов в `pkg_load.rs` держат обе
стороны; снятие проверки роняет их.

Названные остатки — `DEVIATIONS.md` D-39 (замыкание импортов в `download`/`vendor`,
контент-импорт как пакет корня модуля, spans, загрузка только в
`check`/`build`/`run`/`test`) и **D-103**: граница `mod` внутри одной программы и
приватные поля не проверяются (для `mod` нужна идентичность крейта, для полей —
типы получателей); оба случая закреплены тестами, которые упадут в день закрытия.

### Гигиена кода (`docs/DIRECTION.md` §10)

Только то, что держится проверкой; хвосты с датой замера — в D-89.

- подкоды §15 — один реестр `lattice_ast::subcodes::ALL`, `with_subcode`
  проверяет членство, `tests/subcodes.rs` сверяет дерево в обе стороны;
- «где scratch» — один ответ `lattice_tool::scratch::base` (`LAT_SCRATCH`
  переопределяет): в `lattice-cli/tests` ни одного `std::env::temp_dir` не
  осталось;
- `expand/src/lower.rs` — **21524** строки в одном файле при 107 187 строках
  `src/`, то есть по-прежнему вне §10.1 (файл за один контекст); распиловка —
  отдельная работа, а не побочный эффект правки;
- хвосты D-89 на 2026-12-29: `_ => {}` — 93 места, `unwrap_or_default()` — 111,
  глагол-подсказка в окне сообщения — у 55 из 277 мест (замер 2026-12-26; мест
  `Diagnostic::new` на 2026-12-29 — 311, эвристика не перезамерялась).

## Что реализовано

- 15 крейтов workspace без внешних зависимостей; offline-сборка и тесты.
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
  частично; загрузка исходников импортированных модулей из кэша, `vendor/` и
  path-каталогов (§1.3.9) — есть, с названными остатками D-39; `#[derive]` —
  частично; `format!`/`print!` раскрываются в `own
  String` и одну запись (D-35), но float-дырки и `Display` пользовательских
  типов отвергаются; source `par` и внутренние multi-return ABI — частично.

### Открытые границы

Подробности и обоснования — в [`DEVIATIONS.md`](DEVIATIONS.md), особенно D-33
и далее:

1. `stdx` (§12.1 слой 2) не начат, карты и множества, итераторы и `std::io`
   отсутствуют (D-01.3/D-01.5/D-01.6). `#[example]` есть у всех вызываемых
   функций (18 из 23), и 19 программ исполняются; `cost`/`eff` выведены там, где
   граница выводится — поинструкционная часть модели и пять обёрток вокруг
   `__lat_derive_*` остаются (D-01.7).
2. Полные semantic suites §16 не покрыты; 33/33 dispatcher не заменяет их
   Required evidence. Открыты TSan/ASan stress, byte-identical replay для
   suites 23–24 и source-level tensor/`par_map`/`par_reduce` lowering.
3. Импорты из кэша и `vendor/` грузятся (2026-12-26, `pkg::load`), но полная
   семантика §1.3 и сьюта 33 остаются неполными (D-39: замыкание импортов в
   `download`/`vendor`, контент-импорт как пакет корня модуля, spans, загрузка
   только в `check`/`build`/`run`/`test`); `pub` на границе **пакета**
   проверяется, на границе `mod` и для полей — нет (D-103). Подкоманды `mod` — все 13 — рабочий путь имеют, включая
   `replace`, `dropreplace`, `release-check` (D-86).
4. `verify-bundle` проверяет доверие по ключу, но не выполняет полный шаг
   «caps ⊆ манифест» и TCB-verifier (D-38).
5. `replay` остаётся частичным: implementation-local `run --trace` пишет
   фактические VM-события, но не все события покрыты, а byte-identical semantic
   replay для suites 23–24 не завершён (D-48/D-54).
6. `conformance` green на host не закрывает aarch64/bf16, source tensor
   lowering и моноидные `AxiomApp` certificate для source reduction functions
   (D-49). D-51 закрыт для host Core/LIR/VM/LLVM, но не для cross-target или
   полной §16 conformance.
7. `lsp` частичен: framing, initialize, full-sync и diagnostics есть;
   hover/completion и остальные LSP-возможности не анонсируются.
8. `build --target lbc` пишет контейнер `.latb`, а `lat run x.latb` его
   исполняет: payload — предвычисленный LIR, проверяемый линейным валидатором
   (`canonical_hash`, `lir_hash`, `caps ⊆ манифест`; D-07 закрыт, D-95/D-96),
   поэтому понижение на старте не повторяется: 2.8–15.5 мс вместо 302.8 мс
   фронтенда (`docs/BENCH.md` §2.17). Открыто другое — payload не доказывается
   как результат стирания объявленной Core-программы, это сделка D-96;
   `run --fp-mode`,
   `run --trusted-pubkey` и `build --sign-key` отвергаются с usage error
   (exit 2), а не принимаются без эффекта; `build --fp-mode` удалён, настройка
   объявляется в манифесте — `[quality] fp = "strict"|"fast"` (D-84). `lat --version` печатает версию
   workspace, но ещё не заявляет обязательный уровень conformance L1/L2/L3.
9. Языковые разделы v3.0.6 не сверены полностью: bounded quantified/implication
   contract support (D-60; normative §14.2 имеет positive/negative regression)
   и исполнимость производных impl'ов вне VM (D-34/D-65) остаются
   ограничениями. `format!`/`print!` раскрываются (D-35), но float-дырки,
   `Display` пользовательских типов и синтез стоимости — нет. Аудит скобок
   D-62 закрыт для текущих примеров: парсер отвергает старую угловую форму FFI.
   `scope`, `for-in`,
   §14.10a/§14.11/§14.12, Appendix I и часть §11.1 остаются открытыми.
   `TRAP_OP` реализован для undischarged checked
   `Add`/`Sub`/`Mul`/`Neg`; `DivZero`, `Cast`, `Index` и `Alloc` остаются вне
   операционной coverage (D-58). Величина сдвига отвергается на компиляции
   (D-77) — строгое подмножество ловушки, но не её форма.
10. Native `main -> Result` и export multi-value C ABI реализованы для host
    scalar/C-struct/array result fields (D-55/D-59). Single-array export,
    16-bit float C ABI и cross-target layouts не закрыты.
11. FFI header preflight работает (D-08, §7.2): `E5003/HEADER_MISMATCH`
    наблюдается и закреплён тестом. Не заявляются: путь поиска заголовков
    (`-I` в §7.2/§15.2 не объявлен — такой bind получает exit 3, D-24),
    `dlopen`-обвязка и сверка §14.10 с настоящим `sqlite3.h` (§16, D-02).
12. §7.1 (низкий уровень) не реализован, но больше **не принимается молча**
    (D-87 закрыт, D-88 открыт): `unsafe`-форма, `unsafe fn` и `expose_raw()`/
    `split`/`merge`/`rebuild`/`vec_load`/`vec_store` дают
    `E5001/RAW_ESCAPE`. Замер: тот же `xs.expose_raw()` → exit 1, диагностика
    на месте вызова; ghost-ветка удалена. `Ptr`/`Region`/`Mmio` остаются
    именами типов (`stdlib/core/fmt.lat` объявляет `buffer: Ptr`), а `lat mask`
    перечисляет `raw`/`mem`/`atomic` в `absent` — это правда, пока D-88 не
    закрыт работой, а не заглушкой.

Оценка поверхности — примерно **35–50%**, но точный процент по языку §3–§14
не посчитан. Числа выше являются снимком команды проверки, а не инвариантом
спецификации (D-14).
