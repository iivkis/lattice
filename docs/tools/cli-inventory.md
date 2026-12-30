# Инвентарь §15.2 — что `lat` умеет на самом деле

Таблица отвечает на один вопрос: **для каждой строки контракта §15.2 — есть,
частично, заглушка или нет**. Она нужна потому, что «команда существует» и
«команда соответствует» — разные утверждения, и до этого файла разница между
ними нигде не была выписана.

Статусы сверены с `main` на merge-коммите `47bca2e` (PR #37, 2026-12-27);
актуальная ветка и её коммит — в `STATUS.md`, состав команд и флагов с момента
первого измерения не менялся (изменилось одно расширение — `test --backend`,
оно в таблице ниже). В столбце
«Проверка» — команда и наблюдаемый код:
0 — успех, 1 — отказ/диагностика, 2 — ошибка использования, 3 — явное
«не реализовано» или непроверенная обязательная сторона. Полный прогон —
`scripts/cli-inventory.sh`; текущий whitelist — `lat --help --json`.

Обозначения: **есть** — реализовано; **частично** — реализовано подмножество,
остальное перечислено; **заглушка** — флаг принимается, но семантика §15.2
не реализована; **нет** — отсутствует реализация и флаг возвращает usage error.
Не реализованные normative флаги не сохраняются как accepted-without-effect.
Неподдерживаемые подкоманды `mod` возвращают 3, а неизвестные команды/флаги — 2.

## Команды

| §15.2 | Статус | Чего не хватает | Проверка (`lat …`) |
|---|---|---|---|
| `init <dir> [--lib\|--bin]` | **частично** | скелет пакета: `lat.toml` и `src/main.lat`, `--lib`/`--bin`; `--module` есть только у `lat mod init` | `init /tmp/x --bin` → 0; повторно → 1 `E1006/MODULE_EXISTS` |
| `mod <подкоманда>` (13 подкоманд, §1.3.10) | **частично** | все 13 подкоманд: `init`, `add`, `tidy`, `upgrade`, `download`, `verify`, `graph`, `why`, `vendor`, `clean`, `replace`, `dropreplace`, `release-check`; MVS, `lat.lock`, git-выборка, кэш, vendor и строгий `modules.txt`. Path-требования и root `[replace]` работают для локальных пакетов, вложенных путей, замены на тот же удалённый модуль и сохранения path при upgrade; path внутри Git-модуля без root replacement остаётся отклонённым явно. С 2026-12-26 компилятор **грузит** исходники импортированных модулей из кэша, `vendor/` и path-каталогов (§1.3.9, `pkg::load`), поэтому `h::f()` — настоящий вызов, а не имя; сьюта 33 частично (`tests/mod_pkg.rs` 24 + `tests/pkg_load.rs` 19, D-39); с 2026-12-29 граница пакета enforced — путь к не-`pub` элементу зависимости отвергается `E1004/NOT_VISIBLE`, остатки (граница `mod`, приватные поля) — D-103 | `mod add github.com/acme/httpie` → 0 при доступном зеркале; `run --mod=vendor lat.toml` → 0 из `vendor/` при пустом кэше |
| `check <file\|lat.toml> [--triple] [--json] [--first] [--mod]` | **есть** | — (`--triple` выбирает факты `#[cfg]`, см. сьюту 31; §7.2 header preflight для bind-блоков идёт при наличии C-фронтенда, `LAT_CLANG` выбирает его, ответ «нечем» — exit 3, D-08) | `check corpus/min/arr_len_axiom.lat` → 0; `--json` → `[]`; `--triple` меняет вердикт target-gated программы |
| `run <file\|.latb> [--entry] [--caps] [--deterministic] [--mod]` | **частично** | `.latb` — полноценный вход: конверт разбирается, payload — предвычисленный LIR, `lir_hash` держит линейный валидатор (`lattice_lir::payload::verify`), `caps ⊆ манифест` проверяется (`E8001`/`E8002`); исходниковая форма payload читается по-прежнему, чтобы старые артефакты не сломались (D-07 закрыта, D-95, D-96, `docs/design/EXECUTION.md` P2). `--fp-mode` и `--trusted-pubkey` для `run` по-прежнему отвергаются как usage error (§15.2) | `run f.lat --entry main --caps stdio` → 0; `run f.latb` → 0 и тот же ответ, что `run f.lat`; `run tampered.latb` → 1 `E8001/CORE_MISMATCH`; `run f.lat --fp-mode strict` → 2 |
| `verify-bundle <file.latb> [--trusted-pubkey]` | **есть** | — (с ключом — подпись, `E8001`; без ключа — полный TCB-шаг §11.4: сертификатный бандл пере-проверяется без Core (D-96) и маска `caps ⊆ манифест` сверяется с манифестом, разрешённым от пути бандла как у `run` (`E8002`); вне проекта действует дефолтный манифест, не разрешающий ничего) | `verify-bundle x.latb --trusted-pubkey <hex>` → 0 для подписанного; чужой ключ → 1 `E8001`; без ключа в проекте с разрешающим манифестом → 0 `Tcb`; маска вне манифеста → 1 `E8002` |
| `build <file\|lat.toml> --target <llvm\|llvm-ir\|lbc\|c-lib\|c-shared> [--triple] [--freestanding] [--emit-header] [--mod] -o` | **частично** | `--target lbc` пишет контейнер `.latb` (§11.4: три хеша, `caps`, payload `FORMAT_VERSION=3` + исходник; 4–6 мс против 20–21 мс у `llvm-ir`), `--sign-key` отвергается как usage error, а `--fp-mode` — retired-флаг (`E1002/RETIRED_FLAG`, exit 2): FP-контракт объявляется манифестом, `[quality] fp = \"strict\"\|\"fast\"` (D-84); внутренние multi-return вызовы используют caller-owned result storage, export multi-value C ABI отклоняется `E5001/RAW_ESCAPE`; `--emit-header` записывает C11-заголовок export table; `c-lib` собирается через `clang` + `ar` как статическая библиотека | `build f.lat --target llvm-ir -o o.ll` → 0; `--target lbc -o x.latb` → 0 и `run x.latb` даёт тот же ответ; `--sign-key abc` → 2; `--fp-mode fast` → 2 с `E1002/RETIRED_FLAG`; `--emit-header h.h` → 0 и создаёт `h.h` |
| `test [<file\|lat.toml>] [--suite <1..33\|all>] [--caps] [--json] [--mod] [--backend <vm\|native\|both>]` | **частично** | С исходным файлом `#[test(suite = N)]` назначает тест семантической сьюте §16, обычный `#[test]` остаётся в `all`; без файла `--suite all` последовательно запускает 33 semantic acceptance groups через их Cargo targets. `--caps` ограничивает grant через манифест для source mode; `--backend` выбирает исполнителей для source mode (`vm`, `native` или `both` — по умолчанию); `--json` emits one suite object with `suite`, `backend`, `passed`, `failed` and `failures[{code,span,message}]` | `test f.lat --suite 3` → 0; `test --suite all` → `33/33 semantic suites passed` в этом workspace; `--json` → one JSON object |
| `conformance --op-matrix all [--fp-mode strict\|fast] [--json]` | **частично** | Текущая matrix: 27510 случаев в `strict`, 28434 в `fast` (замер 2026-12-30, D-11 audit), 0 расхождений на host; оба режима `green` с clang, без clang → `unchecked`. Fast выполняет 72 ordered scalar reduction γ-сэмпла с exact rational reference; four-input samples различают `seq`/`tree`, а VM и LLVM используют общий `reduction_plan` для structured scalar `Reduce`. 0 — полный проверенный прогон, 3 — непроверенная обязательная сторона, 1 — расхождение/ошибка clang. Полная suite 20 не закрыта: нет aarch64 (bf16 закрыт на x86_64 с D-13), source-level tensor lowering и моноидных `AxiomApp` certificate для source reduction functions | `conformance --op-matrix all` → 0 с clang, 3 без него; `--fp-mode fast` → 0 с clang, 3 без него; `--op-matrix some` → 2 |
| `audit-repo [--std-dir] [--runtime-dir] [--json]` | **частично** | `--std-dir` и `--runtime-dir` добавляют проверки существования и читаемости указанных каталогов; корень — cwd, `--root` — расширение | `audit-repo` → 0; `--std-dir stdlib --runtime-dir crates/lattice-runtime` → 0 с дополнительными checks |
| `doc <file\|std/> -o <dir>` | **есть** | — (каталог: каждый `.lat` под деревом пишется в `<dir>/<отн. путь>.md` в сортированном порядке, первая сломанная программа останавливает прогон с её диагностикой; `-o` для каталога обязателен; для одного файла без `-o` — markdown в stdout; `--json`/`--first` — задокументированное расширение, влияет только на диагностики) | `doc stdlib/std -o /tmp/d` → 0, шесть `wrote …`; `doc f.lat -o /tmp/d` → 0; `doc <dir>` без `-o` → 2 |
| `mcp` / `mcp --mask <file\|surface>` / `mcp --stats <file>` | **частично** | JSON-RPC: `CHECK`, `GET_MASK`, `LIST_STDLIB`, `LIST_TRAITS`, `GET_SIGNATURE`, `GET_EXAMPLE`; индекс только по написанному `stdlib/`; `GET_EXAMPLE` возвращает ошибку, если `#[example]` нет. Valued one-shot формы: `mcp --mask surface`, `mcp --mask <file>` и `mcp --stats <file>` → JSON. Bare `--mask`, bare `--stats` и combined `--mask --stats` → exit 2; masks/statistics не являются LL(1) conflict table | `mcp --mask surface` → JSON; `mcp --stats <file>` → JSON; `tools/list` → 6 инструментов |
| `lsp` | **частично** | JSON-RPC framing, initialize, full-sync didOpen/didChange, publishDiagnostics, shutdown/exit; hover/completion и другие LSP-возможности не анонсируются | `lsp` → 0 на EOF; framed initialize/didOpen → diagnostics |
| `replay <file.lat> <file.latr> [--entry] [--arg]` | **частично** | `--entry` и типизированные `--arg` используют тот же разбор аргументов, что и `run`; framing/число/плотность записей проверяются для v2 и v3, записи и длина сравниваются до вердикта `E8003` для старой версии. Трассы можно писать через implementation-local `run --trace <path>`; VM записывает `CapCheck` и `Schedule` для valued `par`, но не все events покрыты. Позитивный one-record replay для `par:1`/`par:2`, отказ на изменённом payload и трёх-parный трейс (3 записи: повторная запись байт-в-байт та же, replay идентичен) проверены | `replay f.lat t.latr` → 0 для пустой трассы; `replay f.lat t.latr --arg 41` → 0 для entry с одним `u64`; без нужного аргумента → 2; v2 → 0 с `E8003`; мусор/расхождение → 1 `E8001`/`REPLAY` |
| `format <file> [--surface\|--ssmf]` | **частично** | surface — режим по умолчанию, `--ssmf` печатает Core; форматирование SSMF не редактирует исходник | `format f.lat --surface` → 0; `format f.lat --ssmf` → 0 |
| `view <file> [--human\|--skel\|--core\|--lir]` | **есть** | `--ssmf` перенесён в `format` и здесь отвергается; `--skel` показывает SSMF, `--core` — lowered Core с регионами, `--lir` — сигнатуры LIR | `view f.lat --human` → 0; `--skel` → 0; `--core` → 0 и region graph; `--ssmf` → 2 |
| `hash <file>` / `--domain constants` / `--regression <prev>` | **есть** | `#H` по функциям (§2.4), константы, проверка регрессии (exit 1) | `hash --domain bogus` → 2 |

**Команды — это разбиение, а не пересечение категорий.** 16 команд §15.2,
каждая ровно в одной категории:

| Категория | Сколько | Какие |
|---|---|---|
| есть | **5** | `check`, `view`, `hash`, `verify-bundle`, `doc` |
| частично | **11** | `init`, `run`, `build`, `test`, `audit-repo`, `format`, `mcp`, `lsp`, `mod`, `replay`, `conformance` |
| нет | **0** | — |
| **сумма** | **16** | = числу команд §15.2 |

«Заглушка» — категория *флага*, а не команды. `test` остаётся «частично»,
потому source mode и repository mode имеют разные входные данные и `--caps`
применяется к source mode. Семантический отбор и все 33 groups реализованы;
поэтому складывать «есть + частично + заглушка + нет» по командам нельзя;
партиция по флагам — в следующем разделе.

Проверяется тестом `crates/lattice-cli/tests/cli_inventory.rs`
(`the_categories_are_a_partition`): он держит полный список строк с категориями
и сверяет суммы с числами в этом файле, так что разошедшаяся арифметика падает.

## Флаги §15.2

В измеряемой таблице `tests/cli_inventory.rs` — **34** исходные пары
«команда + флаг»: **есть 30**, **заглушка 0**, **нет 4**;
сумма 34. Это не полный whitelist текущего CLI: дополнительные и отдельно
учитываемые флаги перечислены ниже; полный список — `lat --help --json`.

Четыре флага в столбце «Нет» не принимаются — ни как inert compatibility, ни
как настройка: `run --fp-mode/--trusted-pubkey`, `build --sign-key` и
`build --fp-mode` возвращают usage error (exit 2), а не 0 без эффекта. Последний
к тому же объясняет, куда переехала настройка (`[quality] fp`, D-84): retired-флаг
без подсказки оставил бы рабочий скрипт без пути вперёд. Это соответствует общей
формулировке help «a flag a command does not read is a usage error». `build --emit-header`,
`test --caps` и оба `--…-dir` флагов audit имеют проверяемые эффекты.
`format --surface` эквивалентен режиму по умолчанию; `format --ssmf` и
`replay --entry` реализованы.

Отдельно, не входя в эти 34: у `build --target` есть **значение** `lbc`, которое
пишет контейнер `.latb` (D-07); `doc -o` существует, но необязателен. Ни то, ни
другое не считается отдельным флагом.

| Команда | Есть | Заглушка | Нет (usage error) |
|---|---|---|---|
| `init` | `--lib`, `--bin` | — | — |
| `check` | `--json`, `--first`, `--triple` | — | — |
| `run` | `--entry`, `--caps`, `--deterministic` | — | `--fp-mode`, `--trusted-pubkey` |
| `verify-bundle` | `--trusted-pubkey` | — | — |
| `build` | `--target` (4 из 5 значений), `--triple`, `--freestanding`, `--emit-header`, `-o` | — | `--sign-key`, `--fp-mode` (retired, D-84) |
| `test` | `--suite`, `--caps` | — | — |
| `conformance` | `--op-matrix`, `--fp-mode` | — | — |
| `audit-repo` | `--std-dir`, `--runtime-dir` | — | — |
| `doc` | `-o` (необязателен) | — | — |
| `mcp` | `--mask`, `--stats` | — | — |
| `replay` | `--entry` | — | — |
| `format` | `--surface`, `--ssmf` | — | — |
| `view` | `--human`, `--skel` | — | — |
| `hash` | `--domain`, `--regression` | — | — |

| | Сколько |
|---|---|
| есть | **30** |
| заглушка | **0** |
| нет | **4** (`run --fp-mode`, `run --trusted-pubkey`, `build --sign-key`, `build --fp-mode`) |
| **сумма** | **34** |

## Дополнительные и отдельно учитываемые флаги

Это не часть 34 исходных пар выше. Полный текущий whitelist — `lat --help --json`;
его не следует смешивать с историческим измерением.

| Поверхность | Что делает сейчас |
|---|---|
| `stats`, `mask` | инструментальные команды §13; не входят в 16 команд §15.2 |
| `--help [--json]`, `--version` | мета-флаги §15.2, а не команды; `lat --version` печатает версию workspace (`3.0.6`), но уровень conformance L1/L2/L3 ещё не заявляется |
| `audit-repo --root <dir>` | расширение; позволяет выбрать корень репозитория |
| `--json` у `doc`, `format` | расширения; они влияют на формат диагностик, но не превращают успешный вывод `doc`/`format` в JSON; `--json` у `conformance`, `audit-repo`, `mod` и `test` также есть в текущем whitelist, но не входил в 34 пары; `test --json` печатает один suite object (§15.2) с полями `suite`, `backend`, `passed`, `failed`, `failures` и возвращает 0 только без failed tests |
| `--mod cache\|vendor` у `check`, `build`, `run`, `test`; `mod --offline` | принимаются текущим CLI; `--mod` проверяет lock/источники, `--offline` управляет пакетным fetch |
| `format --check`, `--write` | расширения; проверка/запись surface-формата |
| `format --types` | расширение 2026-12-29 (D-118, `docs/design/TYPES.md` §3 B/C): проверка нормальной формы типа — композитный тип, написанный в модуле больше одного раза, и тип длиннее бюджета 24 токена; атомарные формы (`&T`, `[T]`, `Arr`, `Vec`, `String`, `Fin`/`Nat`, handle-типы) не считаются. С `--write` повтор именуется (`pub type X = …;`), имя выводится из типа; алиас раскрывается до проверок (`lattice-expand/src/alias.rs`), поэтому SSMF после записи тот же — это проверяется до записи, и при расхождении файл не меняется. Неалиасибельны типы с `Self`/параметром типа. `--check` возвращает 1 только на то, что режим готов записать | `format f.lat --types --check` → 0 или 1 |
| `format --derived`, `--contracts` | расширения 2026-12-29 (D-118, `docs/design/TYPES.md` §3 D/E): семантические режимы — тело, равное терму `ensures ret == e`, заменяется на `derived;`; с 2026-12-30 `--contracts` удаляет части контракта, тривиальные по синтаксису (`requires true`, `p -> true`, `true && p` внутри клаузы, `inv true`, `inv(true)`), потому что их отсутствие уже значит `true`, и ничего не дописывает; `assert` не трогает (он в SSMF): работают с `--check`/`--write`; SSMF программы от них не меняется | `format f.lat --derived --contracts --check` → 0 или 1 |
| `format --sizes` | расширение 2026-12-30 (`docs/design/COST-AUTO.md` §5): числовые литералы приводятся к написанию с суффиксом масштаба, где суффикс обозначает то же значение (`1000` → `1K`, `1048576` → `1MiB`, `2500000.0` → `2.5M`); точность значения сохраняется — лексер масштабирует обратно до range-check'ов; литералы с тип-суффиксом и hex не трогаются; работает с `--check`/`--write` и в сочетании с семантическими режимами | `format f.lat --sizes --check` → 0 или 1 |
| `run --arg`, `replay --arg`, `build --quiet` | расширения для типизированных entry-аргументов и тихой сборки |
| `run --trace <path>` | implementation-local producer для `.latr`; записывает события выполненного run |
| `test --backend <vm\|jit\|native\|both\|all>` | расширение (D-70, D-100): какие исполнители запускают `#[test]`-функции файла. По умолчанию `all` — интерпретатор (`vm`), машинный код (`jit`, D-97) и `native`, вердикты сравниваются попарно, расхождение даёт `E5005/DIVERGENCE`; `both` — прежняя пара vm+native; `vm`/`jit`/`native` — явный выбор одного. Строка прохода называет исполнителей и покрытие машинного кода (`jit: 60000 steps` или `jit: no machine code`): тест без цикла в машинный код не заходит, и это сказано, а не засчитано как совпадение. Отсутствие C-компилятора при `all`/`both` — не провал, а `native: skipped` (в `--json` тогда `backend: vm+jit` или `vm`), при `native` — отказ. Неверное значение — exit 2. Проверяется в `crates/lattice-cli/tests/backend.rs` |
| `help`, `version` | старые команды не поддерживаются; используйте мета-флаги `--help` и `--version` |
| `view --core`, `--lir` | `--core` печатает lowered Core с регионами и операциями; `--lir` печатает сигнатуры LIR-функций |
| `run --json` | был, не читался; удалён в #16 |
| `view --ssmf` | перенесён в `format --ssmf`; `view --ssmf` возвращает 2 |

## Чем это измеряется

`scripts/cli-inventory.sh` запускает тест инвентаря и печатает отдельные команды.
`crates/lattice-cli/tests/cli_inventory.rs` проверяет разбиение, таблицу и поведение
флагов. Тест не превращает принятый, но неприменённый флаг в реализованный.

Сьюта 31 (грамматика/конфиг) измерена; файловые `mod foo;` реализованы (D-42),
а загрузка элементов внешних модулей и чтение исходников из `vendor/` остаются
открытыми (D-39). Path/replace имеют частичное покрытие в `tests/mod_pkg.rs`;
нормативный текст §11.3/§16 сохранён в `docs/spec/LATTICE_v3.0.6_SPEC.md`; полное
соответствие ему не заявляется. Полный список ограничений — в `STATUS.md`.
