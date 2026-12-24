# Инвентарь §15.2 — что `lat` умеет на самом деле

Таблица отвечает на один вопрос: **для каждой строки контракта §15.2 — есть,
частично, заглушка или нет**. Она нужна потому, что «команда существует» и
«команда соответствует» — разные утверждения, и до этого файла разница между
ними нигде не была выписана.

Все статусы получены прогоном, а не чтением кода: в столбце «Проверка» стоит
команда и наблюдаемый код возврата на коммите `d831187` (merge #16). Код 2 —
ошибка использования (команда или флаг не существует), 1 — отказ или
диагностика, 0 — успех. Полный прогон — `scripts/cli-inventory.sh`.

Обозначения: **есть** — реализовано и покрыто тестом; **частично** — реализовано
подмножество, остальное перечислено; **заглушка** — команда/флаг принимается, но
семантика §15.2 не реализована; **нет** — отвергается с кодом 2.

## Команды

| §15.2 | Статус | Чего не хватает | Проверка (`lat …`) |
|---|---|---|---|
| `init <dir> [--lib\|--bin]` | **нет** | всё: скелет пакета, `lat.toml`, `--lib`/`--bin` | `init /tmp/x` → 2, `unknown command `init`` |
| `check <file\|lat.toml> [--triple] [--json] [--first]` | **есть** | `--triple` (см. ниже): cross-target `#[cfg]` не вычисляется | `check corpus/spec/14.1_safe_swap.lat` → 0; `--json` → `[]` |
| `run <file\|.latb> [--entry] [--caps] [--fp-mode] [--trusted-pubkey] [--deterministic]` | **частично** | `.latb` как вход, `--fp-mode`, `--trusted-pubkey` | `run f.lat --entry main --caps sql` → 0; `run x.latb` → 1 `E1001/IO`; `run f.lat --fp-mode strict` → 2 |
| `verify-bundle <file.latb> [--trusted-pubkey]` | **нет** | всё; нет ни `.latb`-подписи, ни проверки сертификата коллаборатора | `verify-bundle x.latb` → 2 |
| `build <file\|lat.toml> --target <llvm\|llvm-ir\|lbc\|c-lib\|c-shared> [--triple] [--freestanding] [--emit-header] [--fp-mode] [--sign-key] -o` | **частично** | `--target lbc`, `--emit-header`, `--sign-key` (подпись артефакта) | `build f.lat --target llvm-ir -o o.ll` → 0; `--target lbc` → 2; `--emit-header` → 2; `--sign-key` → 2 |
| `test [<file\|lat.toml>] [--suite <1..32\|all>] [--caps]` | **частично** | `--suite N` — **заглушка** (отбор `#[test]` по позиции mod 32, не семантические сьюты §16); `--caps`; файл обязателен (в §15.2 — нет) | `test f.lat --suite 3` → 0, `no #[test] functions`; `test` без файла → 1 `E1001/USAGE`; `--caps sql` → 2 |
| `conformance --op-matrix all [--fp-mode]` | **нет** | всё; сьют 20 §16 заблокирован | `conformance --op-matrix all` → 2 |
| `audit-repo [--std-dir] [--runtime-dir]` | **частично** | оба флага; корень берётся из cwd (наше `--root` — расширение, см. ниже) | `audit-repo` → 0, `9 checks, 0 failed`; `--std-dir std/` → 2 |
| `doc <file\|std/> -o <dir>` | **частично** | каталог (`std/`) как аргумент; `-o` необязателен (без него — markdown в stdout) | `doc f.lat -o /tmp/d` → 0, `wrote …`; `doc stdlib/std` → 1 `E1001/IO` |
| `mcp [--mask] [--stats]` | **нет** | всё | `mcp` → 2 |
| `lsp` | **нет** | всё | `lsp` → 2 |
| `replay <file.lat> <file.latr> [--entry]` | **нет** | всё; `.latr` v3 читается библиотекой, но команды нет | `replay f.lat x.latr` → 2 |
| `format <file> [--surface\|--ssmf]` | **частично** | `--surface` (= текущий режим, но не объявлен), `--ssmf` | `format f.lat` → 0 (в stdout); `--surface` → 2; `--ssmf` → 2 |
| `view <file> [--human\|--skel]` | **есть** | — (плюс `--ssmf`, который §2.3 и обещает) | `view f.lat --human` → 0; `--skel` → 0; `--ssmf` → 0 |
| `hash <file>` / `--domain constants` / `--regression <prev>` | **нет** | всё; `#H` считается библиотекой, но не из CLI | `hash f.lat` → 2 |

Итог по командам: **есть 2** (`check`, `view`), **частично 6** (`run`, `build`,
`test`, `audit-repo`, `doc`, `format`), **нет 7** (`init`, `verify-bundle`,
`conformance`, `mcp`, `lsp`, `replay`, `hash`). Ни одна строка не «заглушка»
целиком; заглушка внутри — `test --suite N`.

## Флаги §15.2

В §15.2 упомянуты 34 флага. Разложены по трём состояниям; флаг, которого нет в
таблице «есть», отвергается кодом 2 и не игнорируется молча.

| Команда | Есть | Заглушка | Нет |
|---|---|---|---|
| `init` | — | — | `--lib`, `--bin` |
| `check` | `--json`, `--first` | — | `--triple` (cross-target `#[cfg]` не вычисляется) |
| `run` | `--entry`, `--caps`, `--deterministic` | — | `--fp-mode`, `--trusted-pubkey` |
| `verify-bundle` | — | — | `--trusted-pubkey` |
| `build` | `--target` (4 из 5 значений), `--triple`, `--freestanding`, `--fp-mode`, `-o` | — | `--target lbc`, `--emit-header`, `--sign-key` |
| `test` | — | `--suite` | `--caps` |
| `conformance` | — | — | `--op-matrix`, `--fp-mode` |
| `audit-repo` | — | — | `--std-dir`, `--runtime-dir` |
| `doc` | `-o` (необязателен) | — | — |
| `mcp` | — | — | `--mask`, `--stats` |
| `replay` | — | — | `--entry` |
| `format` | — | — | `--surface`, `--ssmf` |
| `view` | `--human`, `--skel` | — | — |
| `hash` | — | — | `--domain`, `--regression` |

Итог: **есть 14** (из них `test --suite` — заглушка, `-o` у `doc` —
необязателен), **нет 20**.

## Расхождения: что есть у нас, но не в §15.2

Это не «плюсы», а тоже расхождения — их надо либо внести в спеку, либо убрать:

| Поверхность | Почему существует | Что с ней делать |
|---|---|---|
| `stats`, `mask` | контракт §13 (`GET_MASK`, статистика программы) — §15.2 их не перечисляет | предложить правку §15.2 (эррата) или оставить как инструментальные команды с пометкой |
| `audit-repo --root <dir>` | сьют 30 гоняется из корня репозитория, а не из cwd | то же |
| `--json` у `doc`, `format`, `audit-repo` | §13 требует JSON-форму диагностики | то же |
| `format --check`, `--write` | без них `format` нельзя использовать в CI | то же |
| `help`, `version` | обычная гигиена CLI | то же |
| `run --json` | **был** и не читался ни одной строкой кода; удалён в #16 | — (закрыто) |

## Чем это измеряется

`scripts/cli-inventory.sh` прогоняет каждую команду и каждый флаг из таблиц и
сравнивает код возврата с ожидаемым; расхождение — падение скрипта. Это делает
инвентарь проверяемым: статус нельзя «улучшить» правкой текста.

Следующий шаг по §16 — сьют 31 (грамматика/конфиг), где из этого файла
востребованы ровно три вещи: решение §3.1 (a)–(c), soft keywords как имена и
`#[cfg]` по целям. `lat.lock`/мультифайловая сборка остаются заблокированными
остатком D-06 и в сьют 31 не входят.
