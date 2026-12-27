# AGENTS.md — Arena AI

Проверено в Arena (Linux x86_64 GNU). Пропускай блок для уже работающего
инструмента. `npm` и `python3` есть в окружении; `sudo` не нужен.

## Стадия языка и no-legacy

LATTICE находится в активной стадии разработки. Спецификация — текущий
`normative reference`, а не финальная реализация или обещание backward
compatibility. Она может содержать синтаксические и логические дефекты. При
расхождении кода и спецификации нужно исправлять реализацию и корпус, а не
сохранять старое поведение ради совместимости; основная философия `lattice` —
лаконичность, прагматичность, чистая архитектура, безопасность, категоричность
и удобство для конечного разработчика.

**No-legacy:** язык на стадии разработки, поэтому legacy-код мы смело
удаляем. Не оставляем старые синтаксические формы, API, fixtures и
compatibility-шимы «на всякий случай». При изменении спецификации устаревшие
реализации и corpus fixtures удаляются, а текущие normative examples и
регрессионные тесты обновляются. Не добавляем aliases, fallbacks или dual
support для старого поведения.

Это не разрешение ослаблять проверку доказательств, ownership, эффектов или
другие soundness-проверки, чтобы старый код продолжал проходить. Новые
примитивы и функционал реализуются только при корректной интеграции с
архитектурой `lattice`.

## context-mode MCP — обязательно

Для Arena AI установи и проверь пакеты (нужен Node ≥24.15.0):
```sh
npx -y -p node@24.15.0 -p context-mode@2.2.24 context-mode --version
```
Добавь в MCP-конфигурацию Arena AI stdio-сервер `context-mode`
с `cwd=/home/user/lattice` и командой:
```sh
npx -y -p node@24.15.0 -p context-mode@2.2.24 context-mode server --agent codex
```
Сделай MCP `initialize`/`tools/list`, затем обязательно проиндексируй проект:
```text
ctx_index({path:"/home/user/lattice"})
```
При разработке обязательно используй `ctx_search` для поиска по коду и
документации, а `ctx_execute`/`ctx_batch` — для больших выводов команд.
Если MCP недоступен в окружении (пакет не ставится, handshake не проходит),
работай без него: `rg`/`grep`/`sed` по репозиторию вместо `ctx_search`, обычный
вывод команд вместо `ctx_batch`. Отсутствие индекса — не повод останавливаться,
но и не повод ослаблять проверки: полный набор гейтов остаётся обязательным.

## Cargo, rustc, rustfmt и Clippy

```sh
prefix="$HOME/.local"; rust="$prefix/share/lattice-rust-1.99"
tmp=$(mktemp -d); mkdir -p "$rust" "$prefix/bin"
p=@toolchain-bin; t=1.99.0-x86_64-unknown-linux-gnu
npm pack --silent --pack-destination "$tmp" \
  "$p/rustc-$t@1.99.0" "$p/rust-std-$t@1.99.0-1" \
  "$p/cargo-$t@0.100.0" "$p/rustfmt-$t@1.10.0" "$p/clippy-$t@0.1.99"
for archive in "$tmp"/*.tgz; do tar -xzf "$archive" -C "$rust" --strip-components=2; done
chmod -R u+x "$rust/bin" "$rust/libexec" "$rust/lib/rustlib/x86_64-unknown-linux-gnu/bin"
for tool in cargo rustc rustdoc rustfmt cargo-fmt clippy-driver cargo-clippy; do
  ln -sfn "$rust/bin/$tool" "$prefix/bin/$tool"
done
rm -rf "$tmp"
export PATH="$prefix/bin:$PATH"
```

## clang

Измерение на 2026-12-26: системного `clang` в snapshot'е **нет** (`which clang`
пуст, `sudo` недоступен), поэтому драйвер ставится из PyPI и подкладывается в
`PATH`:

```sh
python3 -m pip install --user --break-system-packages ziglang   # 0.17.1
printf '#!/bin/sh\nexec "$HOME/.local/bin/python-zig" cc "$@"\n' > "$HOME/.local/bin/clang"
chmod +x "$HOME/.local/bin/clang"
export PATH="$HOME/.local/bin:$PATH"        # clang --version -> clang 22.1.8
```

`scripts/native-check.sh` принимает именно такой драйвер (`clang` или `zig cc`),
и `vm == llvm` на нём проходит. `llvm-as` в snapshot'е отсутствует — это
допустимо (optional: text IR проверяется in-process). Более раннее измерение
ниже относится к другому snapshot'у. Отдельной команды `zig` нет: пакет
`ziglang` ставит entry point `python-zig`. Не следует предполагать, что драйвер
предоставляет Zig 0.13.0: предыдущая установка `ziglang==0.13.0` — историческая
настройка, а не текущее измерение. При подготовке окружения фиксируй фактический
`clang --version` и доступность `llvm-as`; нативные проверки выполняются через
`scripts/native-check.sh`.

## Проверки и PR

Проверь: `cargo --version`, `rustc --version`, `clang --version`.
Внешних crates нет; из корня: `cargo fmt --all -- --check`,
`cargo clippy --workspace --offline --all-targets -- -D warnings`,
`cargo test --workspace --offline --all-targets`,
`cargo run -p lattice-cli --offline --bin lat -- audit-repo --root .`,
`cargo build -p lattice-cli --offline && scripts/native-check.sh`.

Полный набор гейтов — один запуск: `scripts/gates.sh` (печатает профиль по
шагам и падает, если упал любой). Он стоит ~96 с, и почти всё это —
`cargo test --workspace` (~55 с, каждый CLI-тест запускает процесс `lat`) и
`lat test --suite all` (~23 с); стоимость обязательств перестала быть
доминантой после D-68 (box-фрагмент вместо полного LP по всему контексту). Сьюты больше не дублируют работу: 33 набора
задают 67 проверок по 38 уникальным Cargo-target'ам, каждый target исполняется
один раз на пуле воркеров (`LAT_SUITE_JOBS`, по умолчанию — по числу ядер,
`1` возвращает строгий порядок). Второй тяжёлый шаг уже упирается в машину:
`--test-threads=1/2/4/8` на `--test derive` даёт 20.0/9.7/10.9/10.4 с, то есть
переподписка не помогает, а накладывать два тяжёлых шага друг на друга
бессмысленно — оба занимают все ядра.
Не запускай его после каждой правки: итерируй точечно, а полный прогон делай
один раз перед коммитом.

Точечные проверки (секунды), вместо полного прогона:

- `cargo test --offline -p <crate> --lib <фильтр>` — один модуль (например
  `-p lattice-vm --lib strbuf`);
- `cargo test --offline -p lattice-cli --test <файл>` — один файл тестов;
- `lat test --suite <1..33>` — один приёмочный сьют;
- `lat run prog.lat` и `lat build prog.lat --target llvm -o prog.bin` — одна
  программа в двух исполнителях;
- `bash scripts/gates.sh --quick` — дешёвое подмножество (~20 с): build, fmt,
  clippy, unit-тесты VM, `audit-repo`, `native-check.sh`.

Быстрое, что не входит в `--quick`: `lat conformance` (0.3 с на матрицу — его
можно гонять когда угодно), `cli-inventory` (5 с).

## Правила для новых изменений

Вектор языка и критерий приоритезации — [`docs/DIRECTION.md`](docs/DIRECTION.md).
Правила, которые из него следуют и проверяются на ревью:

- **Приоритет — закрытие классов ошибок, а не функциональность.** Дифференциальное
  исполнение (D-70), валидация бэкенда (D-71) и бюджет обязательств (D-72) стоят
  выше новых коллекций.
- **Новый примитив рантайма** обязан иметь фикстуру, где VM и native дают один
  ответ (`scripts/vecbuf.lat`-подобная строка в `native-check.sh` или тест с
  `native()`); без неё примитив не считается реализованным.
- **Новая операция бэкенда** обязана попасть в матрицу трансляционной валидации
  с граничными значениями (D-71), а не только в пример.
- **Новое обязательство** обязано выводиться локально; если нет — переделывается
  обязательство, а не бюджет (D-72).
- **Новое поверхностное средство** обязано быть симметричным существующим: есть
  `get`/`pop`/`remove` — нужна и iterate-форма `for x in coll` (§4.4).
- **Диагностика называет исправление**, а не только место; тесты проверяют
  семантику, а не строки IR (после D-69 два теста пришлось править из-за
  `icmp slt i64`).
- Числа в `STATUS.md`/`PLAN.md` берутся из прогона, а не из памяти:
  `cargo test --workspace --offline --all-targets -- --list | grep -c ': test$'`
  даёт число тестов, `grep -cE '^ *[0-9]+ tests?, '` — число целей.

Работай в текущей ветке; в `main` не пушь напрямую. Отправь ветку и, если PR
ещё нет, открой его: `git push -u origin "$(git branch --show-current)"` и
`gh pr create --base main --head "$(git branch --show-current)" --fill`.
Если запрошено слияние, дождись зелёного CI: `gh pr merge <номер> --merge`.
