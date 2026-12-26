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
Без успешного handshake и индексирования работу не начинай.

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

В текущем snapshot (2026-12-25) `lat` находит clang-совместимый driver `clang`
на `PATH`; измеренная версия — **clang 18.1.6** (Zig bootstrap,
`98bc6bf4fc4009888d33941daf6b600d20a42a56`). Отдельная команда `zig` в этом
snapshot отсутствует. Не следует предполагать, что драйвер предоставляет
Zig 0.13.0: предыдущая установка `ziglang==0.13.0` — историческая настройка, а
не текущее измерение. При подготовке окружения фиксируй фактический
`clang --version` и доступность `llvm-as`; нативные проверки выполняются через
`scripts/native-check.sh`.

## Проверки и PR

Проверь: `cargo --version`, `rustc --version`, `clang --version`.
Внешних crates нет; из корня: `cargo fmt --all -- --check`,
`cargo clippy --workspace --offline --all-targets -- -D warnings`,
`cargo test --workspace --offline --all-targets`,
`cargo run -p lattice-cli --offline --bin lat -- audit-repo --root .`,
`cargo build -p lattice-cli --offline && scripts/native-check.sh`.

Работай в текущей ветке; в `main` не пушь напрямую. Отправь ветку и, если PR
ещё нет, открой его: `git push -u origin "$(git branch --show-current)"` и
`gh pr create --base main --head "$(git branch --show-current)" --fill`.
Если запрошено слияние, дождись зелёного CI: `gh pr merge <номер> --merge`.
