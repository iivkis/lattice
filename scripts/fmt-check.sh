#!/usr/bin/env bash
# `cargo fmt --all -- --check` for a toolchain that does not ship rustfmt.
#
#   scripts/fmt-check.sh      # 0 = formatted, 1 = differs (prints a diff), 3 = cannot check
#
# The toolchain in this container is the PyPI `rustc-bin` wheel: `rustc` and
# `cargo`, no rustup, no `cargo-fmt`. `@scalar/rust-fmt` bundles rustfmt as
# WebAssembly and runs it on plain Node, so the check is real after one `npm i`
# (the package is cached in `$HOME/.cache/lattice-fmt`; the workspace gains no
# dependency). Measured 2026-12-27: through this package rustfmt reproduces all
# 174 `.rs` files under `crates/` byte for byte, and the same tree passes CI's
# own `cargo fmt --all -- --check` — so the two agree on this code.
#
# A real `cargo fmt` wins when one exists: the wasm build is a fallback, not a
# replacement. Exit 3 is "this environment cannot answer the question", which
# `scripts/gates.sh` reports as `skipped` rather than as a pass.
set -u

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
export PATH="$HOME/.local/bin:$PATH"

if cargo fmt --version >/dev/null 2>&1; then
    exec cargo fmt --all -- --check
fi

if ! command -v node >/dev/null 2>&1; then
    echo "fmt: no cargo-fmt and no node — formatting not checked" >&2
    exit 3
fi

cache=${LATTICE_FMT_CACHE:-$HOME/.cache/lattice-fmt}
mkdir -p "$cache" || exit 3
if [ ! -d "$cache/node_modules/@scalar/rust-fmt" ]; then
    (
        cd "$cache" || exit 3
        npm init -y >/dev/null 2>&1
        npm i --no-audit --no-fund --silent @scalar/rust-fmt >/dev/null 2>&1
    ) || {
        echo "fmt: cannot install @scalar/rust-fmt (no npm registry?) — formatting not checked" >&2
        exit 3
    }
fi

cat > "$cache/check.mjs" <<'JS'
// Format every `.rs` under `crates/` with rustfmt-on-wasm and report the files
// whose text differs. The formatted text lands in `formatted/` so the shell can
// show a diff; nothing is written into the tree.
import { format } from '@scalar/rust-fmt'
import { mkdirSync, readFileSync, readdirSync, statSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'

function walk(dir, out = []) {
  for (const entry of readdirSync(dir)) {
    if (entry === 'target' || entry === 'node_modules' || entry.startsWith('.')) continue
    const path = join(dir, entry)
    if (statSync(path).isDirectory()) walk(path, out)
    else if (entry.endsWith('.rs')) out.push(path)
  }
  return out
}

const root = process.argv[2]
const out = process.argv[3]
let same = 0
const differs = []
for (const path of walk(join(root, 'crates')).sort()) {
  const source = readFileSync(path, 'utf8')
  const formatted = await format(source, { edition: '2021' })
  if (formatted === source) {
    same += 1
    continue
  }
  differs.push(path)
  const target = join(out, 'formatted', path.slice(root.length + 1))
  mkdirSync(dirname(target), { recursive: true })
  writeFileSync(target, formatted)
}
for (const path of differs) console.log(path.slice(root.length + 1))
console.log(`# files=${same + differs.length} formatted=${same} differing=${differs.length}`)
JS

list=$cache/differing.txt
rm -rf "$cache/formatted"
node "$cache/check.mjs" "$root" "$cache" | tee "$list" | tail -1
status=0
sed '$d' "$list" | while IFS= read -r rel; do
    echo "--- $rel"
    diff -u "$rel" "$cache/formatted/$rel" | tail -n +3
done
[ "$(sed '$d' "$list" | wc -l)" -eq 0 ] || status=1
rm -f "$list"
exit "$status"
