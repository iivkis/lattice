#!/usr/bin/env bash
# §15.2 inventory — the table in `docs/tools/cli-inventory.md`, re-measured.
#
#   scripts/cli-inventory.sh            # check every row, exit 1 on a drift
#
# The table's statuses ("есть / частично / заглушка / нет") are pinned by
# `crates/lattice-cli/tests/cli_inventory.rs`, so the prose cannot be improved
# without the behaviour moving with it. This script runs that test and then
# prints the rows a human wants to see, because "the test is green" is not the
# same claim as "this is what the CLI does today".
set -uo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1

echo "== the table, as pinned by tests/cli_inventory.rs =="
if ! cargo test -q -p lattice-cli --test cli_inventory 2>&1 | tail -5; then
  echo "inventory drift: docs/tools/cli-inventory.md and the CLI disagree" >&2
  exit 1
fi

lat=${LAT:-$root/target/debug/lat}
if [ ! -x "$lat" ]; then
  echo "no binary at $lat (cargo build -p lattice-cli)" >&2
  exit 1
fi

echo
echo "== measured rows =="
probe() {
  out=$("$@" 2>&1)
  code=$?
  printf '%-12s %s\n' "exit=$code" "$(printf '%s' "$*" | sed "s|$root/||g")"
  [ -n "$out" ] && printf '             %s\n' "$(printf '%s' "$out" | head -1 | cut -c1-96)"
  return 0
}
f=corpus/min/arr_len_axiom.lat
probe "$lat" init /tmp/lat-inventory-init
probe "$lat" verify-bundle /tmp/x.latb
probe "$lat" mcp
probe "$lat" lsp
probe "$lat" replay "$f" /tmp/x.latr
probe "$lat" hash "$f"
probe "$lat" conformance --op-matrix all
probe "$lat" check "$f"
probe "$lat" check "$f" --json
probe "$lat" check "$f" --triple x86_64-unknown-linux-gnu
probe "$lat" run "$f" --fp-mode strict
probe "$lat" build "$f" --target lbc -o /tmp/x.lbc
probe "$lat" test "$f" --caps sql
probe "$lat" audit-repo
probe "$lat" audit-repo --std-dir std/
probe "$lat" doc "$f"
probe "$lat" format "$f" --surface
probe "$lat" view "$f" --skel
echo
echo "see docs/tools/cli-inventory.md for the status of every command and flag"
