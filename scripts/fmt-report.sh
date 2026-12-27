#!/usr/bin/env bash
# Publish the `cargo fmt --check` diff as workflow annotations.
#
#   scripts/fmt-report.sh /tmp/fmt.txt
#
# Why this exists: a `Diff in <file>:<line>:` line says where rustfmt disagrees,
# not what it would have written, and a repair needs the text. The container this
# repository is developed in carries no `rustfmt` (only `rustc` and `cargo`), so
# CI is the only place the diff is ever computed, and the log that prints it is
# not readable without a browser session. Annotations are readable through the
# check-run API (`/check-runs/<id>/annotations`), which is where a tool without a
# browser looks.
#
# Neither channel takes the diff whole: a message is cut at 4 KB and a job keeps
# a few dozen annotations, so the text goes out in 3.8 KB pieces, one annotation
# each, with newlines escaped as `%0A`. Two pieces back to back are one hunk.
set -u

file=${1:?usage: fmt-report.sh <fmt.txt>}

# 3.8 KB of escaped text per message, split at line boundaries; `::error::` and
# the newline the runner adds stay inside the 4 KB the message is allowed.
tr -d '\r' < "$file" | head -c 200000 | awk '
  { gsub(/%/, "%25"); buf = buf $0 "%0A"; count += length($0) + 3 }
  count >= 3800 { printf "::error::%s\n", buf; buf = ""; count = 0 }
  END { if (buf != "") printf "::error::%s\n", buf }
'
exit 0
