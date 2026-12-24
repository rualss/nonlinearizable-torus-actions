#!/bin/sh
# Use from the project root after a successful Lake build.
set -eu
bin="$(lean --print-prefix)/bin"
export PATH="$bin:$PATH"
mkdir -p .lake/verification
module=Torus
if [ "${1:-}" = --reference ]; then
  module=Challenge
  shift
fi
report=${1:-}
sandbox=${2:-}
work=$(mktemp -d "${TMPDIR:-/tmp}/torus-audit.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
lean --version
set -- ".lake/build/lib/lean/$module.ilean"
for input in $(find Torus -type f -name '*.lean' | LC_ALL=C sort); do
  set -- "$@" ".lake/build/lib/lean/${input%.lean}.ilean"
done
lean --run verification/Inventory.lean "$@" > "$work/decls"
# Only qualified Lean names occur in the compiler's declaration index.
set -f
set -- $(cat "$work/decls")
test "$#" -gt 0
lake env leanexport "$module" -- "$@" > "$work/export.ndjson"
LC_ALL=C grep -E '^\{"(in|axiom|inductive|def|thm|opaque|quot)":' "$work/export.ndjson" > "$work/index"
lean --run verification/Audit.lean "$work/decls" < "$work/index"
cat > "$work/config.json" <<JSON
{
  "use_stdin": false,
  "export_file_path": "$work/export.ndjson",
  "permitted_axioms": ["Quot.sound", "propext", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 6,
  "nat_extension": true,
  "string_extension": true
}
JSON
if [ -x "$bin/nanoda_bin" ]; then
  "$bin/nanoda_bin" "$work/config.json"
  printf '%s\n' 'Nanoda accepted the full indexed export with unpermitted_axiom_hard_error = true.'
else
  # The 4.38 release candidate ships the two verified checkers below.
  "$bin/con-ron" "$work/export.ndjson"
  "$bin/con-leche" "$work/export.ndjson"
fi
leanchecker --silent --from-export "$work/export.ndjson"
printf '%s\n' 'Lean kernel accepted the same export.'
if [ "$module" = Torus ]; then
  cp "$work/decls" .lake/verification/declarations.txt
else
  cp "$work/decls" .lake/verification/reference-declarations.txt
fi

if [ -n "$report" ]; then
  lake check --from-export "$work/export.ndjson" --paranoid $sandbox --json > "$report"
fi
