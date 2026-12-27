#!/usr/bin/env bash
# Clean elaboration, axiom audit and optional independent replay.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$(lean --print-prefix)/bin:$PATH"
kernels=false
sandbox=
case "${1:-}" in
  --kernels) kernels=true; shift ;;
esac
if $kernels && [[ "${1:-}" == --local ]]; then
  sandbox=--inadvisably-no-sandbox
  shift
fi
if [[ $# != 0 ]]; then
  echo "Usage: $0 [--kernels [--local]]" >&2
  exit 2
fi
if [[ -z "${MATHLIB_PACKAGES:-}" ]]; then
  lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' ComplexityTwo/*.lean | LC_ALL=C sort -u)
  MATHLIB_PACKAGES="$PWD/.lake/packages"
fi
packages="$(cd "$MATHLIB_PACKAGES" && pwd)"
test "$(cat lean-toolchain)" = "$(cat "$packages/mathlib/lean-toolchain")"
rev="$(git -C "$packages/mathlib" rev-parse HEAD)"
test "$rev" = "$(awk -F '"' '/"rev":/ {rev=$4} /"name": "mathlib"/ {print rev; exit}' lake-manifest.json)"
lean --version
printf 'Mathlib %s\n' "$rev"
build="$(mktemp -d "${TMPDIR:-/tmp}/torus-two.XXXXXXXX")"
trap 'rm -rf "$build"' EXIT
mkdir "$build/ComplexityTwo"
export LEAN_PATH="$build"
for d in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then LEAN_PATH="$LEAN_PATH:$d"; fi
done
modules=(Gluing Paths Rows Power Compare Universal Roots Approx Bridge Source Target Projective Lattice FiniteSplit Dilation Bezout Retract Transfer)
files=(ComplexityTwo/*.lean)
test "${#modules[@]}" = "${#files[@]}"
for file in "${modules[@]/#/ComplexityTwo/}" ComplexityTwo; do
  lean --trust=0 -DwarningAsError=true -o "$build/$file.olean" -i "$build/$file.ilean" "$file.lean"
  printf 'OK  %s.lean\n' "$file"
done
lean --trust=0 -DwarningAsError=true verification/ComplexityTwoAxioms.lean | tee "$build/axioms.txt"
awk '
/depends on axioms: / {
  n++
  sub(/^.*depends on axioms: /, "")
  gsub(/[][ ,]/, " ")
  for (i=1; i<=NF; i++) if ($i!="propext" && $i!="Classical.choice" && $i!="Quot.sound") bad=1
  next
}
/does not depend on any axioms/ {n++; next}
NF {bad=1}
END {if (bad || n==0) exit 1; printf "Checked %d axiom reports.\n", n}
' "$build/axioms.txt"
test "$(grep -c '^#print axioms ' verification/ComplexityTwoAxioms.lean)" = "$(grep -c 'axioms' "$build/axioms.txt")"
if ! $kernels; then exit 0; fi

# Some declarations closed by linear_combination are absent from .ilean.
# Take the union with the named declarations in these single-namespace files.
lean --run verification/Inventory.lean "$build/ComplexityTwo.ilean" "$build"/ComplexityTwo/*.ilean > "$build/index"
awk '
  /^namespace / {ns=$2}
  /^(theorem|def|abbrev|structure) / {print ns "." $2}
  /^@\[ext\] structure / {print ns "." $3}
' "${files[@]}" > "$build/source"
LC_ALL=C sort -u "$build/index" "$build/source" > "$build/decls"
printf 'Compiler index: %d names. Union with source: %d names.\n' \
  "$(wc -l < "$build/index")" "$(wc -l < "$build/decls")"
set -f
leanexport ComplexityTwo -- $(cat "$build/decls") > "$build/export.ndjson"
LC_ALL=C grep -E '^\{"(in|axiom|inductive|def|thm|opaque|quot)":' "$build/export.ndjson" > "$build/records"
lean --run verification/Audit.lean "$build/decls" < "$build/records"
cat > "$build/nanoda.json" <<JSON
{
  "use_stdin": false,
  "export_file_path": "$build/export.ndjson",
  "permitted_axioms": ["Quot.sound", "propext", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 3,
  "nat_extension": true,
  "string_extension": true
}
JSON
nanoda_bin "$build/nanoda.json"
echo 'Nanoda accepted the export with unpermitted_axiom_hard_error = true.'
unset LEAN_PATH
mkdir -p .lake/verification
lake check --from-export "$build/export.ndjson" --paranoid $sandbox --json > "$build/indexed.json"
cp "$build/indexed.json" .lake/verification/complexity-two.json
echo 'Lake accepted the same export in paranoid mode.'
