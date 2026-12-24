#!/bin/sh
# Default: Linux, bubblewrap, full project, all bundled checkers.
# Use --local only for trusted local sources on a host without bubblewrap.
set -eu
cd "$(dirname "$0")/.."
profile=stable
sandbox=
full=yes
for arg in "$@"; do
  case "$arg" in
    --rc) profile=rc ;;
    --local) sandbox=--inadvisably-no-sandbox ;;
    --indexed) full=no ;;
    *) echo "Usage: $0 [--rc] [--local] [--indexed]" >&2; exit 2 ;;
  esac
done
reports="$PWD/.lake/verification/$profile"
mkdir -p "$reports"
if [ "$profile" = rc ]; then
  tree=$(mktemp -d "$reports/src.XXXXXXXX")
  trap 'rm -rf "$tree"' EXIT
  trap 'exit 1' HUP INT TERM
  cp -R Torus Torus.lean Challenge.lean "$tree"
  cp verification/paranoid.json "$tree/comparator.json"
  cp verification/rc/lean-toolchain verification/rc/lakefile.toml verification/rc/lake-manifest.json "$tree"
  mkdir "$tree/verification"
  cp verification/*.lean verification/strict.sh verification/paranoid.json "$tree/verification"
  cd "$tree"
fi
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
lake --version
# Resolve the pinned dependencies and use Mathlib's official binary cache.
lake exe cache get $(grep -h '^public import Mathlib\.' $(find Torus -name '*.lean') |
  awk '{print $3}' | LC_ALL=C sort -u)
printf '%s\n' "Writing reports to $reports"
lake comparator --config verification/paranoid.json --paranoid $sandbox --json > "$reports/comparator.json"
lake env lean verification/Axioms.lean > "$reports/axioms.txt"
sh verification/strict.sh "$reports/indexed.json" "$sandbox" > "$reports/strict.txt"
cat "$reports/strict.txt"
if [ "$full" = yes ]; then
  lake check --paranoid $sandbox --json > "$reports/check.json"
fi
printf '%s\n' 'All requested checks passed.'
