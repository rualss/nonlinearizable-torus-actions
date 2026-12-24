#!/bin/sh
# Run after building the project. Every checked file is passed to Lean directly.
set -eu
cd "$(dirname "$0")/.."
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
for f in Torus/*.lean Torus/Cubic/*.lean Torus/Example/*.lean Torus.lean Challenge.lean; do
  lean --trust=0 -DwarningAsError=true "$f"
  printf '%s\n' "OK  $f"
done
