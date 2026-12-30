#!/usr/bin/env bash
# Standalone clean build of the parameterized construction and concrete family.
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_LEAN_PATH:?Point to the pinned absolute Mathlib search path}"
lean --version | grep 'version 4.36.0'
if [[ "${1:-}" != "--finish" ]]; then
  [[ ! -e family && ! -e family436 ]] || { echo 'Use a fresh extraction.'; exit 1; }
  src="${1:-source}"
  python3 -B family.py "$src" 2>&1 | tee family.log
  python3 -B seed.py "$src" 2>&1 | tee seed.log
  sha256sum --quiet -c GENERATED-SHA256SUMS
  export LEAN_PATH="$PWD/family436"
  lean -j1 -M 3200 -DwarningAsError=true -o family436/Seed.olean Seed.lean
  lean -j1 -M 3200 -DwarningAsError=true -o family436/Initial.olean Initial.lean 2>&1 | tee Initial.log
fi
export LEAN_PATH="$PWD/family436:$MATHLIB_LEAN_PATH"
for name in RealAudit FamilySquare SeedCalc SeedBounds Many; do
  lean -j1 -DwarningAsError=true -o "family436/$name.olean" "$name.lean" 2>&1 | tee "checked$name.log"
done
grep -F "'RealAudit.all_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]" checkedFamilySquare.log
grep -F "'Progression.distinct_real_tilings' depends on axioms: [propext, Classical.choice, Quot.sound]" checkedMany.log
