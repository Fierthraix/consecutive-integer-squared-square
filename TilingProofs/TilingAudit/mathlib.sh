#!/usr/bin/env bash
# Use Lean 4.36.0 on PATH and absolute paths for all Mathlib dependencies.
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_LEAN_PATH:?Set MATHLIB_LEAN_PATH to the absolute Lean search path of the pinned Mathlib project}"
lean --version | grep 'version 4.36.0'
if [[ "${1:-}" != "--finish" ]]; then
  [[ ! -e ported436 && ! -e ported ]] || { echo 'Extract a clean copy before running.'; exit 1; }
  python3 port.py "${1:-source}" 2>&1 | tee port.log
fi
[[ -f ported436/VerifiedTables.olean && -f ported436/ShelfTransfer.olean ]]
export LEAN_PATH="$PWD/ported436:$MATHLIB_LEAN_PATH"
lean -j1 -DwarningAsError=true -o ported436/RealAudit.olean RealAudit.lean 2>&1 | tee RealAudit.log
lean -j1 -DwarningAsError=true -o ported436/RealSquare.olean RealSquare.lean 2>&1 | tee RealSquare.log
grep -F "'RealAudit.consecutive_real_squares' depends on axioms: [propext, Classical.choice, Quot.sound]" RealSquare.log
