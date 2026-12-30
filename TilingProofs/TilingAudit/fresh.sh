#!/usr/bin/env bash
# Execute from this fresh audit directory, with bash fresh.sh /path/to/the/public/project
set -euo pipefail
[[ -f "$1/src/SquareResult.lean" ]]
[[ ! -e rebuild ]] || { echo 'Pick a new audit directory for a clean replay.'; exit 1; }
lean --version
mkdir rebuild
python3 "$1/verify.py" --jobs 2 --out "$PWD/rebuild"
