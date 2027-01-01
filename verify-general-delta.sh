#!/bin/sh
# Check the archived run, optionally followed by a fresh kernel replay.
set -eu
cd "$(dirname "$0")/lean/general-delta"
PYTHON=${PYTHON:-python3}
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != --replay ]; }; then
    echo "Usage: $0 [--replay]" >&2
    exit 2
fi
"$PYTHON" -B ../trimodular/bootstrap/prepare.py
"$PYTHON" -B bootstrap.py --check
"$PYTHON" -B ../trimodular/low_memory.py --check
"$PYTHON" -B audit.py --require-paper --check-record
if [ "$#" -eq 0 ]; then
    echo "Archived evidence checked. Use --replay for a new Lean run."
    exit 0
fi

# Recreate the precise dependency variant used in the archived run.
work=$(mktemp -d "$PWD/.lake/replay.XXXXXXXX")
"$PYTHON" -B - "$work" <<'PY'
import pathlib
import shutil
import sys
import bootstrap

root = pathlib.Path(sys.argv[1])
bootstrap.low_memory.copy_snapshot(root)
bootstrap.check(root / "trimodular")
shutil.copytree(bootstrap.HERE, root / "general-delta",
                ignore=shutil.ignore_patterns(".lake", "__pycache__", ".git"))
PY
cd "$work/general-delta"
echo "Working in $PWD"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake exe cache get
"$PYTHON" -B audit.py --require-paper --replay
