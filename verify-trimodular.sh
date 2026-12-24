#!/bin/sh
# The default checks the archived records. --replay also reruns Lean on Linux.
set -eu
cd "$(dirname "$0")/lean/trimodular"
PYTHON=${PYTHON:-python3}
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != --replay ]; }; then
    echo "Usage: $0 [--replay]" >&2
    exit 2
fi
"$PYTHON" -B bootstrap/prepare.py
"$PYTHON" -B audit.py --strict --check-report
"$PYTHON" -B original.py --check-report
"$PYTHON" -B low_memory.py --check
"$PYTHON" -B bootstrap/check_map.py
if [ "$#" -eq 0 ]; then
    echo "Archived evidence checked. Use --replay for a new Lean run."
    exit 0
fi
# Build a fresh copy each time. Keep any existing low-memory project intact.
work=$(mktemp -d "$PWD/.lake/replay.XXXXXXXX")
"$PYTHON" -B -c 'import low_memory, pathlib, sys; low_memory.copy_snapshot(pathlib.Path(sys.argv[1]))' "$work"
cd "$work/trimodular"
echo "Working in $PWD"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lake exe cache get
lake build
"$PYTHON" -B audit.py --strict --replay
lake check
"$PYTHON" -B tools/compare.py --all-results
