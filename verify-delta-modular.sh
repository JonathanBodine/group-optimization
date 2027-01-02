#!/bin/bash
# Check the Lean project in a Linux container (Docker): lake build, lake check (standard axioms only),
# and a combined comparison of the 490 Paper IV results.
set -euo pipefail
cd "$(dirname "$0")/lean"
TAG="paper-lean-check:$(cut -d: -f2 lean-toolchain)"
docker build -t "$TAG" --build-arg TOOLCHAIN="$(cat lean-toolchain)" .
docker run --rm \
  --security-opt seccomp=unconfined --security-opt apparmor=unconfined --security-opt systempaths=unconfined \
  -v "$PWD/../scripts/combined_comparator.py":/tmp/combined_comparator.py:ro -v "$PWD":/src:ro "$TAG" bash -euo pipefail -c '
    rsync -a --exclude .lake /src/ "$HOME/proj/" && cd "$HOME/proj"
    lake exe cache get || true
    lake build
    lake check
    python3 /tmp/combined_comparator.py "$PWD"
    lake comparator --config verify-all-DeltaModularIP.json
    echo "VERIFY OK"'
