#!/bin/bash
# Check the Lean project in a Linux container (Docker): lake build, lake check (standard axioms only),
# and lake comparator on every challenge configuration under lean/Challenges/.
set -euo pipefail
cd "$(dirname "$0")/lean"
TAG="paper-lean-check:$(cut -d: -f2 lean-toolchain)"
docker build -t "$TAG" --build-arg TOOLCHAIN="$(cat lean-toolchain)" .
docker run --rm \
  --security-opt seccomp=unconfined --security-opt apparmor=unconfined --security-opt systempaths=unconfined \
  -v "$PWD":/src:ro "$TAG" bash -euo pipefail -c '
    rsync -a --exclude .lake /src/ "$HOME/proj/" && cd "$HOME/proj"
    lake exe cache get || true
    lake build
    lake check
    for c in $(find Challenges -name "*.json" | sort); do lake comparator --config "$c"; done
    echo "VERIFY OK"'
