#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")/.."
store=/mnt/nvme01/hkq/workspaces/.formalchem-research-meta/v4_shared_packages
for file in chemlib/.lake/build/lib/lean/Chemlib.olean \
            formalchem/.lake/build/lib/lean/FormalChem.olean \
            mathlib/.lake/build/lib/lean/Mathlib.olean; do
  [[ -f "$store/$file" ]] || { echo "Missing cache entry: $store/$file" >&2; exit 1; }
done

if [[ -L .lake || -L .lake/build ]]; then
  echo "Expected worktree-local .lake and .lake/build" >&2
  exit 1
fi
mkdir -p .lake
if [[ -L .lake/packages && .lake/packages -ef "$store" ]]; then
  exit 0
fi
ln -sT -- "$store" .lake/packages
