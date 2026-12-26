#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")/.."
repo_real="$(pwd -P)"
store="${FORMALCHEM_V4_CACHE:-/mnt/nvme01/hkq/workspaces/.formalchem-research-meta/v4_shared_packages_v029}"
store_real="$(realpath -- "$store")"

for file in chemlib/.lake/build/lib/lean/Chemlib.olean \
            formalchem/.lake/build/lib/lean/FormalChem.olean \
            mathlib/.lake/build/lib/lean/Mathlib.olean; do
  [[ -f "$store_real/$file" ]] || { echo "Missing cache entry: $store_real/$file" >&2; exit 1; }
done

for entry in "$store_real"/*; do
  target="$(realpath -- "$entry")"
  if [[ "$target" == "$repo_real" || "$target" == "$repo_real"/* ]]; then
    echo "Refusing to link shared cache inside its own backing checkout ($repo_real)" >&2
    exit 1
  fi
done

if [[ -L .lake || -L .lake/build ]]; then
  echo "Expected worktree-local .lake and .lake/build" >&2
  exit 1
fi
mkdir -p .lake
if [[ -L .lake/packages && .lake/packages -ef "$store_real" ]]; then
  exit 0
fi
ln -sT -- "$store_real" .lake/packages
