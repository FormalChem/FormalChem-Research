#!/usr/bin/env bash
set -euo pipefail
# --- repository location and harness preflight (cwd- and git-independent) ---
SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
ROOT="$(cd -- "$SCRIPT_DIR/../../../.." && pwd -P)"
cd "$ROOT"
if [ ! -f "$ROOT/scripts/build_queue.sh" ]; then
  echo "error: this standalone verification workspace requires scripts/build_queue.sh," >&2
  echo "       which is not bundled in this archive. The Lean sources are preserved" >&2
  echo "       verbatim; see README.md ('Repository layout and build scope')." >&2
  exit 2
fi
phase="$ROOT/studies/refined-bmv-d3-m5/workspaces/phase4a_design"
obj="$phase/.olean_bench"
lock_dir=${CRNT_LOCK_DIR:-"$phase/.build-slots"}
export CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1 CRNT_LOCK_DIR="$lock_dir"
export CRNT_BUILD_SLOTS=${CRNT_BUILD_SLOTS:-1}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 TMPDIR="$obj"
mkdir -p "$obj"
full_path=$(./scripts/build_queue.sh lake env printenv LEAN_PATH)
export LEAN_PATH="$obj:$phase/../lean_alln/.olean_alln:$phase/../lean/.olean_ew:$full_path"
for module in "$@"; do
  source="$phase/$module.lean"
  [[ -f "$source" ]] || source="$obj/$module.lean"
  systemd-run --user --scope -q -p "MemoryMax=${PHASE4A_SCOPE_MIB:-5900}M" -p MemorySwapMax=0 \
    ./scripts/build_queue.sh /usr/bin/time -f 'wall=%e rss_kib=%M exit=%x' \
    lean -Dprofiler=true "-M${PHASE4A_LEAN_MIB:-5500}" -o "$obj/$module.olean" "$source" > "$obj/$module.log" 2>&1
done
