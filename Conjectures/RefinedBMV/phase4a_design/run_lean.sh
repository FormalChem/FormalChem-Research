#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
root=$(cd "$root" && pwd -P)
cd "$root"
phase="$root/Conjectures/RefinedBMV/phase4a_design"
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
