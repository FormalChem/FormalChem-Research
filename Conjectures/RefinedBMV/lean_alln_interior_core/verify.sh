#!/usr/bin/env bash
set -euo pipefail
# --- repository location and harness preflight (cwd-independent) ---
_self_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
_root="$(git -C "$_self_dir" rev-parse --show-toplevel 2>/dev/null || (cd "$_self_dir/../../.." && pwd -P))"
if [ ! -f "$_root/scripts/build_queue.sh" ]; then
  echo "error: this standalone verification workspace requires scripts/build_queue.sh, which is not bundled in this archive; see README.md ('Repository layout and build scope')." >&2
  exit 2
fi
if [ ! -f "$_root/scripts/verify_axioms.sh" ]; then
  echo "error: this standalone verification workspace requires scripts/verify_axioms.sh, which is not bundled in this archive; see README.md ('Repository layout and build scope')." >&2
  exit 2
fi
cd "$(git rev-parse --show-toplevel)"
base=Conjectures/RefinedBMV
src="$base/lean_alln_interior_core"
obj="$PWD/$src/.olean_icore"
mkdir -p "$obj"
export TMPDIR="$obj" PYTHONDONTWRITEBYTECODE=1 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
export LEAN_PATH="$obj:$PWD/$base/lean_alln_finite/.olean_finite:$PWD/$base/lean_alln/.olean_alln:$PWD/$base/lean/.olean_ew"
limiter="$base/lean_alln_finite/limit_rss.py"
if [[ ${1:-} != --inside-scope ]]; then
  mathlib=$(realpath .lake/packages/mathlib/.lake/build/lib/lean/Mathlib)
  cache="$obj/import-cache/Mathlib"
  mkdir -p "$cache"
  # A private page cache lets the job's cgroup reclaim its own Mathlib imports.
  # Each cached artifact has its own inode and stays read-only during checking.
  rsync -rt --include='*/' --exclude='*.hash' --include='*.olean*' --include='*.ir*' --exclude='*' "$mathlib/" "$cache/"
  python3 -B - "$cache" <<'PY'
import os
import sys

for directory, _, files in os.walk(sys.argv[1]):
    for name in files:
        fd = os.open(os.path.join(directory, name), os.O_RDONLY)
        try:
            os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
        finally:
            os.close(fd)
PY
  source Conjectures/RefinedBMV/lean_alln_master/verify_source.sh
exec > >(relative_log "$src/verification.log") 2>&1
  scan_lean_sources "$src"
  echo "Private Mathlib import cache, cgroup MemoryMax=3850M, MemorySwapMax=0, sampled process-tree cutoff 5850 MiB"
  exec systemd-run --user --scope -q -p MemoryMax=3850M -p MemorySwapMax=0 \
    bwrap --dev-bind / / --ro-bind "$cache" "$mathlib" bash "$src/verify.sh" --inside-scope
fi
original_path=$LEAN_PATH
full_path=$(./scripts/build_queue.sh lake env printenv LEAN_PATH)
modules=(BivariateExpPoly BivariateTailSound FactoredSeriesSound AllNCubicMasterGlue)
echo "LEAN_PATH=$original_path"
./scripts/build_queue.sh lean --version
for m in "${modules[@]}"; do
  cmd=(./scripts/build_queue.sh python3 -B "$limiter" 5850 /usr/bin/time -f "$m build wall=%e rss_KiB=%M exit=%x"
    lean -o "$obj/$m.olean" "$src/$m.lean")
  printf '%q ' "${cmd[@]}"; echo
  LEAN_PATH="$full_path" "${cmd[@]}"
done
for m in "${modules[@]}"; do
  mapfile -t names < <(sed -nE 's/^theorem ([A-Za-z_][A-Za-z0-9_]*).*/RefinedBMV.AllNCubic.Interior.\1/p' "$src/$m.lean")
  cmd=(python3 -B "$limiter" 5850 /usr/bin/time -f "$m audit wall=%e rss_KiB=%M exit=%x"
    ./scripts/verify_axioms.sh "$m" "${names[@]}")
  printf '%q ' "${cmd[@]}"; echo
  "${cmd[@]}"
done
