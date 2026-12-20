#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
base=studies/refined-bmv-d3-m5/workspaces
src="$base/lean_alln_sparse"
obj="$PWD/$src/.olean_sparse"
mkdir -p "$obj"
export TMPDIR="$obj" PYTHONDONTWRITEBYTECODE=1 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
export LEAN_NAT_MAX_SIZE=1073741824
export LEAN_PATH="$obj:$PWD/$base/lean_alln_interior_core/.olean_icore:$PWD/$base/lean_alln_finite/.olean_finite:$PWD/$base/lean_alln/.olean_alln:$PWD/$base/lean/.olean_ew"
limiter="$base/lean_alln_finite/limit_rss.py"
skip_current() {
  local required
  [[ ${1:-} != --audit && ${PHASE4A_FORCE_REBUILD:-0} != 1 ]] || return 0
  required=$(python3 -B "$src/build_order.py" "$src" "$@")
  if [[ -z "$required" ]]; then
    echo "requested modules and transitive dependencies are current"
    exit 0
  fi
}
if [[ ${1:-} != --inside && ${1:-} != --queued ]]; then
  skip_current "$@"
  exec {worker_lock}>"$obj/worker.lock"
  flock "$worker_lock"
  skip_current "$@"
  mathlib=$(realpath .lake/packages/mathlib/.lake/build/lib/lean/Mathlib)
  cache="$obj/import-cache/Mathlib"
  mkdir -p "$cache"
  rsync -rt --include='*/' --exclude='*.hash' --include='*.olean*' --include='*.ir*' --exclude='*' "$mathlib/" "$cache/"
  reclaim_local=false
  for target in "$@"; do
    case "$target" in
      --audit|Phase4ASparse|Phase4A*TargetLayout|Phase4AJet*Groups|Phase4A*Complete|Phase4A*Strip[0-9]*)
        reclaim_local=true;;
    esac
  done
  python3 -B - "$cache" "$obj" "$reclaim_local" <<'PY'
from pathlib import Path
import os,sys
def release_clean_pages(paths):
    for path in paths:
        if path.is_file() and not path.is_symlink():
            with path.open('rb') as fd:
                os.posix_fadvise(fd.fileno(),0,0,os.POSIX_FADV_DONTNEED)

release_clean_pages(Path(sys.argv[1]).rglob('*'))
if sys.argv[3]=='true':
    # Charge the importing cgroup for the local proof pages it actually needs.
    release_clean_pages(Path(sys.argv[2]).glob('*.olean'))
PY
  memory_mib=${PHASE4A_MEMORY_MIB:-3750}
  if [[ ${1:-} == --audit ]] && (( memory_mib > 3650 )); then
    memory_mib=3650
  elif [[ $reclaim_local == true ]] && (( memory_mib > 4000 )); then
    memory_mib=4000
  fi
  exec systemd-run --user --scope -q -p "MemoryMax=${memory_mib}M" -p MemorySwapMax=0 \
    bwrap --dev-bind / / --ro-bind "$cache" "$mathlib" bash "$src/check.sh" --inside "$@"
fi
if [[ "$1" == --inside ]]; then
  shift
  if [[ ${1:-} == --audit ]]; then
    shift
    module=$1
    if [[ $module == --statement-module ]]; then module=$3; fi
    PHASE4A_FORCE_REBUILD=0 PHASE4A_STOP_ON_ERROR=1 ./scripts/build_queue.sh bash "$src/check.sh" --queued "$module"
    exec python3 -B "$limiter" 5900 /usr/bin/time -f 'audit wall=%e rss_KiB=%M exit=%x' ./scripts/verify_axioms.sh "$@"
  fi
  exec ./scripts/build_queue.sh bash "$src/check.sh" --queued "$@"
fi
shift
if [[ ${PHASE4A_FORCE_REBUILD:-0} != 1 ]]; then
  required=$(python3 -B "$src/build_order.py" "$src" "$@")
  if [[ -z "$required" ]]; then
    echo "requested modules and transitive dependencies are current"
    exit 0
  fi
  mapfile -t ordered <<< "$required"
  set -- "${ordered[@]}"
fi
full_path=$(lake env printenv LEAN_PATH)
lean --version
failed=0
for m in "$@"; do
  echo "building $m"
  echo "[sparse] $m started $(date -u +%FT%TZ)"
  source="$src/$m.lean"
  [[ -f "$source" ]] || source="$obj/$m.lean"
  case "$m" in
    Phase4ASparse|Phase4A*TargetLayout|Phase4AJet*Groups|Phase4A*Complete|Phase4A*Strip[0-9]*) rss_limit=6200;;
    *) rss_limit=5950;;
  esac
  cmd=(python3 -B "$limiter" "$rss_limit" /usr/bin/time -f "$m wall=%e rss_KiB=%M exit=%x"
    lean -Dprofiler=true -o "$obj/$m.olean" "$source")
  printf '%q ' "${cmd[@]}"; echo
  LEAN_PATH="$full_path" "${cmd[@]}" || {
    status=$?
    failed=1
    if [[ ${PHASE4A_STOP_ON_ERROR:-0} == 1 ]]; then exit "$status"; fi
  }
done
exit "$failed"
