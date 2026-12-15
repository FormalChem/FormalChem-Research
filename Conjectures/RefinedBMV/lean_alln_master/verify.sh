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
case ${1:-all} in
  all|--build|--audit) ;;
  *) echo "Usage: $0 [--build|--audit]" >&2; exit 2 ;;
esac
src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cd "$(git -C "$src" rev-parse --show-toplevel)"
base=${src%/*}
obj="$src/.olean_master"
box="$base/lean_alln_box"
cache="$box/.olean_box/import-cache/Mathlib"
mathlib=$(realpath .lake/packages/mathlib/.lake/build/lib/lean/Mathlib)
mkdir -p "$obj"
export TMPDIR="$obj" PYTHONDONTWRITEBYTECODE=1 LEAN_NAT_MAX_SIZE=1073741824
export CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
export LEAN_PATH="$obj:$base/lean_alln_sparse/.olean_sparse:$box/.olean_box:$base/lean_alln_interior_core/.olean_icore:$base/lean_alln_finite/.olean_finite:$base/lean_alln/.olean_alln:$base/lean/.olean_ew"

run_scoped() {
  local memory=$1
  shift
  printf '[master] %s MemoryMax=%s MemorySwapMax=0 RSS limit=7200MiB\n' "$(date -u +%FT%TZ)" "$memory"
  printf '%q ' "$@"; echo
  # Release clean pages before each scope so it can reclaim its own mapped imports.
  python3 -B - "$cache" <<'PY'
import os, sys
from pathlib import Path
from itertools import chain
paths = (Path(p).glob("*.olean") for p in os.environ["LEAN_PATH"].split(":"))
for path in chain(Path(sys.argv[1]).rglob("*"), *paths):
    if path.is_file() and not path.is_symlink():
        with path.open("rb") as stream:
            os.posix_fadvise(stream.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
PY
  # As in the box build, narrow the initial pool before the queue picks one CPU.
  local pool
  pool=$(python3 -B -c 'import os; print(",".join(map(str, sorted(os.sched_getaffinity(0))[-8:])))')
  systemd-run --user --scope -q -p CPUQuota=100% -p MemoryMax="$memory" -p MemorySwapMax=0 \
    taskset -c "$pool" python3 -B "$base/lean_alln_finite/limit_rss.py" 7200 \
    python3 -B "$box/small_imports.py" --dev-bind / / --ro-bind "$cache" "$mathlib" "$@"
}

build_module() {
  run_scoped 5350M ./scripts/build_queue.sh bash -euc '
    lean --version
    LEAN_PATH=$(lake env printenv LEAN_PATH)
    export LEAN_PATH
    /usr/bin/time -f "$2 wall_s=%e rss_KiB=%M exit=%x" lean -o "$TMPDIR/$2.olean" "$1/$2.lean"
  ' bash "$src" "$1"
}

source Conjectures/RefinedBMV/lean_alln_master/verify_source.sh
exec > >(relative_log -a "$src/verification.log") 2>&1
[[ -f "$cache/../ready" && -d "$cache" ]] || { echo 'Missing box import cache'; exit 1; }
echo "[master] start $(date -u +%FT%TZ) mode=${1:-all} cache=$cache"
echo "LEAN_PATH=$LEAN_PATH"
sha256sum "$src"/*.lean "$src/verify.sh"
for dir in "$base"/lean_alln_{interior_core,sparse,box,master}; do
  scan_lean_sources "$dir"
done
if [[ ${1:-all} != --audit ]]; then
  build_module AllNCubicMaster
fi
[[ ${1:-all} != --build ]] || exit 0
master="$obj/AllNCubicMaster.olean"
spec="$obj/AllNCubicMasterSpec.olean"
[[ -f "$master" && ! "$src/AllNCubicMaster.lean" -nt "$master" ]] || {
  echo 'Audit requires a current AllNCubicMaster.olean' >&2
  exit 1
}
sha256sum "$master"
build_module AllNCubicMasterSpec
sha256sum "$spec"
ns=RefinedBMV.AllNCubic
# verify_axioms.sh enters the shared queue itself.
run_scoped 5000M /usr/bin/time -f 'audit wall_s=%e rss_KiB=%M exit=%x' \
  ./scripts/verify_axioms.sh --statement-module AllNCubicMasterSpec AllNCubicMaster \
  "$ns.phase4a_lcut_eq=MasterSpec.lcut" \
  "$ns.phase4a_kcut_eq=MasterSpec.kcut" \
  "$ns.refinedBMV_all_n_cubic_unconditional=MasterSpec.cubic" \
  "$ns.conjectureE_all_n_allDim_cubic=MasterSpec.cubicE" \
  "$ns.conjectureL_all_n_allDim_cubic=MasterSpec.cubicL" \
  "$ns.conjectureL_all_m_allDim_cubic=MasterSpec.cubicLSwap"
echo "[master] complete $(date -u +%FT%TZ)"
