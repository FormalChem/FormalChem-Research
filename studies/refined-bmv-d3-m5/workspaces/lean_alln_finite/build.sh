#!/usr/bin/env bash
set -euo pipefail
# --- repository location and harness preflight (cwd- and git-independent) ---
SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
ROOT="$(cd -- "$SCRIPT_DIR/../../../.." && pwd -P)"
cd "$ROOT"
_missing=""
for _h in scripts/build_queue.sh scripts/verify_axioms.sh; do
  [ -f "$ROOT/$_h" ] || _missing="$_missing $_h"
done
if [ -n "$_missing" ]; then
  echo "error: this standalone verification workspace requires the project build harness," >&2
  echo "       which is not bundled in this archive. Missing:$_missing" >&2
  echo "       The Lean sources are preserved verbatim; see README.md ('Repository layout and build scope')." >&2
  exit 2
fi
dir=studies/refined-bmv-d3-m5/workspaces/lean_alln_finite
export CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
export LEAN_NAT_MAX_SIZE=1073741824
export LEAN_PATH="$PWD/$dir/.olean_finite:$PWD/$dir/../lean_alln/.olean_alln:$PWD/$dir/../lean/.olean_ew"
export TMPDIR="$PWD/$dir/.olean_finite"
mkdir -p "$TMPDIR"
LEAN_PATH=$(./scripts/build_queue.sh lake env printenv LEAN_PATH)
if (( $# )); then
  mods=("$@")
else
  mods=(FiniteArithmetic PackedGapSound FormSound EulerForms KernelForms FiniteChecks FiniteReduction BandedArithmetic BandedSound)
  for src in "$dir"/FiniteDegree*.lean "$dir"/FiniteBand*.lean; do
    name=${src##*/}
    mods+=("${name%.lean}")
  done
  mods+=(AllNCubicFiniteFrontier)
fi
for mod in "${mods[@]}"; do
  case "$mod" in FiniteDegree*|FiniteSquare*|FiniteBand*) rss=5650;; *) rss=7600;; esac
  timer=()
  case "$mod" in FiniteDegree45|FiniteDegree48) timer=(timeout --kill-after=1s 60s);; esac
  command=(./scripts/build_queue.sh python3 -B "$dir/limit_rss.py" "$rss"
    /usr/bin/time -f "$mod wall=%e rss_KiB=%M exit=%x" "${timer[@]}" lean
    -o "$dir/.olean_finite/$mod.olean" "$dir/$mod.lean")
  printf '+ %q ' "${command[0]}"
  printf '%q ' "${command[@]:1}"
  printf '\n'
  systemd-run --user --scope -q -p MemoryMax=5400M -p MemorySwapMax=0 "${command[@]}"
done
