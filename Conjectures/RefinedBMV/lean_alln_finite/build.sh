#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
dir=Conjectures/RefinedBMV/lean_alln_finite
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
