#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cd "$(git -C "$here" rev-parse --show-toplevel)"
r=studies/refined-bmv-d3-m5/workspaces/lean_phase5_r5
export PATH="$HOME/.elan/bin:$PATH" PYTHONDONTWRITEBYTECODE=1
export CRNT_BUILD_SLOTS=3 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
export TMPDIR="$PWD/$r/.olean_r5"
mkdir -p "$TMPDIR"
export LEAN_PATH="$TMPDIR:$here/../lean_phase5_r3/.olean_r3:$here/../lean/.olean_ew:$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)"
source "$r"/../lean_alln_master/verify_source.sh
mem=5200
limit=5800
case $1 in
  --audit|QuarticTheorem|Phase5R5Master|Phase5R5Spec) mem=7000; limit=7200;;
esac
scope=()
if [[ $1 == --audit ]]; then
  shift
  command=(/usr/bin/time -f "$1 audit_wall_s=%e rss_KiB=%M exit=%x"
    ./scripts/verify_axioms.sh --statement-module Phase5R5Spec "$@")
  if [[ -n ${R5_AUDIT_CACHE:-} ]]; then
    scope=(-p MemoryHigh=5000M)
    mathlib=$(realpath .lake/packages/mathlib/.lake/build/lib/lean/Mathlib)
    command=(bwrap --dev-bind / / --ro-bind "$R5_AUDIT_CACHE" "$mathlib" "${command[@]}")
  fi
else
  command=(./scripts/build_queue.sh bash -euc '
    r=$0
    if [[ $1 == CertifiedRows ]]; then lean --version; fi
    for mod; do
      printf "[module] %s %s\n" "$(date -u +%FT%TZ)" "$mod"
      /usr/bin/time -f "$mod wall_s=%e rss_KiB=%M exit=%x" \
        lean -j1 -o "$r/.olean_r5/$mod.olean" "$r/$mod.lean"
    done' "$r" "$@")
fi
systemd-run --user --scope -q -p MemoryMax="${mem}M" -p MemorySwapMax=0 "${scope[@]}" \
  python3 -B "$r"/../lean_alln_finite/limit_rss.py "$limit" "${command[@]}" 2>&1 | relative_log
