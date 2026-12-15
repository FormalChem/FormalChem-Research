#!/usr/bin/env bash
set -euo pipefail
# --- repository location and harness preflight (cwd-independent) ---
_self_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
_root="$(git -C "$_self_dir" rev-parse --show-toplevel 2>/dev/null || (cd "$_self_dir/../../.." && pwd -P))"
if [ ! -f "$_root/scripts/verify_axioms.sh" ]; then
  echo "error: this standalone verification workspace requires scripts/verify_axioms.sh, which is not bundled in this archive; see README.md ('Repository layout and build scope')." >&2
  exit 2
fi
cd "$(git rev-parse --show-toplevel)"
dir=Conjectures/RefinedBMV/lean_alln_finite
export CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
export TMPDIR="$PWD/$dir/.olean_finite"
export LEAN_PATH="$TMPDIR:$PWD/$dir/../lean_alln/.olean_alln:$PWD/$dir/../lean/.olean_ew"
mkdir -p "$TMPDIR"
if (( $# > 0 )); then
  mods=("$@")
else
  mods=(AllNCubicFiniteFrontier FiniteArithmetic PackedGapSound FormSound EulerForms KernelForms FiniteChecks FiniteReduction BandedArithmetic BandedSound)
  for src in "$dir"/FiniteDegree*.lean "$dir"/FiniteBand*.lean; do
    name=${src##*/}
    mods+=("${name%.lean}")
  done
fi
for mod in "${mods[@]}"; do
  mapfile -t names < <(python3 -B - "$dir/$mod.lean" <<'PY'
from pathlib import Path
import re, sys
ns = []
for line in Path(sys.argv[1]).read_text().splitlines():
    if match := re.match(r'^namespace (\S+)', line):
        ns.append(match[1])
    elif line.startswith('end ') and ns and line.split()[1] == ns[-1]:
        ns.pop()
    elif match := re.match(r'^theorem ([\w.]+)', line):
        print('.'.join([*ns, match[1]]))
PY
)
  for ((start=0; start<${#names[@]}; start+=12)); do
    group=("${names[@]:start:12}")
    printf '+ ./scripts/verify_axioms.sh %s' "$mod"
    printf ' %s' "${group[@]}"
    printf '\n'
    systemd-run --user --scope -q -p MemoryMax=5400M -p MemorySwapMax=0 python3 -B "$dir/limit_rss.py" 7950 \
      /usr/bin/time -f "$mod audit_wall=%e rss_KiB=%M exit=%x" ./scripts/verify_axioms.sh "$mod" "${group[@]}"
  done
done
