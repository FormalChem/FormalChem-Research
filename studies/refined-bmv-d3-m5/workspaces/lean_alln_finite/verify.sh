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
