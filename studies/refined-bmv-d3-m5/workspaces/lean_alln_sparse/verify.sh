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
src=studies/refined-bmv-d3-m5/workspaces/lean_alln_sparse
source studies/refined-bmv-d3-m5/workspaces/lean_alln_master/verify_source.sh
exec > >(relative_log -a "$src/verification.log") 2>&1
scan_lean_sources "$src"
mode=${1:-all}
shift || true
run_started=$SECONDS
echo "[sparse] mode=$mode roots=${*:-default} start=$(date -u +%FT%TZ) jobs=1 threads=1"
ns=RefinedBMV.AllNCubic.Interior
audit() {
  PHASE4A_MEMORY_MIB=${PHASE4A_MEMORY_MIB:-4350} bash "$src/check.sh" --audit Phase4ASparse "$ns".phase4a_{represents,vanish,rectangle,betaStrip,qStrip,qChart,qChart_coeff}
}
if [[ "$mode" == audit ]]; then audit; exit; fi
obj="$src/.olean_sparse"
mkdir -p "$obj"
order=$(mktemp "$obj/order.XXXXXXXX")
finish_verification() {
  local status=$?
  rm -f "$order"
  echo "[sparse] mode=$mode finish=$(date -u +%FT%TZ) wall=$((SECONDS-run_started))s exit=$status"
}
trap finish_verification EXIT
python3 -B - "$src" "$mode" "$@" > "$order" <<'PY'
import os
import re
import subprocess
import sys
from pathlib import Path

src,mode,*names=sys.argv[1:]
files={p.stem:p for p in Path(src).glob('*.lean')}
if names:
    roots=names
elif mode=='all':
    roots=sorted(files)
elif mode=='identities':
    roots=['Phase4AIdentitySlices']
elif mode=='rectangle':
    roots=['Phase4AIndexedReceipts','Phase4AZeroChecked','Phase4ARectangle']
elif mode=='low':
    roots=['Phase4ALowCorners','Phase4ALowVanish']
elif mode=='strips':
    roots=['Phase4AGapComplete','Phase4ABetaComplete']
elif mode=='charges':
    roots=sorted(n for n in files if re.fullmatch(r'Phase4A(BetaCharges|GapCharges|StripAxes)\d+',n))
elif mode=='words':
    roots=['Phase4AZeroChecked']+sorted(n for n in files if n.startswith('Phase4AWordsSliced') and 'At' not in n)
elif mode=='semantic':
    roots=['Phase4ARepresentation','Phase4ARectangle','Phase4ALowAssembly','Phase4AStripAssembly','Phase4ASparse']
else:
    sys.exit(f'unknown build mode {mode!r}')
if os.environ.get('PHASE4A_FORCE_REBUILD','0')!='1':
    subprocess.run([sys.executable,'-B',str(Path(src)/'build_order.py'),src,*roots],check=True)
    sys.exit(0)
done=set();active=set()
def visit(m):
    if m in done: return
    if m in active: raise ValueError(f'import cycle at {m}')
    active.add(m)
    with files[m].open() as f:
        for line in f:
            if line.startswith('import '):
                for dep in line[7:].split():
                    if dep in files: visit(dep)
            elif line.strip() and not line.startswith('--'):
                break
    active.remove(m)
    done.add(m)
    print(m)
for name in roots: visit(name)
PY
export PHASE4A_STOP_ON_ERROR=1
batch=()
memory=''
flush() {
  if (( ${#batch[@]} )); then
    PHASE4A_MEMORY_MIB=$memory bash "$src/check.sh" "${batch[@]}"
    batch=()
  fi
}
while read -r m; do
  case "$m" in
    Phase4ASparse|Phase4A*TargetLayout|Phase4AJet*Groups|Phase4A*Complete|Phase4A*Strip[0-9]*)
      flush
      PHASE4A_MEMORY_MIB=${PHASE4A_IMPORT_MEMORY_MIB:-4000} bash "$src/check.sh" "$m"
      continue;;
  esac
  case "$m" in
    PackedIdentity|Sliced*|QChartPart*|Phase4AWordsSliced*|Phase4AIdentitySlices) limit=5100;;
    *) limit=${PHASE4A_MEMORY_MIB:-4350};;
  esac
  if [[ "$memory" != "$limit" ]]; then flush; memory=$limit; fi
  batch+=("$m")
  if (( ${#batch[@]} >= 8 )); then flush; fi
done < "$order"
flush
if [[ "$mode" == all ]]; then audit; fi
