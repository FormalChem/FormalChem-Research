#!/usr/bin/env bash
# Rebuild and audit the all-degree analytic and zero-center proof from source.
# Paths are resolved from this script's own directory, so it may be run from any cwd.
# The individual integer checks are independent.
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
src="$ROOT/studies/refined-bmv-d3-m5/workspaces/lean_alln"
obj="$src/.olean_alln"
mkdir -p "$obj"
export CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
export LEAN_PATH="$obj:$src/../lean/.olean_ew"
export TMPDIR="$obj" PYTHONDONTWRITEBYTECODE=1
LEAN_PATH="$(./scripts/build_queue.sh lake env printenv LEAN_PATH)"
export LEAN_PATH
python3 -B "$src/generate_prefix.py"
modules=(
  AllNCubicCore AllNCubicMoments MomentDominance RoundedBernstein OrderedGapBridge PackedGap
  BoundaryGap BoundaryFiniteChecks BoundaryUniformForm ZeroCenterReduction
  InteriorCalculus ExponentialPolynomial InteriorGeometry InteriorForm InteriorProfile
  AllNCubicAnalytic BoundarySparseData BoundaryTerms BoundaryRateTable
  BoundaryRateOps BoundaryPrefixData BoundaryProductCheck BoundaryRateChecks
  BoundarySparse BoundaryRates BoundaryExpansion BoundaryTail BoundaryTailData
  BoundaryPrefixSound BoundaryTailProof BoundaryUniformCertificate
)
for ((order=0; order<400; order+=5)); do
  if (( order >= 235 )); then
    for ((k=order;k<order+5;k++)); do modules+=("BoundaryRow$k"); done
  fi
  printf -v name 'BoundaryPrefix%03d' "$order"
  modules+=("$name")
done
modules+=(BoundaryPrefixChecks AllNCubicBoundary)
for m in "${modules[@]}"; do
  input="$src/$m.lean"
  [[ -f "$input" ]] || input="$obj/$m.lean"
  case "$m" in
    BoundaryTerms|BoundarySparseData|BoundaryRateTable|BoundaryRateOps|BoundaryPrefixData|BoundaryProductCheck|BoundaryRateChecks|BoundaryPrefix[0-9]*|BoundaryRow*|BoundaryPrefixChecks|BoundaryTailData) mem=4600;;
    *) mem=7400;;
  esac
  echo "+ ./scripts/build_queue.sh lean -M$mem -o $obj/$m.olean $input"
  systemd-run --user --scope -q -p MemoryMax=5G -p MemorySwapMax=0 ./scripts/build_queue.sh \
    python3 -B "$src/limit_rss.py" /usr/bin/time -f 'wall=%e rss_kib=%M exit=%x' lean "-M$mem" -o "$obj/$m.olean" "$input" 2>&1 | tee "$obj/$m-build.log"
done
for m in "${modules[@]}"; do
  ALLN_RSS_LIMIT_MIB=7970 systemd-run --user --scope -q -p MemoryMax=5G -p MemorySwapMax=0 \
    python3 -B "$src/limit_rss.py" bash "$src/audit.sh" "$m" 2>&1 | tee "$obj/audit-$m.log"
done
python3 -B "$src/capture_verification.py"
