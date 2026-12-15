#!/usr/bin/env bash
# Rebuild and axiom-audit the Track 5B R3 proof from source.
# Run from anywhere; paths are resolved from the repository root.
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
src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
root=$(git -C "$src" rev-parse --show-toplevel)
cd "$root"
base=Conjectures/RefinedBMV
obj="$base/lean_phase5_r3/.olean_r3"
mkdir -p -- "$obj"
export TMPDIR="$obj" PYTHONDONTWRITEBYTECODE=1
export CRNT_BUILD_SLOTS=2 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
export LEAN_PATH="$obj:$base/lean/.olean_ew"

source "$base/lean_alln_master/verify_source.sh"
exec > >(relative_log -a -- "$base/lean_phase5_r3/verification.log") 2>&1

modules=(
  Interfaces Energy Spectral Quadratic CompositionMoments CompositionTrace CompositionVariance
  WordSeries TraceSeries BinomialShift ContinuumBase ContinuumLimit
  QuadraticTrace GapMoments GapTrace GapQuadratic
  WordSwaps HilbertSchmidt FirstExit DyadicShells ShellStep MarkedTrace WordBound TailBound
  LocalTheorem
)

run_scoped() {
  local mem=$1 limit=$2
  shift 2
  systemd-run --user --scope -q -p MemoryMax="$mem" -p MemorySwapMax=0 \
    python3 -B "$base/lean_alln_finite/limit_rss.py" "$limit" "$@"
}

# Keep each sequential group in a single slot. Each Lean invocation has its
# own wall and resident-set measurement, in addition to the RSS watchdog.
build_group() {
  local mem=$1 limit=$2
  shift 2
  run_scoped "$mem" "$limit" ./scripts/build_queue.sh bash -euc '
    base=Conjectures/RefinedBMV/lean_phase5_r3
    LEAN_PATH=$(lake env printenv LEAN_PATH)
    export LEAN_PATH
    for name in "$@"; do
      printf "[build] %s %s MemoryMax=%s\n" "$(date -u +%FT%TZ)" "$name" "$0"
      /usr/bin/time -f "$name wall_s=%e rss_KiB=%M exit=%x" \
        lean -o "$base/.olean_r3/$name.olean" "$base/$name.lean"
    done
  ' "$mem" "$@"
}

# verify_axioms.sh enters the same two-slot queue internally. All statement
# checks include the frozen modules and therefore use the bridge memory limit.
audits=()
audit_module() {
  audits+=("$*")
}

echo "[phase5r3] start $(date -u +%FT%TZ)"
scan_lean_sources "$base/lean_phase5_r3"
sha256sum "$base"/lean_phase5_r3/*.lean "$base/lean_phase5_r3/verify.sh" "$base/lean_phase5_r3/audit_imports.py"

build_group 5200M 5800 FrozenMirror
build_group 7000M 7200 SpecDefeq
build_group 5200M 5800 "${modules[@]}"
build_group 7000M 7200 Phase5R3Master Phase5R3Spec

ns=RefinedBMV.Phase5R3
sp=$ns.Spec
exports=(target_r3_all_m localBound_all_m localE_all_m localL_all_m localC_all_m
  strict_finite strict_continuum trace_derivative zero_radius)
mappings=()
for name in "${exports[@]}"; do
  mappings+=("$ns.$name=$sp.$name")
done
audit_module Phase5R3Master "${mappings[@]}"
audit_module Interfaces \
  "$ns.localE_of_bound=$sp.localE_of_bound"
audit_module Energy \
  "$ns.energy_zero=$sp.energy_zero" \
  "$ns.strict_centered=$sp.strict_centered"
audit_module Spectral \
  "$ns.ball_iff=$sp.ball_iff" \
  "$ns.spectral_window=$sp.spectral_window"
audit_module Quadratic \
  "$ns.Dm_lower=$sp.Dm_lower"
audit_module CompositionMoments \
  "$ns.card_compositions=$sp.card_compositions" \
  "$ns.kappaKernel_perm=$sp.kappaKernel_perm" \
  "$ns.deltaKernel_perm=$sp.deltaKernel_perm"

python3 -B "$base/lean_phase5_r3/audit_imports.py" "${audits[@]}"

echo '[phase5r3] .olean_r3 artifact hashes'
sha256sum "$obj"/*.olean
echo '[phase5r3] .olean_r3 total size'
du -sb -- "$obj" | awk '{printf "total_bytes=%d total_MB=%.6f\n", $1, $1/1048576; if ($1 >= 80*1048576) exit 1}'
echo "[phase5r3] complete $(date -u +%FT%TZ)"
