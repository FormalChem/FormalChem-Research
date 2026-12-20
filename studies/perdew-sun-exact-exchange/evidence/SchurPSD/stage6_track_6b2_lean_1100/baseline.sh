#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$(git -C "$SCRIPT_DIR" rev-parse --show-toplevel)"
base="${SCRIPT_DIR%/*}"
lean_dir="$PWD/studies/perdew-sun-exact-exchange/workspaces/SchurPSD/lean"
work="$SCRIPT_DIR/.work"
mkdir -p "$work"
export TMPDIR="$work"
export CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
BASELINE_TMP="$(mktemp -d)"
trap 'rm -rf -- "$BASELINE_TMP"' EXIT
bash "$lean_dir/verify_all.sh" --log "$BASELINE_TMP/verify_all_baseline.log"
grep -Fx 'PASS: total 402/402 across 34 modules' "$BASELINE_TMP/verify_all_baseline.log"
git diff --exit-code 1d9ba43c086435671125f7d092ada29fff314f7b -- \
  "$lean_dir/PerdewSunSchurPSD" "$lean_dir/verify_all.sh" \
  lakefile.toml lean-toolchain scripts/verify_axioms.sh scripts/build_queue.sh \
  "$base/m1_all_density" "$base/m1_beyond" "$base/m1_cert_10938" "$base/m1_push_1174" \
  "$base/m2_ueg" "$base/m3_n2" "$base/track_a_proj_wigner" \
  "$base/stage3_*" "$base/stage4_*" "$base/stage5_*"
printf '%s\n' 'PASS: locked baseline diff'
