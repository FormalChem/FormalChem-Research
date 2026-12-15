#!/usr/bin/env bash
# Run from the repository root with the original modules and WP-B1 already built.
# No numerical search, C++ or external input is needed for the Lean builds.
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
export CRNT_BUILD_SLOTS=2 CRNT_LAKE_JOBS=2 CRNT_LEAN_THREADS=2
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
fallback=(M1MellinCertDataGaussian M1MellinCertDataGaussianReal M1MellinCertified)
interval=(M1MellinCertDataCore M1MellinCertDataExp M1MellinCertDataTrig M1MellinCertDataRadial
    M1MellinInterval M1MellinCertDataAPI M1MellinCertDataLow M1MellinShardActive)
case "${1:-all}" in
    fallback) modules=("${fallback[@]}");;
    interval) modules=("${interval[@]}");;
    all) modules=("${fallback[@]}" "${interval[@]}");;
    *) echo "Usage: bash $0 [fallback|interval|all]" >&2; exit 2;;
esac
export B2_REPLAY=1 TMPDIR="$base/.work/replay"
mkdir -p "$TMPDIR"
taskset -c 10-17 ./scripts/build_queue.sh /usr/bin/time -v -o "$TMPDIR/${1:-all}.time" \
    bash -ec 'base=$1; shift
        lake env printenv LEAN_PATH > "$TMPDIR/path"
        for m in "$@"; do bash "$base/compile_one.sh" "$m"; done' _ "$base" "${modules[@]}"
bash "$base/audit_b2.sh" "${modules[@]}"
