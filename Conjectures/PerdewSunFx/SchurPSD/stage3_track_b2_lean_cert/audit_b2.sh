#!/usr/bin/env bash
# verify_axioms.sh calls the repository queue itself.
set -euo pipefail
root=$PWD
base=$(cd "$(dirname "$0")" && pwd)
export CRNT_BUILD_SLOTS=2 CRNT_LAKE_JOBS=2 CRNT_LEAN_THREADS=2
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2
export TMPDIR="$base/.work" LC_ALL=C
if [[ "${B2_REPLAY:-0}" == 1 ]]; then export TMPDIR="$base/.work/replay"; fi
cd "$TMPDIR"
export LEAN_PATH="$PWD:$(cat path)"
for m in "$@"; do
    src="$base/../lean/PerdewSunSchurPSD/$m.lean"
    prefix=PerdewSunSchurPSD.MellinInterval
    case "$m" in
        M1MellinShardActive) prefix+=.Low;;
        M1MellinCertDataGaussian) prefix=PerdewSunSchurPSD.GaussianData;;
        M1MellinCertDataGaussianReal) prefix=PerdewSunSchurPSD.GaussianFallback;;
        M1MellinCertified) prefix=PerdewSunSchurPSD;;
    esac
    mapfile -t names < <(awk -v p="$prefix" '/^theorem /{print p "." $2}' "$src")
    if (( ${#names[@]} > 0 )); then
        /usr/bin/time -v -o "$m.audit.time" taskset -c 10-17 "$root/scripts/verify_axioms.sh" \
            "PerdewSunSchurPSD.$m" "${names[@]}" >"$m.audit.log" 2>&1 || {
            head -12 "$m.audit.log"; exit 1; }
        tail -1 "$m.audit.log"
    fi
done
