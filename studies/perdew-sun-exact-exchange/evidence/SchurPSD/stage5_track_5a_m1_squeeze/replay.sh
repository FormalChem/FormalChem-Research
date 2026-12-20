#!/usr/bin/env bash
# Run from any directory. Override PY with a compatible math-cert interpreter.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 RAYON_NUM_THREADS=2
export PYTHONDONTWRITEBYTECODE=1
: "${PY:=python3}"
if [[ ! -x "$PY" ]]; then
    PY=python3
fi
mkdir -p .work
export TMPDIR="$PWD/.work"
ulimit -v 8100000
run() {
    local step=$1
    shift
    /usr/bin/time -f '%e %M' -o ".work/$step.time" "$@" 2>&1 | tee ".work/$step.log"
}
build() {
    run build g++ -std=c++17 -O3 -frounding-math -fno-fast-math -ffp-contract=off -pthread \
        verify_m1_laguerre.cpp -o .work/verify_m1_laguerre
}
case "${1:-verify}" in
    verify|issue)
        build
        run replay "$PY" -B replay.py "${1:-verify}"
        ;;
    build) build ;;
    search-dual)
        # Optional third argument is a directory containing priced.npz and pricing.log.
        run search "$PY" -B dual_search.py "${2:-80}" "${@:3}"
        run fit "$PY" -B refine.py .work/priced.npz .work/candidate.json
        run candidate "$PY" -B certify_laguerre.py verify .work/candidate.json
        ;;
    search-primal) run primal_search "$PY" -B primal_search.py ;;
    *) echo 'expected verify, build, issue, search-dual or search-primal' >&2; exit 2 ;;
esac
