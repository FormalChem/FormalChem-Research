#!/usr/bin/env bash
set -euo pipefail
cd -P -- "$(dirname -- "$0")"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 RAYON_NUM_THREADS=2
export PYTHONDONTWRITEBYTECODE=1
ulimit -v 8050000
mkdir -p .work
export TMPDIR="$PWD/.work"
pick_python() {
    local -a candidates
    local candidate dir=.
    if [[ -n "${PY:-}" ]]; then
        candidates=("$PY")
    else
        candidates=(.venv/bin/python python3 python)
        while [[ ! "$dir" -ef "$dir/.." ]]; do
            candidates+=("$dir/tools/math-cert-venv/bin/python")
            dir="$dir/.."
        done
    fi
    for candidate in "${candidates[@]}"; do
        if command -v "$candidate" >/dev/null 2>&1 &&
           "$candidate" -B -c 'from flint import arb, acb, arb_mat, acb_mat, ctx' >/dev/null 2>&1; then
            PY=$candidate
            return
        fi
    done
    echo 'Set PY to a Python 3.10+ interpreter with python-flint.' >&2
    exit 2
}
build() {
    g++ -O3 -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off -pthread \
        verify_m1_laguerre.cpp -o .work/verify_m1_laguerre
}
case "${1:-verify}" in
    verify|issue)
        pick_python
        build
        "$PY" -B replay.py "${1:-verify}" 2>&1 | tee .work/replay.log
        ;;
    build) build ;;
    *) echo 'expected verify, build or issue' >&2; exit 2 ;;
esac
