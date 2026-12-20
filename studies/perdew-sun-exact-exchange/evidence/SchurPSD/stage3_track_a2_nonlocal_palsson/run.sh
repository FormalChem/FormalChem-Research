#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
# Reuse the same read-only SciPy wheel directory as beyond_schur_attack.
libs="${A2_LIBS:-}"
if [[ -d "$libs" ]]; then
    export PYTHONPATH="$libs${PYTHONPATH:+:$PYTHONPATH}"
fi
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2
limited=(taskset -c 3-5 /usr/bin/time -v prlimit --as=5905580032 -- python3 -B)
"${limited[@]}" run.py "$@"
"${limited[@]}" refine.py
"${limited[@]}" joint3d.py
"${limited[@]}" witness.py
