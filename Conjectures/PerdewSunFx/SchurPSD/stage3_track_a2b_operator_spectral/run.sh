#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
# Same read-only libraries as WP-A2.
libs="${A2_LIBS:-}"
if [[ -d "$libs" ]]; then
    export PYTHONPATH="$libs${PYTHONPATH:+:$PYTHONPATH}"
fi
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2
limited=(taskset -c 0-4 /usr/bin/time -v prlimit --as=5905580032 -- python3 -B -u)
"${limited[@]}" run.py
"${limited[@]}" full_grid.py
