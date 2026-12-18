#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
track=attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100
python=${PY:-python3}
for goal in "$@"; do
  for d in 4 6 8 10; do
    log=$track/logs/${goal}_d$d
    /usr/bin/time -v -o "$log.time.log" "$python" -B "$track/cover/high_degree.py" "$d" "$goal" >"$log.log" 2>&1 &
    jobs_pid[$d]=$!
  done
  for d in 4 6 8 10; do wait "${jobs_pid[$d]}"; done
done
