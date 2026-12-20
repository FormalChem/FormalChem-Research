#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
track=attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100
python=${PY:-python3}
for d in 4 6 8 10; do
  /usr/bin/time -v -o "$track/logs/${1:-}replay$d.time.log" "$python" -B "$track/cover/replay.py" "$d" "$@" >"$track/logs/${1:-}replay$d.log" 2>&1 &
  jobs_pid[$d]=$!
done
for d in 4 6 8 10; do wait "${jobs_pid[$d]}"; done
