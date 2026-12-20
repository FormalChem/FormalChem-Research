#!/usr/bin/env bash
set -euo pipefail
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
track=attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100
python=${PY:-python3}
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
for goal in "$@"; do
  for d in 4 6 8 10; do
    name=$("$python" -B "$track/cover/shard.py" "$d" "$goal")
    bash "$track/build.sh" "$name" &
    jobs_pid[$d]=$!
  done
  for d in 4 6 8 10; do wait "${jobs_pid[$d]}"; done
done
