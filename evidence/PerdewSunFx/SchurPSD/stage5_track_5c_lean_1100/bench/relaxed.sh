#!/usr/bin/env bash
set -euo pipefail
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
track=attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
python=${PY:-python3}
"$python" -B "$track/cover/jet.py" relaxed
for r in 6 7; do
  bash "$track/build.sh" M1IntJetD4R${r}G1115 M1IntJetD6R${r}G1115 M1IntJetD4R${r}G1105 M1IntJetD6R${r}G1105 &
  jobs_pid[$r]=$!
done
for r in 6 7; do wait "${jobs_pid[$r]}"; done
