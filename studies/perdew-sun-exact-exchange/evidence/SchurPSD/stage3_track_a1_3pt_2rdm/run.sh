#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD"
export PYTHONPATH="${PYTHONPATH_A1:-${PYTHONPATH:-}}"
ulimit -v 5770000
PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 \
  taskset -c 0-2 /usr/bin/time -v python3 -B -u run.py
if [ "${A1_OMIT_ENDPOINT:-0}" != 1 ]; then
  PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 \
    taskset -c 0-2 /usr/bin/time -v python3 -B -u exact_marks.py
fi
