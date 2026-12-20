#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$(git -C "$SCRIPT_DIR" rev-parse --show-toplevel)"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2
if [[ -z "${MATH_VENV_PYTHON:-}" ]]; then
  root=$(pwd -P)
  while [[ "$root" != / && ! -x "$root/tools/math-cert-venv/bin/python" ]]; do
    root=$(dirname "$root")
  done
  MATH_VENV_PYTHON="$root/tools/math-cert-venv/bin/python"
fi
"$MATH_VENV_PYTHON" -B "$SCRIPT_DIR/replay.py"
