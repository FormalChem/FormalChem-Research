#!/usr/bin/env bash
# Requires Python >= 3.10 and python-flint 0.9.0 (or pip and access to PyPI).
# PHASE4A_GENERATE_JOBS controls the number of independent convolution workers.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 PYTHONUTF8=1
exec python3 -B lean_alln_master/generate_all.py
