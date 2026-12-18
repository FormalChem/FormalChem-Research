#!/usr/bin/env bash
set -euo pipefail
phase="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$phase:$phase/../../../evidence/RefinedBMV/all_n_cubic_complete:$phase/../../../evidence/RefinedBMV/all_n_cubic_v3:$phase/../lean_alln/.olean_alln/python"

python3 -B "$phase/check_certificate.py" --candidate 20 4 400 90 \
  --output "$phase/certificate22_a20_initial.json"
python3 -B "$phase/refine_certificate.py" "$phase/certificate22_a20_initial.json" \
  "$phase/certificate22_a20.json" --strips
python3 -B "$phase/search_cutoffs.py" "$phase/certificate22_a20_initial.json" \
  "$phase/cutoff_scan_a20_wide.json" --low-k 340 --low-l 35
python3 -B "$phase/assemble_certificate.py" "$phase/certificate22_a20.json" \
  "$phase/cutoff_scan_a20_wide.json" "$phase/certificate_exact.json"
python3 -B "$phase/tighten_strips.py"
python3 -B "$phase/make_plan.py"
