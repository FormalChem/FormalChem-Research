#!/usr/bin/env bash
set -euo pipefail
phase="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
obj="$phase/.olean_bench"
mkdir -p "$obj"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$phase:$phase/../../../evidence/RefinedBMV/all_n_cubic_complete:$phase/../../../evidence/RefinedBMV/all_n_cubic_v3:$phase/../lean_alln/.olean_alln/python"
case "${1:-identity}" in
  identity)
    python3 -B "$phase/generate_identity_sliced.py"
    python3 -B "$phase/generate_q_chart.py"
    pieces=()
    for s in "$obj"/SlicedR[3-6]Part*.lean; do
      m=${s##*/}
      pieces+=("${m%.lean}")
    done
    bash "$phase/run_lean.sh" PackedIdentity SlicedFactors SlicedR0 SlicedR1 SlicedR2 \
      "${pieces[@]}" SlicedR7 SlicedR8 SlicedR9 QChartPart0 QChartPart1 QChartPart2 QChartPart3
    ;;
  merged)
    bash "$phase/run_lean.sh" PackedIdentity PackedLiteral FactoredSeries SharedAxis
    python3 -B "$phase/generate_series.py"
    python3 -B "$phase/generate_dyadic_box.py" --merged
    python3 -B "$phase/generate_dyadic_box.py" --merged --degree 36 --l 58
    python3 -B "$phase/generate_strip_charges.py"
    bash "$phase/run_lean.sh" MergedBoxData MergedBoxExpected MergedBoxRows MergedBoxHybrid
    bash "$phase/run_lean.sh" MergedD36BoxData MergedD36BoxExpected MergedD36BoxRows
    bash "$phase/run_lean.sh" CoupledStripBeta CoupledStripGap PackedSound
    ;;
  strips)
    bash "$phase/run_lean.sh" PackedIdentity PackedLiteral FactoredSeries SharedAxis
    python3 -B "$phase/generate_series.py" --merged
    python3 -B "$phase/generate_series.py" --merged --reverse --k 14
    python3 -B "$phase/prepare_f2.py" --prefix MergedBeta --values "$obj/merged_series_exact_inputs.json"
    python3 -B "$phase/prepare_f2.py" --prefix MergedGap --values "$obj/merged_q_series_exact_inputs.json"
    python3 -B "$phase/prepare_direct_strip.py"
    mapfile -t beta < "$obj/MergedBetaFactored_modules.txt"
    mapfile -t gap < "$obj/MergedGapFactored_modules.txt"
    bash "$phase/run_lean.sh" "${beta[@]}"
    ready=()
    for m in "${gap[@]}"; do
      if [[ "$m" != MergedGapFactoredppCheck && "$m" != MergedGapFactorednegativeCheck ]]; then
        ready+=("$m")
      fi
    done
    bash "$phase/run_lean.sh" "${ready[@]}" MergedGapFactoredppDirectCheck MergedGapFactorednegativeDirectCheck
    python3 -B "$phase/generate_strip_charges.py"
    bash "$phase/run_lean.sh" CoupledStripBeta CoupledStripGap
    ;;
  series)
    bash "$phase/run_lean.sh" PackedIdentity PackedLiteral FactoredSeries
    python3 -B "$phase/generate_series.py"
    python3 -B "$phase/generate_series.py" --reverse --k 14
    python3 -B "$phase/prepare_f2.py"
    python3 -B "$phase/prepare_f2.py" --prefix Gap --values "$obj/q_series_exact_inputs.json"
    python3 -B "$phase/generate_f2_box.py"
    python3 -B "$phase/generate_dyadic_box.py"
    python3 -B "$phase/prepare_dyadic_stages.py"
    for file in BetaFactored_modules GapFactored_modules DyadicStages_data DyadicStages_f3 DyadicStages_f1; do
      mapfile -t modules < "$obj/$file.txt"
      if [[ "$file" == DyadicStages_data ]]; then
        bash "$phase/run_lean.sh" DyadicBoxData DyadicBoxExpected
      fi
      bash "$phase/run_lean.sh" "${modules[@]}"
    done
    bash "$phase/run_lean.sh" F2BoxData F2BoxPart0 F2BoxPart1
    ;;
  *)
    printf 'usage: bash %s [identity|merged|strips|series]\n' "$0" >&2
    exit 2
    ;;
esac
python3 -B "$phase/make_plan.py"
