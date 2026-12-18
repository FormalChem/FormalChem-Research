#!/usr/bin/env bash
set -euo pipefail
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
track=attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100
export PY=${PY:-python3}
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
goals=(1.0999 1.105 1.115)
case "${1:-offline}" in
  generate)
    bash "$track/cover/run.sh" "${goals[@]}"
    bash "$track/cover/smaller.sh"
    /usr/bin/time -v -o "$track/logs/prune.time.log" "$PY" -B "$track/cover/prune.py" >"$track/logs/prune.log"
    ;;
  offline)
    bash "$track/cover/replay.sh"
    bash "$track/cover/replay.sh" rank6
    bash "$track/cover/fixed.sh"
    ;;
  lean)
    for script in witness edge anchors jet; do "$PY" -B "$track/cover/$script.py"; done
    bash "$track/build.sh" M1IntCore M1IntBernstein M1IntExp M1IntJet M1IntAnchors
    bash "$track/bench/real.sh" "${goals[@]}"
    "$PY" -B "$track/cover/controls.py"
    "$PY" -B "$track/cover/facts.py"
    bash "$track/build.sh" M1IntJetD4 M1IntJetD6 M1IntJetD8 M1IntJetD10 \
      M1IntWitness M1IntBernsteinReal M1IntExpReal M1IntJetReal M1IntTaylor \
      M1IntTailData M1IntTail M1IntEdge M1IntControls M1IntCentres M1IntSoundness
    bash "$track/bench/relaxed.sh"
    "$PY" -B "$track/cover/jet.py" largest
    bash "$track/build.sh" M1IntJetD6R7G10999 M1IntJetD8R7G10999
    "$PY" -B "$track/cover/extra_rows.py"
    bash "$track/build.sh" M1IntSampleRows
    bash "$track/bench/audit.sh"
    ;;
  record)
    "$PY" -B "$track/record.py"
    ;;
  *) exit 2 ;;
esac
