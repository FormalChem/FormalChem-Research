#!/usr/bin/env bash
# Run only the most expensive contiguous section for each candidate.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2
run_python() {
  taskset -c 5-7 "${PYTHON:?set PYTHON to the project interpreter}" -B "$@"
}
mkdir -p .work
if [[ ${1:-} != --reuse-cover ]]; then
  for goal in 1.09985 1.105 1.115; do
    /usr/bin/time -v -o ".work/$goal.time" taskset -c 5-7 "$PYTHON" -B cover.py --goal "$goal" >".work/$goal.log"
  done
  /usr/bin/time -v -o .work/measure.time taskset -c 5-7 "$PYTHON" -B measure.py
fi
for goal in 1.09985 1.105 1.115; do
  run_python emit.py --goal "$goal" --batch 1
  bash build.sh M1HermiteTaylor "analysis-$goal"
  bash build.sh M1HermiteCertCommon "common-$goal"
  grep -q 'check.*does not depend on any axioms' ".work/common-$goal.log"
  if bash build.sh M1HermiteShard0 "shard-$goal"; then
    printf 'Complete numerical shard for %s. Check analytic bridge and resource limits before proceeding.\n' "$goal"
    break
  fi
  grep -q 'Exit status: 124' ".work/shard-$goal.time"
  if grep -Eq 'error:|depends on axioms:' ".work/shard-$goal.log"; then
    exit 1
  fi
done
bash build.sh audit audit
run_python record.py
