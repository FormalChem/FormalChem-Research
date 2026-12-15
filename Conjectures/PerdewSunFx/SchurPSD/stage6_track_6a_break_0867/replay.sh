#!/usr/bin/env bash
set -euo pipefail
cd -P -- "$(dirname -- "$0")"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
mode=${1:-verify}
case "$mode" in
    issue|verify|issue-fallback) ;;
    *) echo 'Usage: bash replay.sh [verify|issue|issue-fallback]' >&2; exit 2 ;;
esac

# Prefer an explicit Python. For an in-place replay locate the installed
# math environment by walking ancestors, without importing repository code.
python=${MATH_VENV_PYTHON:-${PY:-}}
if [[ -z "$python" ]]; then
    dir=$PWD
    while [[ "$dir" != / ]]; do
        if [[ -x "$dir/tools/math-cert-venv/bin/python" ]]; then
            python=$dir/tools/math-cert-venv/bin/python
            break
        fi
        dir=$(dirname -- "$dir")
    done
fi
python=$(command -v "${python:-python3}")
[[ "$python" = /* ]] || python="$PWD/$python"
src=$PWD
mkdir -p .work
run=$(mktemp -d "$src/.work/replay.XXXXXXXX")
trap 'if [[ $? == 0 ]]; then rm -rf -- "$run"; else echo "Evidence retained in $run" >&2; fi' EXIT
cp -- verify_m1_laguerre.cpp audit_0867.py primal_shell.py "$run/"
if [[ "$mode" == verify ]]; then cp -- summary.json "$run/"; fi
if [[ "$mode" != issue-fallback && -f record_cert_0867.json ]]; then
    cp -- record_cert_0867.json "$run/"
fi
if [[ -d failed_candidates ]]; then
    mkdir "$run/failed_candidates"
    cp -- failed_candidates/*.json "$run/failed_candidates/"
fi
cd -- "$run"
export TMPDIR=$run
BIN=./verify_m1_laguerre
g++ -O3 -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off -pthread verify_m1_laguerre.cpp -o "$BIN"
"$python" -E -s -B audit_0867.py "$mode"
if [[ "$mode" != verify ]]; then cp -- computed.json "$src/summary.json"; fi
