#!/usr/bin/env bash
set -euo pipefail
cd -P -- "$(dirname -- "$0")"
mkdir -p .work
export TMPDIR="$PWD/.work"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 RAYON_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
export PATH="$HOME/.elan/bin:$PATH"
if [[ -z "${PY:-}" ]]; then
    base="$PWD"
    while [[ ! -x "$base/tools/math-cert-venv/bin/python" && "$base" != / ]]; do
        base=$(dirname -- "$base")
    done
    PY="$base/tools/math-cert-venv/bin/python"
fi
case "${1:-record}" in
    offline)
        g++ -std=c++17 -O3 -frounding-math -fno-fast-math -ffp-contract=off -pthread \
            ../stage5_track_5a_push/verify_m1_laguerre.cpp -o .work/verify
        "$PY" -B compress.py screen > .work/screen.log
        "$PY" -B compress.py combine > .work/combine.log
        "$PY" -B compress.py replay
        "$PY" -B extract.py loose tight590 ultra
        "$PY" -B audit.py
        "$PY" -B audit.py ultra
        "$PY" -B bern.py loose tight590 ultra
        "$PY" -B operations.py loose tight590 ultra
        ;;
    lean)
        "$PY" -B shard.py BenchShard 6 256 spread
        "$PY" -B measure.py BenchShard
        "$PY" -B dct_shard.py tight590 TightDCT 90 8 1
        "$PY" -B dct_shard.py tight590 TightHeavy 0 1 0
        "$PY" -B dct_shard.py loose LooseDCT 120 4 1
        "$PY" -B dct_shard.py ultra UltraDCT 90 8 1
        "$PY" -B anchors_probe.py Anchor384 384
        for goal in 1115 10999; do
            "$PY" -B jets.py "$goal" "Jet$goal"
            "$PY" -B vector.py "$goal" "Vec$goal"
        done
        "$PY" -B vector.py 10999 VecBatch 8
        "$PY" -B vector.py 10999 VecPairs 8 2
        "$PY" -B vector.py 10999 VecFour 8 4
        for stem in TightDCT TightHeavy LooseDCT UltraDCT Jet1115 Jet10999 Split1115 Split10999 Vec1115 Vec10999 VecBatch VecPairs VecFour Anchor384; do
            "$PY" -B measure.py "$stem"
        done
        ;;
    record) "$PY" -B record.py ;;
    *) exit 2 ;;
esac
