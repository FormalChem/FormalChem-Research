#!/usr/bin/env bash
# PY points to the Python interpreter in the SDP venv. Run from any directory.
set -euo pipefail
cd "$(dirname "$0")"
: "${PY:=python3}"
mkdir -p .work
export TMPDIR="$PWD/.work" PYTHONDONTWRITEBYTECODE=1 CRNT_BUILD_SLOTS=8
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2
ulimit -v 4500000
taskset -pc 0-2 $$ >/dev/null
run() {
    local label=$1
    shift
    /usr/bin/time -f '%e %M' -o ".work/$label.time" "$@" 2>&1 | tee ".work/$label.log"
}
build() {
    run ext_build g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -pthread verify_extended.cpp -o .work/verify_extended
    run ref_build g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -pthread ../m1_cert_10938/verify_m1_mellin.cpp -o .work/verify_m1_mellin
}
prototype() { run prototype "$PY" -B certify_extended.py prototype; }
primal() { run primal "$PY" -B primal.py; }
price() { run "$1" timeout 1200 taskset -c 0-2 "$PY" -B search.py "$1"; }
repair() { run "$1_repair" "$PY" -B repair.py "$1"; }
canonical() {
    run compatible_verify "$PY" -B ../m1_cert_10938/certify_m1_mellin.py compatible.json --verify .work/verify_m1_mellin
}
extended() { run extended_verify "$PY" -B certify_extended.py extended.json; }
refined() { run refined_verify "$PY" -B certify_extended.py extended_refined.json; }
case "${1:-verify}" in
    verify) build; prototype; primal; canonical; extended; refined ;;
    regenerate)
        build; prototype; primal
        price compatible; repair compatible; canonical
        price extended; repair extended; extended
        run refine "$PY" -B refine.py
        cp .work/refined.json extended_refined.json
        refined
        "$PY" -B assemble.py ;;
    build) build ;;
    canonical) canonical ;;
    extended) extended; refined ;;
    fit-compatible) repair compatible; canonical ;;
    fit-extended) price extended; repair extended; extended ;;
    *) echo "expected verify, regenerate, build, canonical, extended, fit-compatible or fit-extended" >&2; exit 2 ;;
esac
