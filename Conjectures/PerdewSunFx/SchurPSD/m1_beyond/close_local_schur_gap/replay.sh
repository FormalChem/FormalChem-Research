#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export TMPDIR="$PWD"
ulimit -v 12000000
p() { taskset -c 0,1 python3 -B -u "$@"; }
case "${1:-verify}" in
verify)
    p certify_direction.py
    p certify_marginal.py
    p certify_symbol.py
    p certify_tail.py
    ;;
search)
    p solve.py --rounds 16 --hi 1500000 --tag coarse > coarse.log
    p solve.py --hi 1500000 --seed coarse.npz --rounds 5 --tag continued > continued.log
    p transfer.py continued_crossing.npz --holdout --tag unrestricted > unrestricted.log
    p solve.py --analytic --h .0625 --ds .125 --rich 1 --order 8 --rn 310 --hi 1500000 --seed continued.npz --rounds 7 --tag fine > fine.log
    p diagnose.py > diagnose.log
    p gaussian_modes.py > gaussian.log
    p certify_direction.py > direction.log
    p certify_marginal.py > marginal.log
    p certify_symbol.py > symbol.log
    p certify_tail.py > tail.log
    p transfer.py continued_crossing.npz --two-gaussian --warm unrestricted.npz --holdout --tag gaussian_transfer > gaussian_transfer.log
    p solve.py --h .0625 --ds .25 --order 8 --rn 550 --hi 1500000 --analytic --seed continued.npz --rounds 0 --tag quadrature_refit > quadrature_refit.log
    p refine.py > fine_refined.log
    p priced.py > priced.log
    p transfer.py fine_priced.npz --two-gaussian --warm gaussian_transfer.npz --holdout --tag fine_transfer > fine_transfer.log
    p price_gaussians.py > extra_gaussians.log
    p all_fine.py > all_fine.log
    p record.py > RESULT.txt
    ;;
*) exit 2 ;;
esac
