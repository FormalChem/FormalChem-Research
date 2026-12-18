"""Collect actual solver and certificate outputs in a plain-text results file."""
import json
from pathlib import Path
import numpy as np

def main():
    print("verdict = PARTIAL\nC_PS = 1.09243721447384")
    print("unrestricted_continuum_gap_closed = false")
    print("new_feasible_primal_above_target = false\nnew_continuum_dual_below_target = false")
    print("referenced_certified_lower = 1.091817185784803631 (reference RESULT.txt, not reverified here)")
    print("pre_crossing_verified_H", Path("direction.log").read_text().splitlines()[-1])
    print("pre_crossing_verified_rescaling",Path("marginal.log").read_text().splitlines()[-1])
    print("pre_crossing_verified_symbol",Path("symbol.log").read_text().splitlines()[1])
    if Path("combined_transfer.npz").is_file():
        print("combined_pointwise_floating_dual =",float(np.load("combined_transfer.npz")["dual"]))
    print("external_dual_comparator = 1.093536 (task input; certificate not inspected)")
    print("referenced_certified_upper = 1.095257300637700948 (reference RESULT.txt, not reverified here)")
    print("\n[Matched objectives for sampled, dictionary-restricted LPs; floating point]")
    for name in ('coarse','continued_crossing','continued','quadrature_refit','fine','fine_refined'):
        src=np.load(name+'.npz')
        trace=json.loads(str(src['trace']))
        kw=json.loads(str(src['kw']))
        print(name,'h',kw['h'],'label_spacing',kw['ds'],'radial_dictionary_level',kw['rich'],'first',trace[0]['energy'],'last',json.dumps(trace[-1]))
    print("coarse label A,E used Gaussian quadrature; quadrature_refit and fine use analytic hat moments")
    print("all angular slices are continuous piecewise linear w.r.t. ds on [0,5], plus a diagonal atom")
    print("diagonal FT: unit-mass Gaussians, (1+(k/a)^2)^-4, ball transform squared, sinc(kR)^2 exp(-d^2 k^2/2)")
    print("the radial exponential self-convolution in 3D is a^3/(64*pi)*(1+a*r+(a*r)^2/3)*exp(-a*r)")
    print("fixed compressed profiles use U(psi)=exp(3x/2)*psi(exp(x))/(sqrt(2)*pi); first coordinate is contact")
    print("\n[Crossing localization on the coarse dictionary]")
    print(Path('diagnose.log').read_text().strip())
    for name in ('gaussian','direction','marginal','symbol','tail'):
        print('\n['+name+': '+('floating direction search' if name=='gaussian' else 'interval or exact verification')+']')
        print(Path(name+'.log').read_text().strip())
    print("\n[Free alpha and nonnegative linear g with free nodal values, 100 x 250 pointwise grid]")
    print("theta in [0.006,1], u in [0.001,4]; cost uses 4*pi*integral r^2*g(r) dr")
    print(Path('priced.log').read_text().strip())
    for name in ('unrestricted','gaussian_transfer','fine_transfer'):
        print(name)
        for line in Path(name+'.log').read_text().splitlines():
            if not line.startswith('repricing'): print(line)
    print("\n[Gaussian directions repriced on the unrestricted finite grid]")
    print(Path("extra_gaussians.log").read_text().strip())
    if Path("all_fine.log").is_file():
        print("\n[All fine-grid rays repriced; combined fit includes subsequent Gaussian directions]")
        print(Path("all_fine.log").read_text().strip())
    print("held-out midpoints form 199 x 499 points; deficits are in the u-multiplied inequality")
    print("pointwise training prices and free coefficients are in unrestricted.npz and gaussian_transfer.npz")
    print("annular directions and prices at the crossing are in before_after.npz; crossing_rays.csv uses one-based ray IDs")
    print("compact core plus both adjoining half-lines: global PSD certificate not obtained")
    print("the exact rational tail lemma applies after mixing in epsilon of exp2(a=1) and rescaling; it is not certification of an unmodified fit")
    print("the self-convolution diagonal is a sufficient cone; the reference witness with >3/4 diagonal mass in its narrow distance band lies outside it")
    print("\n[Reproduction] bash replay.sh verify   # supplied binary weights, outward checks only")
    print("bash replay.sh search   # regenerate all fitted inputs and results; floating near-ties depend on BLAS/HiGHS")
    print("numpy",np.__version__)
    import scipy
    print("scipy",scipy.__version__)
if __name__=='__main__': main()
