"""Tighten two analytic subclasses. Reuse the read-only exact Bernstein
verifier in an isolated Python module. Search floats play no role in replay.

For M2, any positive spectral masses define a PSD mixture of averaged
plane waves. The calculation in variation.py gives J^3/I^3 <=
27 alpha^2 B T/4. Optimize scale as there, with B replaced by its
rational upper bound. The secondary fit used optimize.py, iteration
limits 250/250/200. No optimality claim.

For the scaled extremal use classes.py through N=29/10. For N>=29/10
take z=1/9 there. From barrier.py, C1>1.09. Therefore |ball| L^3
<= (4 pi/3)(3/(2*1.09))^3. The clipped set has A/L<1/8. Normalize
radius to 1. With enclosed mass M(r), Newton gives
 A(r)/L = (1/2) int_r^1 M(t) dt/t^2.
On the clipped set, monotonicity bounds the entire exterior mass by
|ball| L^3/8^3. Hence r>=r0 as below. Multiply the old pointwise
loss bound by this smaller volume. Concavity reduces the estimate to
two exact cubic comparisons. Same supplied optimizer theorem as WP-A2.
"""
from fractions import Fraction as Q
from pathlib import Path
import importlib.util
import sys
from variation import PI_HI, A, B_HI

ATOMS = [(8637513,3458882),(12725307,6757710),(15798896,5464993),
         (18359216,9164910),(21931480,10434861),(24334803,4684848),
         (26518791,7335221),(28644960,5569474),(31767531,7703451),
         (35412975,4337397),(37622616,2281065),(40900399,2398061),
         (44989112,921552),(48057451,181479),(50890134,114986),
         (56869243,34439),(60095249,20237),(62815703,27339),(66153504,12184)]


def threshold(B):
    ps3 = Q('1.174')**3*81/(32*PI_HI)
    limit = 4*ps3/(27*A*A*B)
    t = Q(int(limit*10**7),10**7)
    bound = 27*A*A*B*t/4
    if bound>=ps3:
        raise ArithmeticError('non-strict threshold')
    return dict(B_upper=str(B),T=str(t),T_float=float(t),upper_approx=float(bound)**(1/3),
                PS_cube_lower=str(ps3),cube_slack=str(ps3-bound))


def m2():
    f = Path(__file__).resolve().parent.parent/'m2_ueg/build_m2_cert.py'
    spec = importlib.util.spec_from_file_location('local_bernstein',f)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    mod.ATOMS = tuple((Q(k,10**6),Q(w,10**6)) for k,w in ATOMS)
    # The original verifier uses its internal TARGET to stop refining.
    mod.TARGET = Q('1.03739')
    data = mod.certificate(mod.partition())
    if Q(data['alpha']) != A or Q(data['pi_hi'])!=PI_HI:
        raise ArithmeticError('certificate parameters changed')
    return dict(old_atoms=threshold(B_HI),new_atoms=threshold(Q(data['fraction_verification']['C_upper'])-A),
                certificate=data,scope='rational arithmetic, new 19-atom witness. No Lean replay or global optimum claim.')


def lane():
    vol = Q(4,3)*PI_HI*(Q(3,2)/Q('1.09'))**3
    mass = 1-vol/512
    r0 = 4*mass/(1+4*mass)
    loss = vol*(1-r0**3)*Q(27,256)*Q(1,9)**4/Q(8,9)**3
    end = Q('2.962')
    gaps = {str(n):n-(1+2*(n-1)/9+loss)**3 for n in (Q('2.9'),end)}
    if min(mass,*gaps.values())<=0:
        raise ArithmeticError(gaps)
    return dict(range='0 < N <= '+str(end),N_float=float(end),bound='C1',clip_loss_hi=str(loss),
                minimum_clip_radius=str(r0),loss_approx=float(loss),endpoint_cubic_slacks={k:str(v) for k,v in gaps.items()},
                assumptions='WP-A2 classes.py through 29/10 and supplied unit-mass extremal theorem')
