"""Exact STO witnesses for Z=4. Stored integer proposals only, no fitting on replay."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys

import numpy as np
from gmpy2 import mpq

PROBES = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PROBES / name) for name in (
    "stage6_li5_uncond_probe", "stage5_be2m_and_2p_probe", "be_dianion_breakthrough")]
import exact
import sto

# Optimized with trial.CI and exact.raw(scale=10**7), with nuclear charge
# increased from 3 to 4. Symmetric matrices stored upper triangle first.
TRIANGLES = [
    [
        [
            [-7303785, 4052584, -522581, 37520206, 172923520, -499147580, 586727583],
            [-2247312, 290888, -21974832, -94866815, 271286131, -322678021],
            [-37835, 2396674, 11581742, -34783822, 41323320],
            [1860323566, 3048173480, 1841100205, 1202038616],
            [-9074937133, 26537480683, -16291717221],
            [-67975014512, 56894086083],
            [-54243291188],
        ],
        [
            [-41459, 10487, 4695514, -23474959, 22161015],
            [-2791, -1208604, 6108471, -5770046],
            [-2903100445, 6841025043, -4223522945],
            [-24647562858, 17623923368],
            [-14194398692],
        ],
        [
            [-67, 465980, -1217026, 695076],
            [-7381302560, 15232719245, -7408786929],
            [-34747336621, 17796254552],
            [-9391757401],
        ],
    ],
    [
        [
            [-36162176, 25618886, -2688443, 33129081, 151115722, 3315977, 493873331],
            [-7945601, 3306697, -29192923, -119994370, -31606398, -349372337],
            [-675283, 2136932, 8222167, 3271514, 21747501],
            [-7174737, -133647560, 109229238, -485875304],
            [-753056268, 490795521, -2696816629],
            [-1369055756, 2350544794],
            [-10995468478],
        ],
        [
            [-3001479, 178454, 2061144, -11917881, 33672171],
            [-56106, -619267, 1717889, -6548907],
            [-21726172, 130731417, -183343355],
            [-775463115, 1193039720],
            [-1926424566],
        ],
        [
            [-14869, 8147, -3614, 299610],
            [-172147981, 777814384, -719638070],
            [-3207145494, 3020789094],
            [-2838183110],
        ],
    ],
]


def two_csf():
    # Powers are for u = r times the spatial STO. See stage5 ... sto.radial.
    x = [mpq(i, 10) for i in (33, 61, 10, 34, 11, 13, 3, -1, 0, -10, -5, -2)]
    norms, _, _, rotation = sto.radial(4, x, True)
    e = sto.energy(4, x, True)
    # One paired s determinant and a scalar sum of three paired Cartesian p's.
    # Angular measure is normalized, with p directions sqrt(3)*omega_i.
    return dict(parameters=list(map(str, x)), powers_u=sto.power.tolist(),
                radial_coefficients=[[str(v) for v in row] for row in rotation],
                radial_norm_sq=list(map(str, norms)),
                normalized_p_pair_coefficient=str(x[-1]),
                raw_p_pair_coefficient=str(x[-1]*norms[1]/norms[2]),
                determinants=4, energy=str(e), Ha=float(e))


def paired():
    # v_l = r^n exp(-z r), with spatial measure r^2 dr. The angular factor
    # is (2l+1) P_l. One product of singlet geminals; see Stage 6 exact.py.
    basis = [[(l+i, str(z)) for z, count in zip((1, 5), row) for i in range(count)]
             for l, row in enumerate(((3, 4), (2, 3), (1, 3)))]
    def expand(a):
        return [[a[min(i,j)][abs(i-j)] for j in range(len(a))] for i in range(len(a))]
    c, d = [[expand(a) for a in g] for g in TRIANGLES]
    mass, one3, within, between = exact.quotient(basis, [[c, d]])
    # H_4 = H_3 - sum 1/r. In the same spin block and normalization as
    # exact.quotient, integrate one tagged electron then use symmetry.
    def moments(g, p):
        return np.array([[F(factorial(n+m+p),
                            (int(x)+int(y))**(n+m+p+1)) for n,x in g] for m,y in g], object)
    s = [moments(g, 2) for g in basis]
    v = [moments(g, 1) for g in basis]
    C, D = [[np.array(a, object) for a in u] for u in (c, d)]
    nuc = F(0)
    for a, b in [(C,D), (D,C)]:
        for e, f in [(C,D), (D,C)]:
            ae = exact.compose(a, s, e)
            bf = exact.compose(b, s, f)
            af = exact.compose(a, s, f)
            be = exact.compose(b, s, e)
            nuc += 4*(exact.tr(ae, v)*exact.tr(bf, s) - exact.tr(exact.compose(af, s, be), v))
    one = one3 - nuc
    energy = (one + within + between) / mass
    return dict(basis=basis, integer_geminals=[[c, d]], mass=str(mass),
                one_body=str(one), nuclear_increment=str(-nuc),
                within=str(within), between=str(between), energy=str(energy),
                Ha=float(energy), **exact.counts(basis),
                convention="stage6_li5_uncond_probe/exact.py with Z=4. Omit common factor 12*(4*pi)^4.")


if __name__ == '__main__':
    print('two CSFs', two_csf()['Ha'])
    print('7s5p4d', paired()['Ha'])
