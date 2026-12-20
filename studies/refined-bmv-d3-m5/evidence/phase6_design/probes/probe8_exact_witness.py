"""probe8: exact certificate for the failure of (dagger_4)  --  deterministic.

The witness below was FOUND by the Gaussian-integer search (probe3/probe5 style);
this file re-derives it from scratch, prints the exact Q(i)-split of the defect
in the basis {e^q : q in Q}, and writes the machine-readable certificate.

Witness data (all Gaussian integers, hence exact):
    d = 5,  H = diag(-12, 0, 0, 0, 12),  c = (1/2, 1/2, 0, 0),
    B  = Hermitian, entries below.

Because  {e^q : q in Q}  is Q-linearly independent (Lindemann-Weierstrass), the
defect is completely described by its coefficient vector; its sign is then read
off at 80-digit precision, where the answer sits 10^79 times further from zero
than the rounding scale.

Run:  python3 -B probe8_exact_witness.py
"""
import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import json
import sys
from collections import defaultdict
from fractions import Fraction
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

mp.mp.dps = 90

H_DIAG = [-12, 0, 0, 0, 12]
C_VEC = [Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)]
B = [
    [-1,        -1 + 1j,  1 + 1j,  -1j,      1 + 1j],
    [-1 - 1j,    0,      -1j,       1,      -1 + 1j],
    [ 1 - 1j,    1j,     -1,        1j,     -1     ],
    [ 1j,        1,      -1j,      -1,      -1j    ],
    [ 1 - 1j,   -1 - 1j, -1,        1j,      1     ],
]


def q(i_r, r):
    return C_VEC[r] * H_DIAG[i_r]


def split():
    d, m = len(H_DIAG), 4
    coef = defaultdict(complex)
    for tp in itertools.product(range(d), repeat=m):
        amp = 1 + 0j
        for r in range(m):
            amp *= complex(B[tp[r]][tp[(r + 1) % m]])
        if amp == 0:
            continue
        left = sum(q(tp[r], r) for r in range(m))
        bary = Fraction(sum(H_DIAG[tp[r]] for r in range(m)), m)
        coef[left] += amp
        coef[bary] -= amp
    return {k: v for k, v in coef.items() if v != 0}


def value(coef):
    tot = mp.mpc(0)
    for k, v in coef.items():
        tot += mp.mpc(v.real, v.imag) * mp.exp(mp.mpf(k.numerator) / k.denominator)
    return tot


def main():
    # structural sanity: B must be Hermitian and Gaussian-integral
    d = len(B)
    assert all(B[i][j] == B[j][i].conjugate() for i in range(d) for j in range(d)), "B not Hermitian"
    assert all(isinstance(v.real, (int, float)) and float(v.real).is_integer()
               and float(v.imag).is_integer() for row in B for v in row), "B not Gaussian integral"

    coef = split()
    v = value(coef)
    scale = mp.fsum([max(abs(cc.real), abs(cc.imag)) *
                     mp.exp(mp.mpf(k.numerator) / k.denominator) for k, cc in coef.items()])

    print("=" * 76)
    print("CERTIFICATE:  (dagger_4) is FALSE")
    print("=" * 76)
    print(f"  d = {d},  H = diag{H_DIAG},  c = (1/2, 1/2, 0, 0)")
    print("  B (Gaussian-integer Hermitian):")
    for row in B:
        print("     ", [f"{int(x.real):+d}{int(x.imag):+d}i" if x.imag else f"{int(x.real):+d}"
                        for x in row])
    print("\n  exact Q(i)-split of  [ Re Tr(B prod_r A^{c_r}) - f(barycentre) ]  in {e^q}:")
    for k in sorted(coef):
        z = coef[k]
        print(f"     q = {str(k):>5s} :  {z.real:+8.1f} {z.imag:+6.1f}i")
    print(f"\n  value at {mp.mp.dps} digits : {mp.nstr(v, 40)}")
    print(f"  |terms| scale             : {mp.nstr(scale, 12)}")
    print(f"  relative defect           : {mp.nstr(v.real / scale, 12)}")
    print(f"  distance from 0 / 1e-{mp.mp.dps} : {mp.nstr(abs(v) / scale * mp.mpf(10) ** mp.mp.dps, 4)}")
    verdict = "NEGATIVE -> barycentre is NOT the minimiser" if v.real < 0 else "POSITIVE (certificate invalid!)"
    print(f"  SIGN: {verdict}")
    assert v.real < 0, "witness failed: defect is not negative"

    cert = {
        "statement": "(dagger_4) is FALSE: there exist A>0, Hermitian B, c in the unit simplex "
                     "with Re Tr(B A^{c_1}B A^{c_2}B A^{c_3}B A^{c_4}) < Tr((A^{1/4}B)^4)",
        "d": d, "H_diag": H_DIAG, "c": [str(x) for x in C_VEC],
        "B_gaussian_integer": [[[int(v.real), int(v.imag)] for v in row] for row in B],
        "split_e_q": {str(k): [coef[k].real, coef[k].imag] for k in sorted(coef)},
        "value_40digits": mp.nstr(v, 40),
        "relative_defect": mp.nstr(v.real / scale, 12),
        "dps": mp.mp.dps,
    }
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "certificate_dagger4_false.json"), "w") as fh:
        json.dump(cert, fh, indent=2, sort_keys=True)
    print("\n  -> certificate_dagger4_false.json")


if __name__ == "__main__":
    main()
