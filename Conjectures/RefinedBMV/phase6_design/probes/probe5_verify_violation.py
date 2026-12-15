"""probe5: EXACT verification of the reported (dagger_4) violation, and the
crucial distinction between

   (dagger_4)  pointwise in c        -- claimed FALSE by probe3 V1
   (E_{n,4})   average over c        -- the actual conjecture
   (C_4)       simplex average       -- the actual continuous conjecture

If (dagger_4) is false but the averaged statements survive, then no pointwise
("kernel >= 0", "convexity", "barycentre minimisation") method can ever prove
Refined BMV -- the conjecture is intrinsically an *averaging* statement.  That
is the decisive structural conclusion and it is checked here in 60-digit
arithmetic, not float.

Run:  python3 -B probe5_verify_violation.py
"""
import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import sys
import numpy as np
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import simplex_kernel, simplex_average_kernel, h_complete

mp.mp.dps = 60


def exact_defect_dagger(lams, Bmp, c):
    """Re Tr(B prod_r A^{c_r}) - value at the barycentre, A = diag(e^{lams})."""
    d, m = len(lams), len(c)
    tot = mp.mpc(0)
    totb = mp.mpc(0)
    for idx in itertools.product(range(d), repeat=m):
        amp = mp.mpc(1)
        for r in range(m):
            amp *= Bmp[idx[r], idx[(r + 1) % m]]
        if amp == 0:
            continue
        u = mp.fsum([c[r] * lams[idx[r]] for r in range(m)])
        ub = mp.fsum([lams[idx[r]] for r in range(m)]) / m
        tot += amp * mp.exp(u)
        totb += amp * mp.exp(ub)
    return mp.re(tot - totb), mp.re(tot), mp.re(totb)


def exact_defect_C(lams, Bmp):
    d, m = len(lams), 4
    tot = mp.mpc(0)
    totb = mp.mpc(0)
    for idx in itertools.product(range(d), repeat=m):
        amp = mp.mpc(1)
        for r in range(m):
            amp *= Bmp[idx[r], idx[(r + 1) % m]]
        if amp == 0:
            continue
        hs = [lams[i] for i in idx]
        tot += amp * simplex_average_kernel(hs)
        totb += amp * mp.exp(mp.fsum(hs) / m)
    return mp.re(tot - totb)


def exact_defect_E(lams, Bmp, n):
    d, m = len(lams), 4
    a = [mp.e ** x for x in lams]
    tot = mp.mpc(0)
    for idx in itertools.product(range(d), repeat=m):
        amp = mp.mpc(1)
        for r in range(m):
            amp *= Bmp[idx[r], idx[(r + 1) % m]]
        if amp == 0:
            continue
        tot += amp * h_complete([a[i] for i in idx], n)
    rhs = mp.re(tot) / mp.binomial(n + m - 1, m - 1)
    # Tr((A^{n/4}B)^4) = sum_i lam_i(A^{n/8} B A^{n/8})^4
    D = mp.diag([mp.e ** (x * n / 8) for x in lams])
    C = D * Bmp * D
    ev = mp.eighe(C)[0] if any(mp.im(C[i, j]) != 0 for i in range(d) for j in range(d)) else mp.eigsy(C)[0]
    lhs = mp.fsum([mp.mpf(w) ** 4 for w in ev])
    return rhs - lhs


def reproduce():
    print("== R1  reproduce probe3 V1 record exactly (60 digits) ==")
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from probe3_decisive import B_families
    d = 5
    lams_np = np.array([-8.0] + [0.0] * 3 + [8.0])
    Bn, sc = B_families(d, seed=d)['herm_complex']
    Bn = Bn / sc
    lams = [mp.mpf(float(x)) for x in lams_np]
    Bmp = mp.matrix([[mp.mpc(float(Bn[i, j].real), float(Bn[i, j].imag))
                      for j in range(d)] for i in range(d)])
    c = [mp.mpf('0.5'), mp.mpf('0.5'), mp.mpf(0), mp.mpf(0)]
    dd = exact_defect_dagger(lams, Bmp, c)
    dfull, totc, totb = dd
    print(f"   c = (1/2,1/2,0,0):  Re f(c) = {mp.nstr(totc, 18)}")
    print(f"                       f(bary) = {mp.nstr(totb, 18)}")
    print(f"   (dagger_4) defect   = {mp.nstr(mp.mpf(dfull), 18)}")
    print(f"   SIMPLEX average def = {mp.nstr(exact_defect_C(lams, Bmp), 18)}   [ (C_4) ]")
    for n in (1, 2, 3, 4, 6):
        print(f"   (E_{n},4) defect     = {mp.nstr(exact_defect_E(lams, Bmp, n), 18)}")
    return mp.mpf(dfull)


def scan_c_exact():
    print("== R2  exact scan over c for the record B (is the barycentre really beaten?) ==")
    from probe3_decisive import B_families
    d = 5
    lams = [mp.mpf(x) for x in (-8.0, 0.0, 0.0, 0.0, 8.0)]
    Bn, sc = B_families(d, seed=d)['herm_complex']
    Bn = Bn / sc
    Bmp = mp.matrix([[mp.mpc(float(Bn[i, j].real), float(Bn[i, j].imag))
                      for j in range(d)] for i in range(d)])
    best = (mp.mpf(10) ** 9, None)
    grid = [mp.mpf(0), mp.mpf('0.125'), mp.mpf('0.25'), mp.mpf('0.375'),
            mp.mpf('0.5'), mp.mpf('0.625'), mp.mpf('0.75')]
    for c0 in grid:
        for c1 in grid:
            rest = 1 - c0 - c1
            if rest < 0:
                continue
            for c2 in grid:
                if c2 > rest:
                    continue
                c3 = rest - c2
                c = [c0, c1, c2, c3]
                v, _, _ = exact_defect_dagger(lams, Bmp, c)
                if v < best[0]:
                    best = (v, c)
    print(f"   exact min over a 7^3 grid: {mp.nstr(best[0], 18)}  at c = "
          f"{[mp.nstr(x, 4) for x in best[1]]}")
    return best


def simple_witness():
    """Search for a structurally simple, exactly reproducible witness with
    rational data: H = diag(-h,0,..,0,h), real symmetric B with small integer
    entries, and c on a coarse rational grid."""
    print("== R3  simplest rational witness for the failure of (dagger_4) ==")
    m = 4
    from fractions import Fraction
    cands = []
    for d in (4, 5):
        for h in (3, 6, 10):
            for trial in range(400):
                rng = np.random.default_rng(10000 + 97 * d + h + trial)
                # sparse real symmetric B with integer entries in {-1,0,1}
                E = rng.integers(-1, 2, size=(d, d)).astype(float)
                B = (E + E.T) / 2.0
                if not B.any():
                    continue
                lams = [mp.mpf(-h)] + [mp.mpf(0)] * (d - 2) + [mp.mpf(h)]
                Bmp = mp.matrix([[mp.mpf(int(2 * B[i, j])) / 2 for j in range(d)]
                                 for i in range(d)])
                for c in ([mp.mpf(1) / 2, mp.mpf(1) / 2, mp.mpf(0), mp.mpf(0)],
                          [mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(0)],
                          [mp.mpf(3) / 4, mp.mpf(1) / 4, mp.mpf(0), mp.mpf(0)]):
                    v, _, _ = exact_defect_dagger(lams, Bmp, c)
                    if v < -1:
                        cands.append((float(v), d, h, B.astype(int).tolist(), [float(x) for x in c]))
    cands.sort()
    print(f"   found {len(cands)} witnesses with defect < -1")
    for v, d, h, B, c in cands[:3]:
        print(f"     defect={v:+.6e}  d={d} h={h} c={c}")
        print(f"     B (integer, symmetric) =")
        for row in B:
            print("        ", row)
    return cands


if __name__ == "__main__":
    val = reproduce()
    scan_c_exact()
    simple_witness()
    print("\nprobe5: done")
