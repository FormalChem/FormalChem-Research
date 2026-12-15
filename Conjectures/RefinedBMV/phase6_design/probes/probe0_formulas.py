"""probe0: settle the exact analytic form of the m-th Taylor coefficient of
t -> Tr exp(H + tB), and of the Lean word average.

Tests
-----
T0.1  Lean `wordAvg` computed two independent ways (letter-pattern chain
      recursion vs polynomial matrix power) agree to >= 1e-55.
T0.2  Lean `wordAvg` == (1/binom(n+m-1,m-1)) * sum over integer compositions
      of Re Tr(B A^{c_0} B ... B A^{c_{m-1}})   (the "cyclic" formula quoted in
      REPORT_PHASE5.md Sec. 1.1).
T0.3  F^{(m)}(0) = m! [t^m] Tr exp(H+tB)  ==  (1/vol Delta_{m-1}) int_{Delta}
      Tr( B e^{s_0 H} B ... B e^{s_{m-1} H} ) ds  ==  m! * sum over index cycles
      of the m-node divided difference of exp.
T0.4  The 5-node repeated-endpoint candidate is recorded as NOT equal to
      F^{(m)}(0) (it is a different object, and using it would be an error).

Run:  python3 -B probe0_formulas.py
"""
import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import sys
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import (herm, herm_psd, diag, deriv_tr_exp, simplex_kernel,
                    simplex_average_kernel, rng_new, u,
                    word_avg_lean, word_avg_poly, word_trace_eig, relerr)

mp.mp.dps = 70


def test_T01():
    print("== T0.1  Lean wordAvg: letter-pattern recursion vs polynomial power ==")
    worst = mp.mpf(0)
    for d in (2, 3):
        rng = rng_new(1000 + d)
        a = [mp.mpf(1) + (u(rng) + 1) for _ in range(d)]
        B = herm_psd(d, rng)
        for n in range(1, 4):
            for m in range(1, 4):
                e = relerr(word_avg_lean(a, B, n, m), word_avg_poly(a, B, n, m))
                worst = max(worst, e)
    print(f"   worst relative error over d<=3, 1<=n,m<=3 : {mp.nstr(worst, 6)}")
    assert worst < mp.mpf(10) ** -55, worst
    print("   PASS")


def test_T02():
    print("== T0.2  Lean wordAvg == cyclic-composition average ==")
    worst = mp.mpf(0)
    for d in (2, 3):
        rng = rng_new(2000 + d)
        a = [mp.mpf(1) + (u(rng) + 1) for _ in range(d)]
        B = herm_psd(d, rng)
        for n in range(1, 5):
            for m in range(1, 5):
                lhs = word_avg_lean(a, B, n, m)
                comps = [c for c in itertools.product(range(n + 1), repeat=m) if sum(c) == n]
                cyc = mp.fsum([word_trace_eig(a, B, [mp.mpf(x) for x in c]) for c in comps]) / len(comps)
                e = relerr(lhs, cyc)
                worst = max(worst, e)
                if e > mp.mpf(10) ** -50:
                    print(f"   MISMATCH d={d} n={n} m={m}: rel={mp.nstr(e, 6)}"
                          f" lean={mp.nstr(lhs, 20)} cyc={mp.nstr(cyc, 20)}")
    print(f"   worst relative error : {mp.nstr(worst, 6)}")
    assert worst < mp.mpf(10) ** -50, worst
    print("   PASS  (REPORT_PHASE5.md Sec. 1.1 cyclic formula confirmed)")


def test_T03():
    print("== T0.3  F^(m)(0) == simplex average == m! * cyclic divided difference ==")
    worst = mp.mpf(0)
    for m in (2, 3, 4, 5):
        d = m
        rng = rng_new(3000 + m)
        # generic well-separated real spectrum (H diagonal == eigenbasis)
        w = [mp.mpf(-1) + mp.mpf(3) * i / (d - 1) + mp.mpf(u(rng)) / 50 for i in range(d)]
        H = diag(w)
        B = herm(d, rng, complex_entry=True)
        F = deriv_tr_exp(H, B, m, N=440)
        tot = mp.mpc(0)
        for ix in itertools.product(range(d), repeat=m):
            amp = mp.mpc(1)
            for r in range(m):
                amp *= B[ix[r], ix[(r + 1) % m]]
            if amp == 0:
                continue
            tot += amp * simplex_average_kernel([w[i] for i in ix])
        cand = tot
        e = relerr(F, cand)
        worst = max(worst, e)
        print(f"   m={m}: rel err F^(m)(0) vs m!*sum divdiff = {mp.nstr(e, 6)}")
    assert worst < mp.mpf(10) ** -40, worst
    print("   PASS  (m-node cyclic divided difference is the correct kernel)")


def test_T04():
    print("== T0.4  5-node repeated-endpoint candidate (documented as wrong) ==")
    d, m = 4, 4
    rng = rng_new(4000)
    w = [mp.mpf(-1) + mp.mpf(3) * i / (d - 1) + mp.mpf(u(rng)) / 50 for i in range(d)]
    H = diag(w)
    B = herm(d, rng, complex_entry=True)
    F = deriv_tr_exp(H, B, m, N=440)
    tot = mp.mpc(0)
    for ix in itertools.product(range(d), repeat=m):
        amp = mp.mpc(1)
        for r in range(m):
            amp *= B[ix[r], ix[(r + 1) % m]]
        if amp == 0:
            continue
        tot += amp * simplex_kernel([w[ix[0]], w[ix[1]], w[ix[2]], w[ix[3]], w[ix[0]]])
    bad = mp.factorial(m) * tot   # 4! * [t^4] via the entrywise 5-node formula
    print(f"   |5-node candidate - F^(4)(0)| / |F| = {mp.nstr(relerr(bad, F), 6)}")
    print("   (large => the 5-node object is a different quantity; not to be used)")


if __name__ == "__main__":
    test_T01()
    test_T02()
    test_T03()
    test_T04()
    print("\nprobe0: all assertions passed")
