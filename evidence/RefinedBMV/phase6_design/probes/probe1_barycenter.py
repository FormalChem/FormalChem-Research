"""probe1: the *barycentre-minimisation* hypothesis (dagger) and the pointwise
non-negative-mass structure of the defect.

SET-UP.  A = diag(a), a_i > 0, B admissible (Hermitian if m even, PSD if m odd),
c >= 0 real with sum_r c_r = 1, m = len(c):

    f(c) = Tr( B A^{c_0} B A^{c_1} ... B A^{c_{m-1}} )        (real)

    (dagger_m):    Re f(c)  >=  f(1/m, ..., 1/m)  =  Tr((A^{1/m} B)^m).

CONSEQUENCE CHAIN (each link verified below):
    (dagger_m)   =>   (E_{n,m}) for every n   [c restricted to {k/n}]
    (dagger_m)   =>   (C_m)                   [average over the simplex]

CLOSED FORM USED EVERYWHERE (verified against the literal Lean definition):
    W_{n,m}(A,B) = 1/C(n+m-1,m-1) * sum_{i_1..i_m} (prod_r B_{i_r i_{r+1}})
                                                 * h_n(a_{i_1},...,a_{i_m})
    h_n = complete homogeneous symmetric polynomial of degree n,
    h_n(x) = sum_{c_1+..+c_m = n} prod x_r^{c_r}   (so h_n / C(n+m-1,m-1) is the
    arithmetic mean of the monomials, and AM-GM gives, POINTWISE IN THE TUPLE,
        h_n(x)/C(n+m-1,m-1)  >=  prod_r x_r^{n/m}).
    Hence the defect has a POINTWISE NON-NEGATIVE kernel
        K(i_1..i_m) = h_n(a_i)/C(..) - prod_r a_{i_r}^{n/m} >= 0,
    and the whole difficulty is that the amplitudes prod_r B_{i_r i_{r+1}} are
    complex / of either sign.  This is exactly why pointwise positivity is not
    enough and why a sum-of-squares in B is required.

Run:  python3 -B probe1_barycenter.py
"""
import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import sys
import mpmath as mp
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import (herm, herm_psd, diag, deriv_tr_exp, rng_new, u, trace,
                    word_avg_lean, word_avg_hsym, h_complete, simplex_average_kernel,
                    relerr)

mp.mp.dps = 50


# ------------------------------------------------------------------ f(c) exact
def f_exact(a, B, c):
    d, m = len(a), len(c)
    pa = [[mp.exp(c[r] * mp.log(a[i])) for i in range(d)] for r in range(m)]
    tot = mp.mpc(0)
    for idx in itertools.product(range(d), repeat=m):
        amp = mp.mpc(1)
        for r in range(m):
            amp *= B[idx[r], idx[(r + 1) % m]]
        if amp == 0:
            continue
        ex = mp.mpf(1)
        for r in range(m):
            ex *= pa[r][idx[r]]
        tot += amp * ex
    return tot


def bary_defect(a, B, c):
    m = len(c)
    return mp.re(f_exact(a, B, c) - f_exact(a, B, [mp.mpf(1) / m] * m))


# ------------------------------------------------------------------ numpy f(c)
def f_np(lam, Bn, c):
    d, m = lam.shape[0], len(c)
    pa = np.exp(np.outer(c, lam))
    tot = 0.0 + 0.0j
    idxs = list(itertools.product(range(d), repeat=m))
    for idx in idxs:
        amp = 1.0 + 0.0j
        for r in range(m):
            amp *= Bn[idx[r], idx[(r + 1) % m]]
        if amp == 0:
            continue
        ex = 1.0
        for r in range(m):
            ex *= pa[r, idx[r]]
        tot += amp * ex
    return tot.real


def bary_defect_np(lam, Bn, c):
    m = len(c)
    return f_np(lam, Bn, c) - f_np(lam, Bn, np.full(m, 1.0 / m))


def dirichlet_np(k, rng):
    x = rng.random(k) + 1e-12
    return x / x.sum()


def to_mp(v):
    return [mp.mpf(float(x)) for x in v]


# ------------------------------------------------------------------------ tests
def test_hsym():
    print("== P1.0  closed form W = avg of h_n over cyclic tuples ==")
    worst = mp.mpf(0)
    for d in (2, 3):
        rng = rng_new(900 + d)
        a = [mp.mpf(1) + (u(rng) + 1) for _ in range(d)]
        for kind in ('psd', 'herm'):
            B = herm_psd(d, rng) if kind == 'psd' else herm(d, rng)
            for n in range(0, 5):
                for m in range(1, 5):
                    e = relerr(word_avg_lean(a, B, n, m), word_avg_hsym(a, B, n, m))
                    worst = max(worst, e)
    print(f"   worst rel err (d<=3, 0<=n<=4, 1<=m<=4) : {mp.nstr(worst, 6)}")
    assert worst < mp.mpf(10) ** -45, worst
    print("   PASS")


def test_kernel_pointwise():
    print("== P1.5  pointwise kernel positivity  h_n/C(n+m-1,m-1) >= prod a^{n/m} ==")
    rng = mp.rand
    import random
    rnd = random.Random(4242)
    worst = mp.mpf(10) ** 9
    for m in (2, 3, 4, 5):
        for n in (1, 2, 3, 5, 9, 17, 40):
            for _ in range(6):
                x = [mp.exp(mp.mpf(rnd.uniform(-3, 3))) for _ in range(m)]
                lhs = h_complete(x, n) / mp.binomial(n + m - 1, m - 1)
                rhs = mp.e ** (mp.mpf(n) / m * mp.fsum([mp.log(t) for t in x]))
                worst = min(worst, mp.re(lhs - rhs))
    print(f"   min over samples of [h_n/C - prod a^{n/m}] = {mp.nstr(worst, 8)}")
    assert worst >= 0, worst
    print("   PASS  (kernel is pointwise non-negative; AM-GM/Jensen)")


def test_P11():
    print("== P1.1  (C_4) defect == simplex-average minus barycentre (two routes) ==")
    worst = mp.mpf(0)
    for d in (3, 4):
        rng = rng_new(110 + d)
        w = [mp.mpf(-1) + mp.mpf(3) * i / (d - 1) + mp.mpf(u(rng)) / 40 for i in range(d)]
        H = diag(w)
        B = herm(d, rng, complex_entry=True)
        F4 = deriv_tr_exp(H, B, 4, N=440)
        lhs = mp.re(trace((mp.expm(H / 4) * B) ** 4))
        def4 = F4 - lhs
        avg = mp.mpc(0)
        bary = mp.mpc(0)
        for ix in itertools.product(range(d), repeat=4):
            amp = mp.mpc(1)
            for r in range(4):
                amp *= B[ix[r], ix[(r + 1) % 4]]
            if amp == 0:
                continue
            hs = [w[i] for i in ix]
            avg += amp * simplex_average_kernel(hs)
            bary += amp * mp.exp(mp.fsum(hs) / 4)
        e = relerr(mp.re(avg - bary), def4)
        print(f"   d={d}: |avg-bary - d4/dt4 defect| / |defect| = {mp.nstr(e, 6)}")
        worst = max(worst, e)
    assert worst < mp.mpf(10) ** -35, worst
    print("   PASS  ((C_4) IS the simplex-average >= barycentre statement)")


def test_P12():
    print("== P1.2  random scan of (dagger_m) ==")
    rng = np.random.default_rng(12345)
    worst = {}
    for m in (2, 3, 4):
        wmin, arg = 1e9, None
        for trial in range(240):
            d = int(rng.integers(2, m + 3))
            lam = np.sort(rng.uniform(-2.5, 2.5, d))
            kind = trial % 3
            if kind == 0:
                G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                Bn = (G + G.conj().T) / 2
            elif kind == 1:
                G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                Bn = G @ G.conj().T
            else:
                S = rng.normal(size=(d, d))
                Bn = (S + S.T) / 2
            for ckind in range(3):
                if ckind == 0:
                    c = dirichlet_np(m, rng)
                elif ckind == 1:
                    c = np.zeros(m)
                    i, j = rng.choice(m, 2, replace=False)
                    t = rng.random()
                    c[i], c[j] = t, 1 - t
                else:
                    c = np.full(m, 1.0 / m) + 0.15 * (dirichlet_np(m, rng) - 1.0 / m)
                    c = np.abs(c) / np.abs(c).sum()
                val = bary_defect_np(lam, Bn, c)
                if val < wmin:
                    wmin, arg = val, (d, kind, c.copy())
        worst[m] = wmin
        print(f"   m={m}: min[Re f(c) - f(bary)] = {wmin:.6e}  (d={arg[0]}, Bkind={arg[1]},"
              f" c={np.round(arg[2], 4)})")
    return worst


def test_P13():
    print("== P1.3  adversarial minimisation over the simplex, exact re-verification ==")
    rng = np.random.default_rng(999)
    for m in (2, 3, 4):
        best = (1e9, None)
        for trial in range(24):
            d = m + int(rng.integers(0, 2))
            lam = np.sort(rng.uniform(-2.0, 2.0, d))
            if trial % 2 == 0:
                G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                Bn = (G + G.conj().T) / 2
            else:
                G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                Bn = G @ G.conj().T
            for _ in range(6):
                c = dirichlet_np(m, rng)
                for _ in range(400):
                    g = np.zeros(m)
                    h = 1e-7
                    for k in range(m):
                        cp = c.copy(); cp[k] += h; cp /= cp.sum()
                        cm = c.copy(); cm[k] -= h
                        cm = np.clip(cm, 0, 1)
                        if cm.sum() <= 0:
                            g[k] = 0.0
                            continue
                        cm = cm / cm.sum()
                        g[k] = (bary_defect_np(lam, Bn, cp) - bary_defect_np(lam, Bn, cm)) / (2 * h)
                    c = c - 0.02 * (g - g.mean())
                    c = np.clip(c, 0, 1)
                    c = c / c.sum()
                v = bary_defect_np(lam, Bn, c)
                if v < best[0]:
                    best = (v, (lam, Bn, c))
        lam, Bn, c = best[1]
        a = [mp.exp(mp.mpf(float(x))) for x in lam]
        Bmp = mp.matrix([[mp.mpc(float(Bn[i, j].real), float(Bn[i, j].imag))
                          for j in range(Bn.shape[1])] for i in range(Bn.shape[0])])
        ex = bary_defect(a, Bmp, to_mp(c))
        print(f"   m={m}: float min = {best[0]:.6e} -> exact = {mp.nstr(ex, 8)}"
              f"   c={np.round(c,4)}")
    print("   (a negative exact value would be a counterexample to (dagger_m))")


def test_P14():
    print("== P1.4  (E_{n,4}) far beyond the certified n <= 36  (closed form) ==")
    import random
    rnd = random.Random(777)
    worst = mp.mpf(10) ** 9
    for d in (4, 5):
        a = [mp.exp(mp.mpf(rnd.uniform(-2, 2))) for _ in range(d)]
        rng = rng_new(6100 + d)
        for kind in ('herm', 'psd'):
            B = herm(d, rng, True) if kind == 'herm' else herm_psd(d, rng)
            for n in (37, 64, 101, 251, 500):
                avg = mp.re(word_avg_hsym(a, B, n, 4))
                A = diag(a)
                lhs = mp.re(trace((A ** (mp.mpf(n) / 4) * B) ** 4))
                e = avg - lhs
                worst = min(worst, e)
                print(f"   d={d} {kind:4s} n={n:4d}: defect = {mp.nstr(e, 10)}")
    print(f"   min defect = {mp.nstr(worst, 10)}")
    print("   (strictly positive => no violation; sample evidence only, not a proof)")


def test_P15():
    print("== P1.6  quartic LHS is a 4th power sum of a Hermitian matrix ==")
    rng = rng_new(31)
    worst = mp.mpf(0)
    for d in (3, 4):
        a = [mp.exp(mp.mpf(u(rng)) * 1.5) for _ in range(d)]
        B = herm(d, rng, True)
        A = diag(a)
        for n in (0, 4, 7):
            lhs = mp.re(trace((A ** (mp.mpf(n) / 4) * B) ** 4))
            C = A ** (mp.mpf(n) / 8) * B * A ** (mp.mpf(n) / 8)
            ws = mp.eighe(C)[0] if not all(mp.im(C[i, j]) == 0 for i in range(d) for j in range(d)) else mp.eigsy(C)[0]
            alt = mp.fsum([mp.mpf(w) ** 4 for w in ws])
            worst = max(worst, relerr(lhs, alt))
    print(f"   worst rel err  Tr((A^{n/4}B)^4) vs sum_i lambda_i(A^{n/8}BA^{n/8})^4 = {mp.nstr(worst, 6)}")
    assert worst < mp.mpf(10) ** -40, worst
    print("   PASS")


if __name__ == "__main__":
    test_hsym()
    test_kernel_pointwise()
    test_P11()
    test_P12()
    test_P13()
    test_P14()
    test_P15()
    print("\nprobe1: done")
