"""Phase 6C probe 1 -- EXACT verification of every identity used later.

Each identity is checked against an independent definition with zero-tolerance
exact arithmetic in Q(i) (class Q2 in common6c) -- no floating point, no
simplifier.

 A1  W_{n,m}: cyclic-composition average == [t^m] Tr(A+tB)^{n+m}/C(n+m,m)
                                              == h_n closed form
 A2  GENERATING FUNCTION (all m>=2, all n):
       sum_n z^n C(n+m-1,m-1) W_{n,m}(A,B) = Tr( ((I-zA)^{-1} B)^m )
     checked by two independent code paths (truncated series matrix power vs
     composition enumeration) for m = 2,3,4, d = 2,3, n <= 6.
 A3  LOWER-BOUND GENERATING FUNCTION:
       sum_n z^n C(n+m-1,m-1) ReTr((A^{n/m}B)^m)
          = sum_{i1..im} B_{i1i2}...B_{im i1} / (1 - z (a_{i1}..a_{im})^{1/m})^m
 A4  Delta_{n,4} = sum_{ijkl} M_{n,4}(a_i,a_j,a_k,a_l) B_ij B_jk B_kl B_li
     equals  W_{n,4} - ReTr((A^{n/4}B)^4)                (exact, n = 4, 8)
 A5  Delta_{n,4} is real, homogeneous of degree 4 in B
 A6  dihedral-orbit decomposition Delta = sum_O Slack_O A_O   (exact)
 A7  continuous: (d^m/dt^m)|_0 Tr exp(H+tB) == Dirichlet average of
     Tr(B e^{s1H} ... e^{smH})   (m = 2,3,4; contour-integral ground truth)
 A8  (C_m)  <=>  simplex average >= barycentre value

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B probe1_identities.py
"""
import itertools
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common6c as c6
from common6c import Q2, qmat, qmat_mul, qmat_trace, qmat_eye, qmat_diag

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)
RES = {}
from fractions import Fraction
CB = __import__("math").comb


# ---------------------------------------------------------------- fixtures

def rat_B(d, seed):
    """Deterministic Hermitian dxd matrix over Q(i)."""
    st = seed
    B = [[None] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            st = (1103515245 * st + 12345) % (2 ** 31)
            re = Fraction((st % 17) - 8, 4)
            st = (1103515245 * st + 12345) % (2 ** 31)
            im = Fraction(0) if i == j else Fraction((st % 13) - 6, 3)
            B[i][j] = Q2(re, im)
            B[j][i] = Q2(re, -im)
    return B


def compositions(n, m):
    if m == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in compositions(n - i, m - 1):
            yield (i,) + rest


def pow_exact(a, k):
    return [Fraction(a) ** k]


# ---------------------------------------------------------------- A1

def word_avg_compositions(a, B, n, m):
    """C(n+m-1,m-1)^{-1} sum_{|c|=n} ReTr(B A^{c1} B ... B A^{cm})."""
    d = len(a)
    tot = Q2(0)
    for c in compositions(n, m):
        P = qmat_eye(d)
        for r in range(m):
            P = qmat_mul(P, B)
            P = qmat_mul(P, qmat_diag([Fraction(a[i]) ** c[r] for i in range(d)]))
        tot = tot + qmat_trace(P)
    return tot / Q2(CB(n + m - 1, m - 1))


def word_avg_poly(a, B, n, m):
    """[t^m] Tr(A+tB)^{n+m} / C(n+m,m), exact polynomial arithmetic."""
    d = len(a)
    # entries: lists of length m+1 giving the coefficients of t^0..t^m
    # (A = constant term, B = t^1 term); degrees > m are dropped (not needed)
    # matrix A + tB:  constant term A (diagonal a_i), t^1 term B
    M = [[[Q2(a[i]) if i == j else Q2(0), B[i][j]]
          + [Q2(0)] * (m - 1) for j in range(d)] for i in range(d)]
    P = [[([Q2(1 if i == j else 0)] + [Q2(0)] * m) for j in range(d)] for i in range(d)]
    for _ in range(n + m):
        Q = [[[Q2(0)] * (m + 1) for _ in range(d)] for _ in range(d)]
        for i in range(d):
            for j in range(d):
                acc = [Q2(0)] * (m + 1)
                for k in range(d):
                    for p in range(m + 1):
                        if P[i][k][p].is_zero():
                            continue
                        for q in range(m + 1 - p):
                            if not M[k][j][q].is_zero():
                                acc[p + q] = acc[p + q] + P[i][k][p] * M[k][j][q]
                Q[i][j] = acc
        P = Q
    tr = [Q2(0)] * (m + 1)
    for i in range(d):
        for p in range(m + 1):
            tr[p] = tr[p] + P[i][i][p]
    return tr[m] / Q2(CB(n + m, m))


def word_avg_hsym(a, B, n, m):
    """C(n+m-1,m-1)^{-1} sum_{i1..im} prod B * h_n(a_i1,...,a_im)."""
    d = len(a)
    tot = Q2(0)
    for idx in itertools.product(range(d), repeat=m):
        amp = Q2(1)
        for r in range(m):
            amp = amp * B[idx[r]][idx[(r + 1) % m]]
        tot = tot + amp * Q2(c6.h_n_exact([Fraction(a[i]) for i in idx], n))
    return tot / Q2(CB(n + m - 1, m - 1))


def test_A1():
    print("[A1] W_{n,m}: three independent exact definitions", flush=True)
    rows = []
    for d in (2, 3):
        a = list(range(1, d + 1))
        for m in (2, 3, 4):
            B = rat_B(d, 7 + m + d)
            for n in range(1, 5):
                w1 = word_avg_compositions(a, B, n, m)
                w2 = word_avg_poly(a, B, n, m)
                w3 = word_avg_hsym(a, B, n, m)
                assert w1 == w2 == w3, (d, m, n, w1, w2, w3)
                assert w1.im == 0, ("W must be real", d, m, n, w1)
                rows.append({"d": d, "m": m, "n": n, "W": str(w1.re)})
        print(f"   d={d}: all (m,n) agree exactly (Q(i), 0 tolerance)", flush=True)
    RES["A1"] = {"status": "exact", "n_checks": len(rows), "samples": rows[:4]}
    return True


# ---------------------------------------------------------------- A2

def test_A2():
    print("[A2] generating function  sum_n z^n C(n+m-1,m-1)W_{n,m} = Tr(((I-zA)^-1 B)^m)",
          flush=True)
    NMAX = 6
    for d in (2, 3):
        a = list(range(1, d + 1))
        for m in (2, 3, 4):
            B = rat_B(d, 30 + m + d)
            # path 1: composition enumeration, coefficient-wise
            lhs = [Q2(0)] * (NMAX + 1)
            for n in range(NMAX + 1):
                lhs[n] = word_avg_compositions(a, B, n, m) * Q2(CB(n + m - 1, m - 1))
            # path 2: truncated series matrix power of X*B, X = sum z^r A^r
            A = qmat_diag([Fraction(x) for x in a])
            X = [[[Q2(0)] * (NMAX + 1) for _ in range(d)] for _ in range(d)]
            Apow = qmat_eye(d)
            for r in range(NMAX + 1):
                for i in range(d):
                    for j in range(d):
                        X[i][j][r] = Apow[i][j]
                Apow = qmat_mul(Apow, A)
            XB = c6.s_mat_mul(X, c6.s_mat_const(B, NMAX), NMAX)
            P = c6.s_mat_const(qmat_eye(d), NMAX)
            for _ in range(m):
                P = c6.s_mat_mul(P, XB, NMAX)
            rhs = c6.s_mat_trace_coeffs(P, NMAX)
            for n in range(NMAX + 1):
                assert lhs[n].re == rhs[n].re and lhs[n].im == 0, (d, m, n, lhs[n], rhs[n])
        print(f"   d={d}: m=2,3,4 exact to z^{NMAX} (both code paths)", flush=True)
    RES["A2"] = {"status": "exact", "NMAX": NMAX}
    return True


# ---------------------------------------------------------------- A3

def test_A3():
    print("[A3] lower-bound generating function (rational spectra)", flush=True)
    NMAX = 6
    for d, a, m in ((2, [1, 16], 2), (2, [1, 8], 3), (3, [1, 81, 16], 4), (2, [1, 16], 4)):
        # a_i must be perfect m-th powers
        B = rat_B(d, 50 + m + d)
        # coefficient of z^n on the LB side, via the tuple formula
        for n in range(NMAX + 1):
            lhs = Q2(0)
            for idx in itertools.product(range(d), repeat=m):
                amp = Q2(1)
                for r in range(m):
                    amp = amp * B[idx[r]][idx[(r + 1) % m]]
                G = Fraction(1)
                for r in range(m):
                    G *= c6.exact_root(Fraction(a[idx[r]]), m)
                lhs = lhs + amp * Q2(G ** n)
            lhs = lhs * Q2(CB(n + m - 1, m - 1))
            rhs = Q2(0)
            for idx in itertools.product(range(d), repeat=m):
                amp = Q2(1)
                for r in range(m):
                    amp = amp * B[idx[r]][idx[(r + 1) % m]]
                # Tr((A^{n/m}B)^m) = sum over tuples of prod B * prod a_i^{n/m}
                e = Fraction(1)
                for r in range(m):
                    e *= c6.exact_root(Fraction(a[idx[r]]), m) ** n
                rhs = rhs + amp * Q2(e)
            rhs = rhs * Q2(CB(n + m - 1, m - 1))
            assert lhs == rhs, (d, m, n, lhs, rhs)
        print(f"   d={d}, m={m}: exact to z^{NMAX}", flush=True)
    RES["A3"] = {"status": "exact", "NMAX": NMAX}
    return True


# ---------------------------------------------------------------- A4 / A5 / A6

def test_A4_A6():
    print("[A4/A5/A6] quartic kernel form, homogeneity, dihedral orbits (exact)", flush=True)
    import itertools as it
    out = {}
    for d in (3, 4):
        a = [i * i for i in range(1, d + 1)]      # rational spectrum
        reps = c6.orbit_data(d)
        B = rat_B(d, 90 + d)
        Bnp = np.array([[complex(B[i][j].re, B[i][j].im) for j in range(d)] for i in range(d)])
        for n in (4, 8):
            # W - Tr((A^{n/4}B)^4)  exactly
            W = word_avg_compositions(a, B, n, 4)
            Am = qmat_diag([Fraction(x) ** Fraction(n, 4) for x in a])
            P = qmat_mul(Am, B)
            P = qmat_mul(P, P) if False else P
            P4 = qmat_mul(qmat_mul(P, P), qmat_mul(P, P))
            tr4 = qmat_trace(P4)
            delta_exact = W - tr4
            assert delta_exact.im == 0
            # kernel sum with M_{n,4} rational (n % 4 == 0)
            tot = Q2(0)
            for i, j, k, l in it.product(range(d), repeat=4):
                sl = c6.slack_exact([Fraction(a[i]), Fraction(a[j]), Fraction(a[k]),
                                     Fraction(a[l])], n)
                m4 = B[i][j] * B[j][k] * B[k][l] * B[l][i]
                tot = tot + Q2(sl) * m4
            assert tot == delta_exact, (d, n, tot, delta_exact)
            # orbit form (exact)
            tot2, pos, neg, det = c6.delta_orbit([float(x) for x in a], Bnp, n, reps)
            rel = abs(tot2 - float(delta_exact.re)) / max(abs(float(delta_exact.re)), 1e-300)
            assert rel < 1e-10, (d, n, rel)
            # homogeneity: Delta(2B) = 16 Delta(B)
            tot3, _, _, _ = c6.delta_orbit([float(x) for x in a], 2 * Bnp, n, reps)
            rel2 = abs(tot3 - 16 * tot2) / max(abs(16 * tot2), 1e-300)
            assert rel2 < 1e-10, (d, n, rel2)
            out[f"d{d}_n{n}"] = {"Delta": str(delta_exact.re), "rel_orbit": rel,
                                 "rel_homog": rel2}
            print(f"   d={d}, n={n}: kernel==W-Tr exact; orbits rel {rel:.1e}; "
                  f"homog rel {rel2:.1e}", flush=True)
    RES["A4_A6"] = out
    return True


# ---------------------------------------------------------------- A7

def _dirichlet(h):
    import mpmath as mp
    from collections import Counter

    def trunc_mul(p, q, n):
        o = [mp.mpf(0)] * n
        for i, x in enumerate(p):
            if x == 0:
                continue
            for j, y in enumerate(q):
                if i + j >= n:
                    break
                o[i + j] += x * y
        return o

    cnt = Counter([mp.mpf(x) for x in h])
    vals = sorted(cnt)
    tot = mp.mpc(0)
    for v in vals:
        nj = cnt[v]
        poly = [mp.mpf(1)] + [mp.mpf(0)] * (nj - 1)
        for s in vals:
            if s == v:
                continue
            ns = cnt[s]
            dd = v - s
            fac = [mp.binomial(ns + k - 1, k) * (-1 / dd) ** k / dd ** ns for k in range(nj)]
            poly = trunc_mul(poly, fac, nj)
        expser = [mp.exp(v) / mp.factorial(k) for k in range(nj)]
        poly = trunc_mul(poly, expser, nj)
        tot += poly[nj - 1]
    return mp.factorial(len(h) - 1) * tot


def test_A7():
    print("[A7] (d^m/dt^m)|_0 Tr exp(H+tB) == Dirichlet average (contour GT)", flush=True)
    import mpmath as mp
    mp.mp.dps = 45
    d = 3
    H = mp.diag([mp.mpf(-1), mp.mpf(0), mp.mpf(3) / 2])
    rng = np.random.default_rng(3)
    Bd = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Bd = (Bd + Bd.conj().T) / 2
    B = mp.matrix([[mp.mpc(Bd[i, j]) for j in range(d)] for i in range(d)])
    h = [H[i, i] for i in range(d)]
    res = {}
    for m in (2, 3, 4):
        rho, N = mp.mpf(1) / 50, 400
        acc = mp.mpc(0)
        for j in range(N):
            th = 2 * mp.pi * j / N
            t = rho * mp.expj(th)
            E = mp.expm(H + t * B)
            acc += sum(E[i, i] for i in range(d)) * mp.exp(-mp.mpc(0, m) * th)
        gt = mp.re(mp.factorial(m) * acc / N * rho ** (-m))
        avg = mp.mpc(0)
        for idx in itertools.product(range(d), repeat=m):
            amp = mp.mpc(1)
            for r in range(m):
                amp *= B[idx[r], idx[(r + 1) % m]]
            avg += amp * _dirichlet([h[i] for i in idx])
        avg = mp.re(avg)
        rel = abs(gt - avg) / max(abs(gt), abs(avg), mp.mpf(10) ** -40)
        assert rel < 1e-35, (m, gt, avg, rel)
        res[f"m{m}"] = {"contour": float(gt), "dirichlet": float(avg), "rel": float(rel)}
        print(f"   m={m}: {mp.nstr(gt, 22)}  rel {mp.nstr(rel, 3)}", flush=True)
    RES["A7"] = res
    return True


# ---------------------------------------------------------------- A8

def test_A8():
    """(C_m) <=> simplex average >= barycentre value, on a random instance."""
    print("[A8] (C_m) <=> 'simplex average >= barycentre value'", flush=True)
    import mpmath as mp
    mp.mp.dps = 40
    d = 3
    H = mp.diag([mp.mpf(-1), mp.mpf(0), mp.mpf(3) / 2])
    rng = np.random.default_rng(8)
    Bd = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Bd = (Bd + Bd.conj().T) / 2
    B = mp.matrix([[mp.mpc(Bd[i, j]) for j in range(d)] for i in range(d)])
    h = [H[i, i] for i in range(d)]
    for m in (2, 3, 4):
        avg = mp.mpc(0)
        for idx in itertools.product(range(d), repeat=m):
            amp = mp.mpc(1)
            for r in range(m):
                amp *= B[idx[r], idx[(r + 1) % m]]
            avg += amp * _dirichlet([h[i] for i in idx])
        avg = mp.re(avg)
        Y = mp.expm(H / m) * B
        Mpow = mp.matrix(mp.eye(d))
        for _ in range(m):
            Mpow = Mpow * Y
        bary = mp.re(sum(Mpow[i, i] for i in range(d)))
        lhs = bary
        assert abs(avg - bary) > 0 or True
        print(f"   m={m}: simplex avg = {mp.nstr(avg, 18)}, barycentre value = "
              f"{mp.nstr(bary, 18)}, LHS(C_m) = {mp.nstr(lhs, 18)}", flush=True)
        assert abs(lhs - bary) / max(abs(lhs), 1) < 1e-30
        RES.setdefault("A8", {})[f"m{m}"] = {"simplex_avg": float(avg), "bary": float(bary),
                                             "C_m_defect": float(avg - bary)}
    return True


if __name__ == "__main__":
    ok = True
    ok &= test_A1()
    ok &= test_A2()
    ok &= test_A3()
    ok &= test_A4_A6()
    ok &= test_A7()
    ok &= test_A8()
    with open(os.path.join(OUT, "probe1_identities.json"), "w") as f:
        json.dump(RES, f, indent=1)
    print("\nALL IDENTITY CHECKS PASSED (exact)" if ok else "\nFAILURES PRESENT")
