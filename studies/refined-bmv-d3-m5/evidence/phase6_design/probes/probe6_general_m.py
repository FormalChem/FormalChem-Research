"""probe6: mechanism of the (dagger) failure + general order m >= 5.

Parts
  S1  dihedral-orbit decomposition of the witness defect at m = 4: which orbits
      are negative, and which positive orbits rescue the averaged statement.
  S2  does (dagger_m) fail for EVERY even m >= 4?  direct test at m = 6, 8.
  S3  general m = 5,6,7,8: minimise (E_{n,m}) over Hermitian (m even) / PSD
      (m odd) B -- overflow-safe long-double complete-homogeneous recursion.
  S4  (C_m) for m = 5,6: exact simplex kernel, minimise over B.
  S5  convexity of c -> Re f at d = 5 (must fail, by S1 + the D_m argument).

Run:  python3 -B probe6_general_m.py
"""
import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import sys
from math import comb
import numpy as np
import mpmath as mp
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import simplex_average_kernel
from probe3_decisive import Table, B_families, herm_param_matrix, nparam

mp.mp.dps = 50
LD = np.longdouble


# ------------------------------------------------------------- overflow-safe h_n
def hvec_ld(idx, lab, m, n):
    a = np.exp(lab.astype(LD))[idx].astype(LD)
    T = idx.shape[0]
    if n == 0:
        return np.ones(T, dtype=LD)
    p = np.empty((n + 1, T), dtype=LD)
    p[0] = LD(m)
    for j in range(1, n + 1):
        p[j] = np.power(a, j).sum(axis=1)
    h = np.empty((n + 1, T), dtype=LD)
    h[0] = LD(1)
    for k in range(1, n + 1):
        acc = np.zeros(T, dtype=LD)
        for j in range(1, k + 1):
            acc += p[j] * h[k - j]
        h[k] = acc / LD(k)
    return h[n]


def amps_of(idx, B, m):
    out = np.ones(idx.shape[0], dtype=complex)
    for r in range(m):
        out *= B[idx[:, r], idx[:, (r + 1) % m]]
    return out


# ----------------------------------------------------------------------- S1
def test_S1():
    print("== S1  dihedral-orbit anatomy of the (dagger_4) witness ==")
    d = 5
    lams = np.array([-8.0, 0.0, 0.0, 0.0, 8.0])
    Bn, sc = B_families(d, seed=d)['herm_complex']
    Bn = Bn / sc
    idx = np.array(list(itertools.product(range(d), repeat=4)))
    amps = amps_of(idx, Bn, 4)
    LAM = lams[idx]
    c = np.array([0.5, 0.5, 0.0, 0.0])
    sl = np.exp(LAM @ c) - np.exp(LAM.sum(axis=1) / 4.0)
    contrib = amps.real * sl

    # group by cyclic rotation orbit
    seen = set()
    rows = []
    for t in range(idx.shape[0]):
        key = tuple(idx[t])
        if key in seen:
            continue
        orb = set()
        for k in range(4):
            orb.add(tuple(np.roll(idx[t], k)))
        seen |= orb
        members = [i for i in range(idx.shape[0]) if tuple(idx[i]) in orb]
        rows.append((float(contrib[members].sum()), tuple(idx[t]),
                     float(amps[members[0]].real), float(sl[members].sum())))
    rows.sort()
    print("   most negative cyclic orbits:")
    for r in rows[:5]:
        print(f"      sum slack*amp = {r[0]:+.4e}   idx={r[1]}  Re amp={r[2]:+.4e}"
              f"  sum slack={r[3]:+.4e}")
    print("   most positive cyclic orbits:")
    for r in rows[-5:]:
        print(f"      sum slack*amp = {r[0]:+.4e}   idx={r[1]}  Re amp={r[2]:+.4e}"
              f"  sum slack={r[3]:+.4e}")
    neg = sum(r[0] for r in rows if r[0] < 0)
    pos = sum(r[0] for r in rows if r[0] > 0)
    print(f"   total negative-orbit mass = {neg:+.6e}")
    print(f"   total positive-orbit mass = {pos:+.6e}")
    print(f"   net (dagger_4) defect     = {neg + pos:+.6e}")
    print("   => the negative orbits are NEARLY cancelled; the pointwise route is")
    print("      dead and only the averaged statement has a chance.")


# ----------------------------------------------------------------------- S2
def test_S2():
    print("== S2  does (dagger_m) fail for every even m >= 4? ==")
    rng = np.random.default_rng(4711)
    for m in (4, 6, 8):
        d = 4
        tab = Table(d, m)
        idx = tab.idx
        LAM = None
        for lab_kind in ('extreme', 'spread'):
            lab = np.array([-6.0] + [0.0] * (d - 2) + [6.0]) if lab_kind == 'extreme' \
                else np.linspace(-2, 2, d)
            LAMt = lab[idx]
            for fam, (B, sc) in B_families(d, seed=7).items():
                amps = amps_of(idx, B / sc, m)
                c0 = np.full(m, 1.0 / m)
                best = (1e300, None)
                for s in range(25):
                    c = rng.dirichlet(np.ones(m))
                    lr = 0.2
                    for it in range(900):
                        e = np.exp(LAMt @ c)
                        g = (amps.real * e) @ LAMt
                        c = c - lr * (g - g.mean())
                        c = np.clip(c, 0, 1)
                        c = c / c.sum()
                        if it % 300 == 299:
                            lr *= 0.4
                    v = float(amps.real @ (np.exp(LAMt @ c) - np.exp(LAMt @ c0)))
                    if v < best[0]:
                        best = (v, c.copy())
                flag = "  <== (dagger) FALSE" if best[0] < -1e-6 else ""
                if abs(best[0]) < 1e-6:
                    flag = "  (touching 0)"
                print(f"   m={m} {lab_kind:7s} {fam:24s}: min defect = {best[0]:+.4e}"
                      f"  c={np.round(best[1],3)}{flag}")


# ----------------------------------------------------------------------- S3
def test_S3():
    print("== S3  general m=5..8: minimise (E_{n,m}) over admissible B ==")
    from scipy.optimize import minimize
    rng = np.random.default_rng(606)
    for m in (5, 6, 7, 8):
        d = 4
        lab = np.linspace(-0.7, 0.7, d)
        idx = np.array(list(itertools.product(range(d), repeat=m)))
        hv = {n: hvec_ld(idx, lab, m, n) for n in (1, 2, 3, 5, 9)}
        a = np.exp(lab.astype(LD))
        print(f"   --- m={m}, d={d} ---")
        for n in (1, 2, 3, 5, 9):
            den = comb(n + m - 1, m - 1)
            def f(p, n=n):
                B = herm_param_matrix(p, d)
                nb = np.linalg.norm(B)
                if nb == 0 or not np.isfinite(nb):
                    return 0.0
                B = B / nb
                amps = amps_of(idx, B, m)
                W = float((amps.real @ hv[n].astype(float)) / den)
                M = np.diag(np.exp(lab * n / m)) @ B
                lhs = float(np.real(np.trace(np.linalg.matrix_power(M, m))))
                return W - lhs
            best = (1e300, None)
            for s in range(8):
                r = minimize(f, rng.normal(size=nparam(d)), method='L-BFGS-B',
                             options=dict(maxiter=400, ftol=1e-16, gtol=1e-14))
                if r.fun < best[0] and np.isfinite(r.fun):
                    best = (r.fun, r.x)
            print(f"      n={n}: min (E) defect = {best[0]:+.4e}")


# ----------------------------------------------------------------------- S4
def test_S4():
    print("== S4  (C_m) for m=5,6 : exact simplex kernel, minimise over B ==")
    from scipy.optimize import minimize
    for m in (5, 6):
        d = 3
        lab = np.linspace(-1.2, 1.2, d)
        idx = np.array(list(itertools.product(range(d), repeat=m)))
        K = np.array([float(mp.re(simplex_average_kernel([mp.mpf(lab[i]) for i in tp])))
                      for tp in idx])
        def f(p):
            B = herm_param_matrix(p, d)
            nb = np.linalg.norm(B)
            if nb == 0:
                return 0.0
            B = B / nb
            amps = amps_of(idx, B, m)
            avg = float(amps.real @ K)
            M = np.diag(np.exp(lab / m.astype(float))) @ B
            lhs = float(np.real(np.trace(np.linalg.matrix_power(M, m))))
            return avg - lhs
        best = (1e300, None)
        rng = np.random.default_rng(900 + m)
        for s in range(10):
            r = minimize(f, rng.normal(size=nparam(d)), method='L-BFGS-B',
                         options=dict(maxiter=600, ftol=1e-16, gtol=1e-14))
            if r.fun < best[0] and np.isfinite(r.fun):
                best = (r.fun, r.x)
        print(f"   m={m}, d={d}: min (C_m) defect = {best[0]:+.4e}")


# ----------------------------------------------------------------------- S5
def test_S5():
    print("== S5  convexity at d = 5 (must fail, by S1 + the D_m averaging argument) ==")
    rng = np.random.default_rng(55)
    d, m = 5, 4
    idx = np.array(list(itertools.product(range(d), repeat=m)))
    lab = np.array([-8.0, 0.0, 0.0, 0.0, 8.0])
    LAM = lab[idx]
    worst = 0.0
    for fam, (B, sc) in B_families(d, seed=5).items():
        amps = amps_of(idx, B / sc, m)
        w = 0.0
        for _ in range(300):
            c1 = rng.dirichlet(np.ones(m))
            c2 = rng.dirichlet(np.ones(m))
            mid = 0.5 * (c1 + c2)
            l = float(amps.real @ np.exp(LAM @ mid))
            r = 0.5 * float(amps.real @ (np.exp(LAM @ c1) + np.exp(LAM @ c2)))
            sc_ = max(1e-12, abs(l) + abs(r))
            w = max(w, (l - r) / sc_)
        worst = max(worst, w)
        print(f"   {fam:24s}: max convexity violation = {w:+.3e}"
              f"  {'NOT convex' if w > 2e-9 else 'convex'}")
    print(f"   => worst = {worst:+.3e}")


if __name__ == "__main__":
    test_S1()
    test_S2()
    test_S3()
    test_S4()
    test_S5()
    print("\nprobe6: done")
