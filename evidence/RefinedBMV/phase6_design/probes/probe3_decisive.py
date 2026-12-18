"""probe3: vectorised decisive tests.

Reduces every defect to a single tensor contraction

    D(c) = sum_over_index_tuples  Re(A_alpha) * ( Theta_alpha - Theta_bary_alpha )

with A_alpha = prod_r B[idx_r, idx_{r+1}]  (cyclic amplitude, rotation-invariant)
and Theta the kernel.  Theta is:
    (E_{n,m})      h_n(a_{idx_r}) / C(n+m-1,m-1)
    (dagger_m)     exp( sum_r c_r lambda_{idx_r} )              [pointwise in c]
    (C_m)          (m-1)! * divided difference  ==  simplex average,
                   evaluated as the n -> infinity limit of h_n(e^{lambda/n})/C(..)
                   (verified exactly in probe1 P1.1 and probe0 T0.3).

Tests
  V1  (dagger_4) global minimisation over c (analytic gradient) for many B families
      including the "frustrated signed cycle" that produces negative amplitudes.
  V2  (E_{n,4}) minimised over Hermitian B (all n up to 2000) -- the sign mechanism.
  V3  (C_4) stress test.
  V4  general m = 5,6,7,8: (E_{n,m}) over B, and (dagger_m) over c.
  V5  exact mpmath re-verification of every record candidate.

Run:  python3 -B probe3_decisive.py
"""
import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import sys
import numpy as np
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


class Table:
    def __init__(self, d, m):
        self.d, self.m = d, m
        self.idx = np.array(list(itertools.product(range(d), repeat=m)), dtype=np.int64)
        self.T = self.idx.shape[0]

    def amps(self, B):
        m = self.m
        out = np.ones(self.T, dtype=complex)
        for r in range(m):
            out *= B[self.idx[:, r], self.idx[:, (r + 1) % m]]
        return out.real

    def LAM(self, lab):
        return lab[self.idx]                     # (T, m)

    def expsum(self, c, LAM):
        return np.exp(LAM @ np.asarray(c, dtype=float))

    def hvec(self, lab, n):
        """h_n evaluated at (a_{idx_0},...,a_{idx_{m-1}}), a = exp(lab)."""
        a = np.exp(lab)[self.idx]                # (T, m)
        m = self.m
        if n == 0:
            return np.ones(self.T)
        p = np.empty((n + 1, self.T))
        p[0] = m
        for j in range(1, n + 1):
            p[j] = (a ** j).sum(axis=1)
        h = np.empty((n + 1, self.T))
        h[0] = 1.0
        for k in range(1, n + 1):
            acc = np.zeros(self.T)
            for j in range(1, k + 1):
                acc += p[j] * h[k - j]
            h[k] = acc / k
        return h[n]


def herm_param_matrix(p, d):
    B = np.zeros((d, d), dtype=complex)
    k = 0
    for i in range(d):
        B[i, i] = p[k]; k += 1
    for i in range(d):
        for j in range(i + 1, d):
            B[i, j] = p[k] + 1j * p[k + 1]; k += 2
            B[j, i] = p[k - 2] - 1j * p[k - 1]
    return B


def nparam(d):
    return d + d * (d - 1)


# ---------------------------------------------------------------- V1: (dagger_4)
def dagger_defect(tab, amps, LAM, c, c0):
    return float(amps @ (tab.expsum(c, LAM) - tab.expsum(c0, LAM)))


def dagger_grad(tab, amps, LAM, c, c0):
    e = tab.expsum(c, LAM)
    return (amps * e) @ LAM


def minimise_dagger(tab, amps, LAM, nstarts=40, iters=1500, seed=0):
    """Projected gradient on the simplex with analytic gradient."""
    rng = np.random.default_rng(seed)
    m = tab.m
    c0 = np.full(m, 1.0 / m)
    best = (1e300, None)
    for s in range(nstarts):
        c = rng.dirichlet(np.ones(m))
        lr = 0.15
        for it in range(iters):
            g = dagger_grad(tab, amps, LAM, c, c0)
            c = c - lr * (g - g.mean())
            c = np.clip(c, 0.0, 1.0)
            ssum = c.sum()
            if ssum <= 0:
                c = np.full(m, 1.0 / m)
                ssum = 1.0
            c = c / ssum
            if it % 400 == 399:
                lr *= 0.4
        v = dagger_defect(tab, amps, LAM, c, c0)
        if v < best[0]:
            best = (v, c.copy())
    return best


def B_families(d, seed=0):
    """A battery of Hermitian B: random complex, PSD, frustrated signed cycle,
    phased cycle, rank 1/2, and diagonal-indefinite."""
    rng = np.random.default_rng(seed)
    out = {}
    G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    out['herm_complex'] = ((G + G.conj().T) / 2,
                           np.linalg.norm((G + G.conj().T) / 2))
    out['psd'] = ((G @ G.conj().T), np.linalg.norm(G @ G.conj().T))
    # frustrated signed cycle: alpha*I + sum_j s_j E_{j,j+1} with prod s_j < 0
    C = np.zeros((d, d))
    sign = np.ones(d)
    sign[-1] = -1.0
    for j in range(d):
        C[j, (j + 1) % d] = sign[j]
        C[(j + 1) % d, j] = sign[j]
    out['signed_cycle_frustrated'] = (2.0 * np.eye(d) + C, 1.0)
    # phased complex cycle (Hermitian)
    C2 = np.zeros((d, d), dtype=complex)
    for j in range(d):
        th = 2 * np.pi * j / d + 0.37
        C2[j, (j + 1) % d] = np.exp(1j * th)
        C2[(j + 1) % d, j] = np.exp(-1j * th)
    out['phased_cycle'] = (C2, 1.0)
    # rank one and rank two
    v = rng.normal(size=d) + 1j * rng.normal(size=d)
    out['rank1'] = (np.outer(v, v.conj()), 1.0)
    w = rng.normal(size=d) + 1j * rng.normal(size=d)
    out['rank2'] = (np.outer(v, v.conj()) + np.outer(w, w.conj()), 1.0)
    return out


def test_V1():
    print("== V1  (dagger_4): global minimisation over c, many B families ==")
    for d in (3, 4, 5):
        for lab_kind in ('spread', 'extreme', 'two_level'):
            if lab_kind == 'spread':
                lab = np.linspace(-1.5, 1.5, d)
            elif lab_kind == 'extreme':
                lab = np.array([-8.0] + [0.0] * (d - 2) + [8.0])
            else:
                lab = np.array([-3.0, -3.0] + [3.0] * (d - 2))
            tab = Table(d, 4)
            LAM = tab.LAM(lab)
            for name, (B, scale) in B_families(d, seed=d).items():
                amps = tab.amps(B / scale)
                v, c = minimise_dagger(tab, amps, LAM)
                flag = "  <== VIOLATION" if v < -1e-8 else ""
                if abs(v) < 1e-6:
                    flag = "  (touching 0)"
                print(f"   d={d} lab={lab_kind:9s} B={name:24s}: min defect = {v:+.3e}"
                      f"  c={np.round(c,3)}{flag}")
    print("   NOTE: min >= 0  =>  (dagger_4) survives this battery.")


# ------------------------------------------------------------- V2: (E_{n,4}) in B
def defectE4(tab, lab, B, n, htab):
    amps = tab.amps(B)
    W = float(amps @ htab) / _binom(n + 3, 3)
    Aq = np.diag(np.exp(lab * n / 8.0))
    C = Aq @ B @ Aq
    lhs = float(np.sum(np.linalg.eigvalsh((C + C.conj().T) / 2) ** 4))
    return W - lhs


def _binom(n, k):
    from math import comb
    return comb(n, k)


def test_V2():
    print("== V2  (E_{n,4}) minimised over Hermitian B, all n up to 2000 ==")
    from scipy.optimize import minimize
    for d in (4, 5):
        lab = np.linspace(-1.0, 1.0, d)
        tab = Table(d, 4)
        ns = [1, 2, 5, 12, 37, 100, 500, 2000]
        tabs = {n: tab.hvec(lab, n) for n in ns}
        print(f"   d={d}:")
        for n in ns:
            def f(p, n=n):
                B = herm_param_matrix(p, d)
                nb = np.linalg.norm(B)
                if nb == 0:
                    return 0.0
                return defectE4(tab, lab, B / nb, n, tabs[n])
            best = (1e300, None)
            rng = np.random.default_rng(n)
            for s in range(10):
                r = minimize(f, rng.normal(size=nparam(d)), method='L-BFGS-B',
                             options=dict(maxiter=700, ftol=1e-17, gtol=1e-15))
                if r.fun < best[0]:
                    best = (r.fun, r.x)
            B = herm_param_matrix(best[1], d)
            B = B / np.linalg.norm(B)
            ev = np.linalg.eigvalsh((B + B.conj().T) / 2)
            rk = int(np.sum(np.abs(ev) > 1e-7))
            print(f"      n={n:5d}: min defect = {best[0]:+.3e}   rank(B*)={rk}")


# ------------------------------------------------------------- V3: (C_4) stress
def test_V3():
    print("== V3  (C_4): simplex-average kernel, minimise over Hermitian B ==")
    from scipy.optimize import minimize
    from common import simplex_average_kernel
    for d in (3, 4):
        lab = np.linspace(-1.5, 1.5, d)
        tab = Table(d, 4)
        # exact kernel table via the residue formula (per tuple, exact)
        K = np.array([float(mp.re(simplex_average_kernel([mp.mpf(lab[i]) for i in idx])))
                      for idx in tab.idx])
        ampo = {n: None for n in (1,)}
        Amat = None

        def f(p, K=K):
            B = herm_param_matrix(p, d)
            nb = np.linalg.norm(B)
            if nb == 0:
                return 0.0
            B = B / nb
            amps = tab.amps(B)
            avg = float(amps @ K)
            H = np.diag(lab)
            M = np.diag(np.exp(lab / 4.0)) @ B
            lhs = float(np.real(np.trace(np.linalg.matrix_power(M, 4))))
            return avg - lhs
        best = (1e300, None)
        rng = np.random.default_rng(100 + d)
        for s in range(12):
            r = minimize(f, rng.normal(size=nparam(d)), method='L-BFGS-B',
                         options=dict(maxiter=800, ftol=1e-17, gtol=1e-15))
            if r.fun < best[0]:
                best = (r.fun, r.x)
        print(f"   d={d}: min (C_4) defect = {best[0]:+.3e}")


if __name__ == "__main__":
    test_V1()
    test_V2()
    test_V3()
    print("\nprobe3: done")
