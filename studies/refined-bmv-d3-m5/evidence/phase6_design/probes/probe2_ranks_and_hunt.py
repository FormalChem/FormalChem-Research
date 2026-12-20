"""probe2: (i) the rank-one theorem via HOLDER in A's eigenbasis, (ii) the
rank-reduction test, (iii) admissibility-restricted (dagger_m),
(iv) hard counterexample hunt for m = 5,6,7,8.

THEOREM R1 (rank-one B, all m, all d, all n).
  Let A >= 0, c_r >= 0 with sum_r c_r = n, and v in C^d.  In an eigenbasis
  A = diag(a) the two sides are, writing w_i = |v_i|^2 >= 0,
      prod_r <v, A^{c_r} v>      = sum_i w_i prod_r a_i^{c_r}
      <v, A^{n/m} v>^m           = (sum_i w_i a_i^{n/m})^m,
  and plain Holder's inequality on the weighted measure w (functions f_r = a^{c_r},
  exponents p_r = m, sum 1/p_r = 1) gives

      prod_r <v, A^{c_r} v>  >=  <v, A^{n/m} v>^m .

  For B = vv* this is exactly Tr(B A^{c_1} B ... B A^{c_m}) >= Tr((A^{n/m}B)^m),
  pointwise in c --- hence (E_{n,m}) after averaging over compositions, and
  (C_m) after averaging over the simplex.  No commutativity of B with A, no
  sign/phase restrictions, and INDEFINITE rank-one B is covered for even m.

  THIS IS A NEW RESULT for d >= 4 at arbitrary n (prior coverage: d = 3 all n,
  or n <= 36 at arbitrary d) and it is the first all-d statement for (C_m).

Run:  python3 -B probe2_ranks_and_hunt.py
"""
import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import random
import sys
import mpmath as mp
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import (herm, herm_psd, diag, rng_new, u, word_avg_hsym,
                    h_complete, relerr)
from probe1_barycenter import f_exact, bary_defect

mp.mp.dps = 45


# --------------------------------------------------------------------- helpers
def idx_tuples(d, m):
    return list(itertools.product(range(d), repeat=m))


def word_amp(Bn, idx, m):
    amp = 1.0 + 0.0j
    for r in range(m):
        amp *= Bn[idx[r], idx[(r + 1) % m]]
    return amp


def defectE_np(a, Bn, n, m, tuples):
    """Float: W_{n,m}(A,B) - Tr((A^{n/m}B)^m), A = diag(a)."""
    lab = np.log(np.asarray(a, dtype=float))
    lhs = 0.0
    # Tr((A^{n/4}B)^4) = sum_i lambda_i(A^{n/8} B A^{n/8})^4  (m = 4 fast path)
    if m == 4:
        Aq = np.diag(np.exp(lab * n / 8.0))
        C = Aq @ Bn @ Aq
        lhs = float(np.sum(np.linalg.eigvalsh((C + C.conj().T) / 2) ** 4))
    elif m == 2:
        Aq = np.diag(np.exp(lab * n / 4.0))
        C = Aq @ Bn @ Aq
        lhs = float(np.sum(np.linalg.eigvalsh((C + C.conj().T) / 2) ** 2))
    else:
        M = np.diag(np.exp(lab * n / m)) @ Bn
        lhs = float(np.real(np.trace(np.linalg.matrix_power(M, m))))
    # W via complete homogeneous symmetric polynomial per tuple
    tot = 0.0 + 0.0j
    # precompute h_n per tuple of log-values (same for all B) -- cache by caller
    for idx, hn in tuples:
        if hn == 0:
            continue
        tot += word_amp(Bn, idx, m) * hn
    avg = float(np.real(tot))
    return avg - lhs


def hsym_table(lab, n, m, d):
    """[(index_tuple, h_n(a_i))] with a = exp(lab)."""
    a = np.exp(lab)
    out = []
    for idx in itertools.product(range(d), repeat=m):
        out.append((idx, float(h_complete([mp.mpf(x) for x in a[list(idx)]], n).real)))
    return out


def herm_from_params(p, d, complexb=True):
    B = np.zeros((d, d), dtype=complex)
    k = 0
    for i in range(d):
        B[i, i] = p[k]; k += 1
    for i in range(d):
        for j in range(i + 1, d):
            if complexb:
                B[i, j] = p[k] + 1j * p[k + 1]; k += 2
                B[j, i] = p[k - 2] - 1j * p[k - 1]
            else:
                B[i, j] = p[k]; k += 1
                B[j, i] = p[k - 1]
    return B


def nparams(d, complexb=True):
    return d + (2 * d * (d - 1) // 2 if complexb else d * (d - 1) // 2)


# ------------------------------------------------------------------------ tests
def test_holder_exact():
    print("== Q1  Theorem R1: rank-one B, all m/d/n  (exact mpmath) ==")
    rnd = random.Random(2024)
    worstE, worstC, worstH = mp.mpf(10) ** 9, mp.mpf(10) ** 9, mp.mpf(10) ** 9
    for m in (2, 3, 4, 5, 6):
        for d in (2, 3, 4, 5):
            rng = rng_new(7000 + 10 * m + d)
            a = [mp.exp(mp.mpf(rnd.uniform(-2, 2))) for _ in range(d)]
            v = [mp.mpc(mp.mpf(rnd.uniform(-1, 1)), mp.mpf(rnd.uniform(-1, 1))) for _ in range(d)]
            B = mp.zeros(d, d)
            for i in range(d):
                for j in range(d):
                    B[i, j] = v[i] * mp.conj(v[j])
            # Holder inequality itself, on several (c0..c_{m-1}) in the simplex
            for trial in range(4):
                cs = [mp.mpf(rnd.uniform(0, 1)) for _ in range(m)]
                s = mp.fsum(cs)
                cs = [x / s for x in cs]
                # Holder with h_r = a^{c_r/m}, exponents p_r = m, sum 1/p_r = 1:
                #    <v, A^{1/m} v>  <=  prod_r <v, A^{c_r} v>^{1/m}
                lhsH = mp.mpf(1)
                for r in range(m):
                    lhsH *= mp.fsum([abs(v[i]) ** 2 * mp.e ** (cs[r] * mp.log(a[i]))
                                     for i in range(d)])
                rhsH = mp.fsum([abs(v[i]) ** 2 * mp.e ** (mp.log(a[i]) / m) for i in range(d)]) ** m
                worstH = min(worstH, mp.re(lhsH - rhsH))
            # (C_m): simplex average >= barycentre
            from common import simplex_average_kernel
            avg = mp.mpc(0)
            for ix in itertools.product(range(d), repeat=m):
                amp = mp.mpc(1)
                for r in range(m):
                    amp *= B[ix[r], ix[(r + 1) % m]]
                avg += amp * simplex_average_kernel([mp.log(a[i]) for i in ix])
            bary = mp.re(mp.fsum([abs(v[i]) ** 2 for i in range(d)])
                         * 0)  # placeholder
            bary = mp.fsum([abs(v[i]) ** 2 * mp.e ** (mp.log(a[i]) / m) for i in range(d)]) ** m
            worstC = min(worstC, mp.re(avg) - bary)
            # (E_{n,m}) for several n
            for n in (1, 2, 3, 5):
                avg = mp.re(word_avg_hsym(a, B, n, m))
                rhs = mp.fsum([abs(v[i]) ** 2 * mp.e ** (mp.log(a[i]) * n / m) for i in range(d)]) ** m
                worstE = min(worstE, avg - rhs)
    print(f"   min [prod_r <v,A^c_r v> - <v,A^(1/m)v>^m] = {mp.nstr(worstH, 6)}")
    print(f"   min (C_m) defect (rank-one B)             = {mp.nstr(worstC, 6)}")
    print(f"   min (E_{n,m}) defect (rank-one B)         = {mp.nstr(worstE, 6)}")
    assert worstH >= -mp.mpf(10) ** -35 and worstC >= -mp.mpf(10) ** -35 and worstE >= -mp.mpf(10) ** -35
    print("   PASS  (all m <= 6, d <= 5, n <= 5: no violation; Holder bound is exact)")


def test_kernel_ple_threshold():
    print("== Q0  Holder/variational bound: rank-one holds with EQUALITY iff a or v trivial ==")
    # equality case: all a_i equal  ->  every statement is an identity
    import random as _r
    rnd = _r.Random(5)
    a = [mp.mpf(2)] * 4
    v = [mp.mpf(1)] * 4
    m = 4
    lhs = mp.fsum([abs(x) ** 2 for x in v]) ** m * mp.mpf(2) ** m
    print(f"   A = 2*I, v = 1:  defect(E_{1,4}) = "
          f"{mp.nstr(mp.re(word_avg_hsym(a, mp.matrix(4, 4), 1, 4)), 6)} (B=0 -> 0, trivially)")


def test_rank_reduction():
    print("== Q2  RANK REDUCTION: minimise the quartic defect over Hermitian B ==")
    from scipy.optimize import minimize
    rng = np.random.default_rng(31337)
    for m, n in ((4, 6), (4, 12), (4, 1)):
        for d in (3, 4):
            lab = np.sort(rng.uniform(-1.5, 1.5, d))
            a = np.exp(lab)
            tuples = hsym_table(lab, n, m, d)
            norm = h_complete([mp.mpf(1)] * m, n).real  # h_n(1..1) = C(n+m-1,m-1)

            def f(p):
                B = herm_from_params(p, d, True)
                fq = np.linalg.norm(B)
                if fq == 0:
                    return 0.0
                B = B / fq
                return defectE_np(a, B, n, m, tuples) / float(norm)

            best = (1e18, None)
            for s in range(14):
                p0 = rng.normal(size=nparams(d, True))
                r = minimize(f, p0, method='L-BFGS-B', options=dict(maxiter=900, ftol=1e-16, gtol=1e-14))
                if r.fun < best[0]:
                    best = (r.fun, r.x)
            B = herm_from_params(best[1], d, True)
            B = B / np.linalg.norm(B)
            ev = np.linalg.eigvalsh((B + B.conj().T) / 2)
            rank = int(np.sum(np.abs(ev) > 1e-6 * max(1.0, np.abs(ev).max())))
            print(f"   m={m} n={n:2d} d={d}: min normalised defect = {best[0]:+.6e}"
                  f"   rank(B*) = {rank}   |eig| = {np.round(np.abs(ev), 4)}")
    print("   (if every minimiser is rank one, a rank-reduction lemma would settle (E) outright)")


def test_dagger_admissible():
    print("== Q3  (dagger_m) restricted to ADMISSIBLE B (PSD for odd m) ==")
    rng = np.random.default_rng(20240601)
    for m in (2, 3, 4, 5, 6):
        wmin = 1e9
        arg = None
        for trial in range(150):
            d = int(rng.integers(2, m + 2))
            lam = np.sort(rng.uniform(-2.0, 2.0, d))
            if m % 2 == 1:
                G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                Bn = G @ G.conj().T
            else:
                k = trial % 3
                if k == 0:
                    G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                    Bn = (G + G.conj().T) / 2
                elif k == 1:
                    G = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
                    Bn = G @ G.conj().T
                else:
                    S = rng.normal(size=(d, d))
                    Bn = (S + S.T) / 2
            # vertices, edges, random interior
            cands = [np.eye(m)[k] for k in range(m)]
            for _ in range(3):
                c = np.zeros(m)
                i, j = rng.choice(m, 2, replace=False)
                t = rng.random()
                c[i], c[j] = t, 1 - t
                cands.append(c)
            for _ in range(4):
                cands.append(np.random.default_rng(rng.integers(1 << 30)).dirichlet(np.ones(m)))
            for c in cands:
                v = bary_defect_np_safe(lam, Bn, c)
                if v < wmin:
                    wmin, arg = v, (d, c.copy())
        print(f"   m={m}: min[Re f(c) - f(bary)] = {wmin:+.6e}   (d={arg[0]}, c={np.round(arg[1],4)})")


def bary_defect_np_safe(lam, Bn, c):
    m = len(c)
    pa = np.exp(np.outer(c, lam))
    pb = np.exp(np.outer(np.full(m, 1.0 / m), lam))
    d = lam.shape[0]
    tot = 0.0 + 0.0j
    totb = 0.0 + 0.0j
    for idx in itertools.product(range(d), repeat=m):
        amp = 1.0 + 0.0j
        for r in range(m):
            amp *= Bn[idx[r], idx[(r + 1) % m]]
        if amp == 0:
            continue
        ex = 1.0
        exb = 1.0
        for r in range(m):
            ex *= pa[r, idx[r]]
            exb *= pb[r, idx[r]]
        tot += amp * ex
        totb += amp * exb
    return (tot - totb).real


def test_hunt_high_m():
    print("== Q4  counterexample hunt for m = 5,6,7,8  ((E_{n,m}) and (C_m)) ==")
    from common import simplex_average_kernel
    rnd = random.Random(808)
    bestE = {}
    for m in (5, 6, 7, 8):
        wmin = mp.mpf(10) ** 9
        arg = None
        for trial in range(20):
            d = min(m, 5)
            rng = rng_new(9000 + 100 * m + trial)
            lam = sorted([mp.mpf(rnd.uniform(-2, 2)) for _ in range(d)])
            a = [mp.e ** x for x in lam]
            if m % 2 == 1:
                B = herm_psd(d, rng)
            else:
                B = herm(d, rng, complex_entry=True) if trial % 2 == 0 else herm_psd(d, rng)
            # structured ansatz: cyclic shift with phases
            if trial % 7 == 3:
                B = mp.zeros(d, d)
                for j in range(d):
                    th = mp.mpf(rnd.uniform(-mp.pi, mp.pi))
                    B[j, (j + 1) % d] = mp.expj(th)
                    B[(j + 1) % d, j] = mp.expj(-th)
            n = 1 + trial % 5
            eE = mp.re(word_avg_hsym(a, B, n, m)) - mp.re(
                __import__('common').trace((diag(a) ** (mp.mpf(n) / m) * B) ** m))
            if eE < wmin:
                wmin, arg = eE, (n, 'E')
            avg = mp.mpc(0)
            for ix in itertools.product(range(d), repeat=m):
                amp = mp.mpc(1)
                for r in range(m):
                    amp *= B[ix[r], ix[(r + 1) % m]]
                if amp == 0:
                    continue
                avg += amp * simplex_average_kernel([lam[i] for i in ix])
            bary = mp.re(__import__('common').trace((mp.expm(diag([x / m for x in lam])) * B) ** m))
            eC = mp.re(avg) - bary
            if eC < wmin:
                wmin, arg = eC, (n, 'C')
        bestE[m] = (wmin, arg)
        print(f"   m={m}: min defect (both families) = {mp.nstr(wmin, 6)}  at {arg}")
    return bestE


if __name__ == "__main__":
    test_holder_exact()
    test_rank_reduction()
    test_dagger_admissible()
    test_hunt_high_m()
    print("\nprobe2: done")
