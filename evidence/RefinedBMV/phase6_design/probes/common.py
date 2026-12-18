"""Shared exact/high-precision machinery for Phase 6 probes.

All arithmetic in mpmath at high DPS.  Ground truth for the m-th derivative of
t -> Tr exp(H + tB) at t = 0 is obtained by a Cauchy/Taylor contour integral
(NOT by any divided-difference formula), so the divided-difference and
simplex representations used below are genuinely *tested*, never assumed.

Conventions
-----------
* `ConjectureE` in the frozen Lean source is
      wordAvg n m A B = C(n+m,m)^{-1} * Tr( sum_{S in powersetCard m of Fin (n+m)} w_S )
  i.e. the arithmetic mean of Tr over ALL C(n+m,m) linear words with n copies
  of A and m copies of B.  Equivalently C(n+m,m)^{-1} [t^m] Tr (A+tB)^{n+m}.
  `word_avg_lean` and `word_avg_poly` compute it two independent ways.
* `word_trace_eig` computes Re Tr(B A^{c0} B ... B A^{c_{m-1}}) for real c.
"""

import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import random
import mpmath as mp


# ---------------------------------------------------------------- basic utils

def rng_new(seed):
    return random.Random(seed)


def u(rng):
    """Uniform in [-1,1] at full working precision."""
    return mp.mpf(rng.random()) * 2 - 1


def rand_matrix(d, rng, complex_entry=True, hermitian=True):
    A = mp.zeros(d, d)
    for i in range(d):
        for j in range(i, d):
            if i == j:
                A[i, j] = mp.mpf(u(rng))
            else:
                re = u(rng)
                im = u(rng) if complex_entry else mp.mpf(0)
                A[i, j] = mp.mpc(re, im)
                A[j, i] = mp.mpc(re, -im) if hermitian else mp.mpc(re, im)
    return A


def herm(d, rng, complex_entry=True):
    return rand_matrix(d, rng, complex_entry, hermitian=True)


def herm_psd(d, rng, complex_entry=True, rank=None):
    """B = L L^* (PSD; full rank by default)."""
    L = mp.zeros(d, d)
    r = rank if rank else d
    for i in range(d):
        for j in range(min(i, r - 1) + 1):
            re = u(rng)
            im = u(rng) if (complex_entry and i != j) else mp.mpf(0)
            L[i, j] = mp.mpc(re, im)
        if i >= r:
            pass
    B = L * L.H
    return B


def diag(vals):
    d = len(vals)
    M = mp.zeros(d, d)
    for i, v in enumerate(vals):
        M[i, i] = v
    return M


def trace(M):
    return mp.fsum([M[i, i] for i in range(M.rows)])


def relerr(x, y):
    x, y = mp.mpc(x), mp.mpc(y)
    den = max(abs(x), abs(y), mp.mpf(10) ** (-300))
    return abs(x - y) / den


# ------------------------------------------------- Taylor coeff of Tr exp(H+tB)
# GROUND TRUTH.  Contour integral on |t| = rho:
#    [t^k] F = (1/2pi) int_0^{2pi} F(rho e^{i th}) e^{-i k th} rho^{-k} dth,
# evaluated by the trapezoid rule on N nodes.  F is entire, so aliasing is
# O(rho^N) times sup_j |F^{(k+jN)}(0)/(k+jN)!|; rho = 1/50, N = 440 at dps >= 60
# makes it far below 1e-50.

def taylor_coeff_tr_exp(H, B, k, rho=None, N=440):
    rho = rho if rho is not None else mp.mpf(1) / 50
    tot = mp.mpc(0)
    for n in range(N):
        th = 2 * mp.pi * n / N
        t = rho * mp.expj(th)
        tot += trace(mp.expm(H + t * B)) * mp.exp(-mp.mpc(0, k) * th)
    return (tot / N) * rho ** (-k)


def deriv_tr_exp(H, B, k, **kw):
    return mp.factorial(k) * taylor_coeff_tr_exp(H, B, k, **kw)


# ------------------------------------------------- divided differences of exp

def _trunc_mul(p, q, n):
    out = [mp.mpc(0)] * n
    for i, x in enumerate(p):
        if x == 0:
            continue
        for j, y in enumerate(q):
            if i + j >= n:
                break
            if y != 0:
                out[i + j] += x * y
    return out


def simplex_kernel(h):
    """D(h) = int_{Delta_{m-1}} exp(sum_r s_r h_r) ds   (m = len(h)).

    Exact and valid for repeated nodes.  Uses the residue representation
        D = sum_j Res_{z=h_j} [ e^z / prod_r (z - h_r) ]
          = sum_j [w^{n_j-1}] { e^{h_j+w} * prod_{s != j} (w + h_j - h_s)^{-n_s} },
    where n_j is the multiplicity of the distinct value h_j.  Verified against
    the classical distinct-node formula sum_j e^{h_j}/prod_{s!=j}(h_j-h_s).
    """
    from collections import Counter
    cnt = Counter([mp.mpf(x) for x in h])
    vals = sorted(cnt)
    m = len(h)
    tot = mp.mpc(0)
    for v in vals:
        nj = cnt[v]
        poly = [mp.mpf(1)] + [mp.mpf(0)] * (nj - 1)
        for s in vals:
            if s == v:
                continue
            ns = cnt[s]
            d = v - s
            # (w + d)^{-ns} = d^{-ns} (1 + w/d)^{-ns} = d^{-ns} sum_k C(ns+k-1,k)(-w/d)^k
            fac = [mp.binomial(ns + k - 1, k) * (-1 / d) ** k / d ** ns for k in range(nj)]
            poly = _trunc_mul(poly, fac, nj)
        expser = [mp.exp(v) / mp.factorial(k) for k in range(nj)]
        poly = _trunc_mul(poly, expser, nj)
        tot += poly[nj - 1]
    return tot


def simplex_average_kernel(h):
    """S(h) = (1/vol Delta_{m-1}) int_{Delta_{m-1}} exp(sum s_r h_r) ds
            = (m-1)! * D(h)."""
    return mp.factorial(len(h) - 1) * simplex_kernel(h)


# ------------------------------------------------- word traces  (eigenbasis)

def word_trace_eig(a, B, cs):
    """Tr(B A^{c0} B A^{c1} ... B A^{c_{m-1}}) with A = diag(a), m = len(cs)."""
    d = len(a)
    m = len(cs)
    pa = [[mp.exp(cs[r] * mp.log(a[i])) for i in range(d)] for r in range(m)]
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


# ------------------------------------------------- word average (Lean definition)

def word_avg_lean(a, B, n, m):
    """C(n+m,m)^{-1} * sum over all letter patterns with exactly m B's of Tr(word).

    Propagates the full matrix of partial sums over patterns.
    """
    d = len(a)
    N = n + m
    from collections import defaultdict
    cur = {(i, j, 0): (mp.mpc(1) if i == j else mp.mpc(0))
           for i in range(d) for j in range(d)}
    for _ in range(N):
        nxt = defaultdict(lambda: mp.mpc(0))
        for (i, j, nb), val in cur.items():
            if val == 0:
                continue
            for k in range(d):
                if a[k] != 0:
                    w = val * a[k]
                    if j == k:
                        nxt[(i, k, nb)] += w
            if nb < m:
                for k in range(d):
                    bk = B[j, k]
                    if bk != 0:
                        nxt[(i, k, nb + 1)] += val * bk
        cur = nxt
    tot = mp.mpc(0)
    for (i, j, nb), val in cur.items():
        if nb == m and i == j:
            tot += val
    return tot / mp.binomial(n + m, m)


def polymul(p, q):
    out = [mp.mpc(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x == 0:
            continue
        for j, y in enumerate(q):
            if y != 0:
                out[i + j] += x * y
    return out


def polyadd(p, q):
    L = max(len(p), len(q))
    out = [mp.mpc(0)] * L
    for i in range(L):
        if i < len(p):
            out[i] += p[i]
        if i < len(q):
            out[i] += q[i]
    return out


def word_avg_poly(a, B, n, m):
    """Independent check: [t^m] Tr (A+tB)^{n+m} / C(n+m,m)."""
    d = len(a)
    N = n + m
    A = diag(a)
    ent = [[[A[i, j], B[i, j]] for j in range(d)] for i in range(d)]
    P = [[([mp.mpc(1)] if i == j else [mp.mpc(0)]) for j in range(d)] for i in range(d)]
    for _ in range(N):
        Q = [[[mp.mpc(0)] for _ in range(d)] for _ in range(d)]
        for i in range(d):
            for j in range(d):
                acc = [mp.mpc(0)]
                for k in range(d):
                    acc = polyadd(acc, polymul(P[i][k], ent[k][j]))
                Q[i][j] = acc
        P = Q
    tot = [mp.mpc(0)]
    for i in range(d):
        tot = polyadd(tot, P[i][i])
    c = tot[m] if m < len(tot) else mp.mpc(0)
    return c / mp.binomial(n + m, m)


# ------------------------------------------- complete homogeneous symmetric poly

def h_complete(x, n):
    """Complete homogeneous symmetric polynomial h_n(x_1,...,x_s).

    Newton's identity:  h_0 = 1,  h_k = (1/k) sum_{j=1..k} p_j h_{k-j},
    with p_j = sum_i x_i^j.  Equivalently  h_n = sum_{c_1+..+c_s=n} prod x_i^{c_i}.
    """
    s = len(x)
    h = [mp.mpc(1)] + [mp.mpc(0)] * n
    p = [mp.mpc(0)] * (n + 1)
    for j in range(1, n + 1):
        p[j] = mp.fsum([x[i] ** j for i in range(s)])
    for k in range(1, n + 1):
        acc = mp.mpc(0)
        for j in range(1, k + 1):
            acc += p[j] * h[k - j]
        h[k] = acc / k
    return h[n]


def word_avg_hsym(a, B, n, m):
    """W_{n,m} via the complete-homogeneous closed form

        W = C(n+m-1,m-1)^{-1} * sum_{i_1..i_m} (prod_r B[i_r,i_{r+1}]) h_n(a_{i_1},...,a_{i_m}).

    Equivalent to the cyclic-composition average; O(d^m * n).
    """
    d = len(a)
    tot = mp.mpc(0)
    for idx in itertools.product(range(d), repeat=m):
        amp = mp.mpc(1)
        for r in range(m):
            amp *= B[idx[r], idx[(r + 1) % m]]
        if amp == 0:
            continue
        tot += amp * h_complete([a[i] for i in idx], n)
    return tot / mp.binomial(n + m - 1, m - 1)
