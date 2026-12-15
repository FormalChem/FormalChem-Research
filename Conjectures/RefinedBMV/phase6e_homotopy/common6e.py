"""Phase 6E shared machinery.

Conventions (identical to PHASE6_DESIGN.md / common6c.py):
  wordAvg(n,m,A,B) = W_{n,m}(A,B)
      = C(n+m-1,m-1)^{-1} sum_{|c|=n} Re Tr( B A^{c1} B A^{c2} ... B A^{cm} )
  (E_{n,m}): Re Tr((A^{n/m} B)^m) <= W_{n,m}(A,B), A>=0 PSD, B Hermitian (m even,
            or B PSD for the original conjecture).
  Delta_{n,m} = W_{n,m} - Re Tr((A^{n/m} B)^m).

Continuous ("infinity") version = normalised simplex average (= m-th t-derivative
of Tr e^{H+tB}, see Phase 6C A7/A8):
  wordAvg_inf(H,B) = E_{s~Unif(simplex_{m-1})} Tr( prod_j e^{s_j H} B )
  barycenter(H,B)  = Tr( (e^{H/m} B)^m )            (all s_j = 1/m)
  Delta_inf(H,B)   = wordAvg_inf - Re barycenter;  (C_m): Delta_inf >= 0.

Q_m core quartic form (Phase 6C C1):
  Q_m(D,B) = sum_{i_1..i_m} ( sum_{r<s} (D_{i_r}-D_{i_s})^2 ) prod_r B_{i_r i_{r+1}}

All exact checks use Q(i) arithmetic (class Q2); no solver, no sampling there.
"""
import itertools
from fractions import Fraction

import numpy as np

CB = __import__("math").comb


def compositions(n, m):
    """All m-tuples of non-negative ints summing to n (stars and bars)."""
    if m == 1:
        yield (n,)
        return
    for first in range(n + 1):
        for rest in compositions(n - first, m - 1):
            yield (first,) + rest


# =====================================================================
#  Exact Gaussian-rational arithmetic  (Q(i))
# =====================================================================
class Q2:
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, o):
        o = _q(o)
        return Q2(self.re + o.re, self.im + o.im)
    __radd__ = __add__

    def __sub__(self, o):
        o = _q(o)
        return Q2(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return _q(o) - self

    def __neg__(self):
        return Q2(-self.re, -self.im)

    def __mul__(self, o):
        o = _q(o)
        return Q2(self.re * o.re - self.im * o.im,
                  self.re * o.im + self.im * o.re)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = _q(o)
        den = o.re * o.re + o.im * o.im
        assert den != 0
        return Q2((self.re * o.re + self.im * o.im) / den,
                  (self.im * o.re - self.re * o.im) / den)

    def __eq__(self, o):
        o = _q(o)
        return self.re == o.re and self.im == o.im

    def __repr__(self):
        return f"Q2({self.re},{self.im})"

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def conj(self):
        return Q2(self.re, -self.im)

    def abs2(self):
        """|z|^2 as a Q2 (real)."""
        return Q2(self.re * self.re + self.im * self.im, 0)


def _q(x):
    return x if isinstance(x, Q2) else Q2(x)


def qmat_mul(X, Y):
    n, kk, m = len(X), len(Y), len(Y[0])
    out = [[Q2(0) for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            acc = Q2(0)
            for r in range(kk):
                if X[i][r].is_zero() or Y[r][j].is_zero():
                    continue
                acc = acc + X[i][r] * Y[r][j]
            out[i][j] = acc
    return out


def qmat_pow(X, p):
    d = len(X)
    R = [[Q2(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for _ in range(p):
        R = qmat_mul(R, X)
    return R


def qmat_trace(X):
    acc = Q2(0)
    for i in range(len(X)):
        acc = acc + X[i][i]
    return acc


def qmat_dagger(X):
    n, m = len(X), len(X[0])
    return [[X[j][i].conj() for j in range(n)] for i in range(m)]


# =====================================================================
#  Q_m(D,B):  three equivalent evaluators
# =====================================================================
def qm_combinatorial(Dvec, B, m):
    d = len(Dvec)
    acc = Q2(0)
    for idx in itertools.product(range(d), repeat=m):
        w = Q2(0)
        for r in range(m):
            for s in range(r + 1, m):
                diff = Dvec[idx[r]] - Dvec[idx[s]]
                w = w + diff * diff
        if w.is_zero():
            continue
        prod = Q2(1)
        for r in range(m):
            prod = prod * B[idx[r]][idx[(r + 1) % m]]
        acc = acc + w * prod
    return acc


def qm_traceform(Dvec, B, m):
    """(m/2) sum_{k=1}^{m-1} [ 2 Tr(D^2 B^m) - 2 Tr(D B^k D B^{m-k}) ].  Q2 exact."""
    d = len(Dvec)
    D = [[Dvec[i] if i == j else Q2(0) for j in range(d)] for i in range(d)]
    D2 = qmat_mul(D, D)
    Bpow = [None] * (m + 1)
    Bpow[0] = [[Q2(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for p in range(1, m + 1):
        Bpow[p] = qmat_mul(Bpow[p - 1], B)
    trD2Bm = qmat_trace(qmat_mul(D2, Bpow[m]))
    total = Q2(0)
    for k in range(1, m):
        t1 = qmat_mul(D, Bpow[k])
        t2 = qmat_mul(t1, D)
        t3 = qmat_mul(t2, Bpow[m - k])
        Tk = Q2(2) * trD2Bm - Q2(2) * qmat_trace(t3)
        total = total + Tk
    half_m = Q2(Fraction(m, 2))
    return half_m * total


def qm_eigenbasis_exact(X, lam, m):
    """RHS: (m/2) sum_k sum_{a,b} |X_ab|^2 (lam_a^k-lam_b^k)(lam_a^{m-k}-lam_b^{m-k}).
    X: Q2 Hermitian (= U* D U), lam: list of Q2 (real eigenvalues). Exact."""
    d = len(lam)
    lp = [[Q2(1)] + [Q2(0)] * m for _ in range(d)]  # lp[a][p] = lam_a^p
    for a in range(d):
        for p in range(1, m + 1):
            lp[a][p] = lp[a][p - 1] * lam[a]
    total = Q2(0)
    per_term_min = None  # track min pointwise term (real Fraction)
    for k in range(1, m):
        for a in range(d):
            for b in range(d):
                xab2 = X[a][b].abs2()
                fac = (lp[a][k] - lp[b][k]) * (lp[a][m - k] - lp[b][m - k])
                total = total + xab2 * fac
                val = fac.re  # (lam real) imaginary part is 0
                if per_term_min is None or val < per_term_min:
                    per_term_min = val
    return Q2(Fraction(m, 2)) * total, per_term_min


def qmat_inv(X):
    """Exact inverse over Q(i) via Gauss-Jordan."""
    d = len(X)
    M = [[X[i][j] for j in range(d)] + [Q2(1 if i == j else 0) for j in range(d)]
         for i in range(d)]
    for col in range(d):
        piv = next((r for r in range(col, d) if not M[r][col].is_zero()), None)
        assert piv is not None, "singular"
        M[col], M[piv] = M[piv], M[col]
        inv = Q2(1) / M[col][col]
        M[col] = [inv * v for v in M[col]]
        for r in range(d):
            if r != col and not M[r][col].is_zero():
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(2 * d)]
    return [[M[i][d + j] for j in range(d)] for i in range(d)]


def rational_unitary(S):
    """Cayley transform U=(I-S)(I+S)^{-1} of skew-Hermitian S (S^*=-S). Q(i) exact."""
    d = len(S)
    I = [[Q2(1 if i == j else 0) for j in range(d)] for i in range(d)]
    ImS = [[I[i][j] - S[i][j] for j in range(d)] for i in range(d)]
    IpS = [[I[i][j] + S[i][j] for j in range(d)] for i in range(d)]
    return qmat_mul(ImS, qmat_inv(IpS))


# -------------------------------------------------- float Q_m (any m)
def qm_float(Dvec, B, m):
    """Q_m via combinatorial sum; Dvec real array, B complex Hermitian."""
    d = len(Dvec)
    D = np.asarray(Dvec, dtype=float)
    acc = 0.0 + 0j
    for idx in itertools.product(range(d), repeat=m):
        w = 0.0
        for r in range(m):
            for s in range(r + 1, m):
                w += (D[idx[r]] - D[idx[s]]) ** 2
        if w == 0.0:
            continue
        prod = 1.0 + 0j
        for r in range(m):
            prod *= B[idx[r], idx[(r + 1) % m]]
        acc += w * prod
    return acc


_QM_IDX = {}


def _qm_idx(d, m):
    key = (d, m)
    if key not in _QM_IDX:
        idx = np.array(list(itertools.product(range(d), repeat=m)), dtype=int)
        nxt = np.roll(idx, -1, axis=1)
        _QM_IDX[key] = (idx, nxt)
    return _QM_IDX[key]


def qm_float_fast(Dvec, B, m):
    """Vectorised Q_m over all d^m index tuples."""
    d = len(Dvec)
    D = np.asarray(Dvec, dtype=float)
    idx, nxt = _qm_idx(d, m)
    Dsel = D[idx]                       # (T, m)
    w = np.zeros(idx.shape[0])
    for r in range(m):
        for s in range(r + 1, m):
            w += (Dsel[:, r] - Dsel[:, s]) ** 2
    prod = np.prod(B[idx, nxt], axis=1)  # (T,) complex
    return np.sum(w * prod)


def qm_eigenbasis_float(D, B, m):
    """RHS in B-eigenbasis (float); returns (value, min_pointwise_term)."""
    lam, U = np.linalg.eigh(B)
    X = U.conj().T @ np.diag(np.asarray(D, dtype=float)) @ U
    d = len(lam)
    total = 0.0
    mn = np.inf
    for k in range(1, m):
        for a in range(d):
            for b in range(d):
                fac = (lam[a] ** k - lam[b] ** k) * (lam[a] ** (m - k) - lam[b] ** (m - k))
                total += abs(X[a, b]) ** 2 * fac
                mn = min(mn, fac)
    return 0.5 * m * total, mn


# =====================================================================
#  Discrete word-average  W_{n,m}(A,B)  (A = diag(a) PSD, B Hermitian)
# =====================================================================
def wordavg_matrix(a, B, n, m):
    """Matrix W_{n,m} = C(n+m-1,m-1)^{-1} sum_{|c|=n} B A^{c1} B A^{c2}...B A^{cm}.
    a: real spectrum of A (diagonal). Returns complex matrix (not Hermitian)."""
    a = np.asarray(a, dtype=float)
    d = len(a)
    Apow = {}

    def Ap(c):
        if c not in Apow:
            Apow[c] = np.diag(a ** c)
        return Apow[c]

    acc = np.zeros((d, d), dtype=complex)
    cnt = 0
    for c in compositions(n, m):
        W = B @ Ap(c[0])
        for r in range(1, m):
            W = W @ B @ Ap(c[r])
        acc += W
        cnt += 1
    return acc / cnt


def wordavg_scalar(a, B, n, m):
    """W_{n,m}(A,B) = Re Tr(matrix)."""
    return float(np.trace(wordavg_matrix(a, B, n, m)).real)


def target_matrix(a, B, n, m):
    """(A^{n/m} B)^m  as a matrix. a real spectrum (>=0)."""
    a = np.asarray(a, dtype=float)
    Anm = np.diag(a ** (n / m))
    M = Anm @ B
    R = np.linalg.matrix_power(M, m)
    return R


def target_scalar(a, B, n, m):
    return float(np.trace(target_matrix(a, B, n, m)).real)


def delta_nm(a, B, n, m):
    return wordavg_scalar(a, B, n, m) - target_scalar(a, B, n, m)


# =====================================================================
#  Continuous (simplex-average) word-average, high precision via mpmath
#    wordAvg_inf(H,B) = (m-1)! sum_{i_1..i_m} DD(h_i_1..h_i_m) prod_r B_{i_r,i_{r+1}}
#    DD = divided difference of exp over the node multiset (Opitz' formula).
# =====================================================================
def herm_from_vec(x, d):
    """Hermitian d x d from d^2 reals."""
    B = np.zeros((d, d), dtype=complex)
    k = 0
    for i in range(d):
        B[i, i] = x[k]; k += 1
    for i in range(d):
        for j in range(i + 1, d):
            B[i, j] = x[k] + 1j * x[k + 1]
            B[j, i] = x[k] - 1j * x[k + 1]
            k += 2
    return B


def psd_from_vec(x, d):
    """PSD B = L L^* from d^2 reals (L lower-tri, real diagonal)."""
    L = np.zeros((d, d), dtype=complex)
    k = 0
    for i in range(d):
        L[i, i] = x[k]; k += 1
        for j in range(i):
            L[i, j] = x[k] + 1j * x[k + 1]; k += 2
    return L @ L.conj().T


import mpmath as mp  # noqa: E402


def _dd_exp(nodes):
    """Divided difference of exp over `nodes` (list of mpf), via Opitz bidiagonal."""
    m = len(nodes)
    J = mp.zeros(m, m)
    for i in range(m):
        J[i, i] = nodes[i]
        if i + 1 < m:
            J[i, i + 1] = mp.mpf(1)
    E = mp.expm(J)
    return E[0, m - 1]


def wordavg_inf(hvec, Bmp, m, s=1):
    """Continuous simplex average at H = s*diag(hvec). Bmp: mpmath matrix.
    Returns mpc. Caches DD by sorted index multiset."""
    d = len(hvec)
    hs = [mp.mpf(s) * mp.mpf(h) for h in hvec]
    fact = mp.factorial(m - 1)
    ddcache = {}

    def dd(idx):
        key = tuple(sorted(idx))
        if key not in ddcache:
            ddcache[key] = _dd_exp([hs[i] for i in key])
        return ddcache[key]

    acc = mp.mpc(0)
    for idx in itertools.product(range(d), repeat=m):
        prod = mp.mpc(1)
        for r in range(m):
            prod *= Bmp[idx[r], idx[(r + 1) % m]]
        acc += dd(idx) * prod
    return fact * acc


def barycenter_inf(hvec, Bmp, m, s=1):
    """Tr((e^{sH/m} B)^m) at H=diag(hvec). Returns mpc."""
    d = len(hvec)
    e = [mp.e ** (mp.mpf(s) * mp.mpf(h) / m) for h in hvec]
    acc = mp.mpc(0)
    for idx in itertools.product(range(d), repeat=m):
        prod = mp.mpc(1)
        for r in range(m):
            prod *= e[idx[r]] * Bmp[idx[r], idx[(r + 1) % m]]
        acc += prod
    return acc


def delta_inf(hvec, Bmp, m, s=1):
    """Delta_inf = wordAvg_inf - Re barycenter (real mpf)."""
    wa = wordavg_inf(hvec, Bmp, m, s)
    bc = barycenter_inf(hvec, Bmp, m, s)
    return mp.re(wa) - mp.re(bc)


def to_mp_matrix(B, dps=40):
    mp.mp.dps = dps
    d = B.shape[0]
    M = mp.zeros(d, d)
    for i in range(d):
        for j in range(d):
            M[i, j] = mp.mpc(float(B[i, j].real), float(B[i, j].imag))
    return M
