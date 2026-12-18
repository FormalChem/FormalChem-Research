"""Phase 6C shared machinery: exact/fast evaluation of the quartic defect
Delta_{n,4}, its dihedral-orbit decomposition, the averaged ratio R.

Conventions (identical to PHASE6_DESIGN.md §1.1, §2.2):
  W_{n,m}(A,B) = C(n+m-1,m-1)^{-1} sum_{|c|=n} Re Tr(B A^{c1} B ... B A^{cm})
  (E_{n,m})    : Re Tr((A^{n/m} B)^m) <= W_{n,m}(A,B),  A >= 0, B Hermitian (m even)
  Delta_{n,m}  = W_{n,m} - Re Tr((A^{n/m} B)^m)

For m = 4, in the A-eigenbasis with spectrum u:
  Delta_{n,4} = sum_{i,j,k,l} M_{n,4}(u_i,u_j,u_k,u_l) B_ij B_jk B_kl B_li
  M_{n,4}(u)  = h_n(u)/C(n+3,3) - (u1 u2 u3 u4)^{n/4}          >= 0 pointwise (AM-GM)

Dihedral-orbit form (§3.2 of the design):
  Delta = sum_O Slack_O * A_O,   A_O = sum_{alpha in O} prod_r B_{i_r i_{r+1}},
  Slack_O = M_{n,4} on any representative (M is S4-symmetric).

  R     = sum_{A_O<0} |A_O| Slack_O / sum_{A_O>0} A_O Slack_O     (conjecture: < 1)
  delta = Delta / sum_O |A_O| Slack_O = (1-R)/(1+R)
"""

import itertools
from fractions import Fraction

import numpy as np

CB = __import__("math").comb


# --------------------------------------------------------------- exact kernel

def h_n_exact(x, n):
    """Complete homogeneous symmetric polynomial h_n(x), exact over Q."""
    s = len(x)
    h = [Fraction(1)] + [Fraction(0)] * n
    p = [Fraction(0)] * (n + 1)
    for j in range(1, n + 1):
        p[j] = sum(Fraction(x[i]) ** j for i in range(s))
    for k in range(1, n + 1):
        h[k] = sum(p[j] * h[k - j] for j in range(1, k + 1)) / Fraction(k)
    return h[n]


def slack_exact(u, n):
    """M_{n,4}(u) exactly, for rational u > 0 with (u1u2u3u4)^{n/4} rational.

    Rationality of (u1u2u3u4)^{n/4} holds when n % 4 == 0, or when every u_i is
    a perfect fourth power.  Raises otherwise.
    """
    u = [Fraction(x) for x in u]
    gm4 = u[0] * u[1] * u[2] * u[3]
    if n % 4 == 0:
        gm = Fraction(1)
        for _ in range(n // 4):
            gm *= gm4
    else:
        gm = None
        # try perfect fourth powers
        for ui in u:
            nr = Fraction(ui).numerator
            dr = Fraction(ui).denominator
            rn, rd = _i4(nr), _i4(dr)
            if rn is None or rd is None:
                raise ValueError("u_i not a perfect fourth power; pick n %% 4 == 0")
            gm = (gm or Fraction(1)) * Fraction(rn, rd) ** n
    return h_n_exact(u, n) / CB(n + 3, 3) - gm


def _i4(k):
    r = round(k ** 0.25)
    for c in (r - 1, r, r + 1):
        if c > 0 and c ** 4 == k:
            return c
    return None


# --------------------------------------------------------------- float kernel

def h_n(x, n):
    x = np.asarray(x, dtype=float)
    h = np.zeros(n + 1)
    h[0] = 1.0
    p = np.array([0.0] + [float(np.sum(x ** j)) for j in range(1, n + 1)])
    for k in range(1, n + 1):
        h[k] = sum(p[j] * h[k - j] for j in range(1, k + 1)) / k
    return float(h[n])


def slack(u, n):
    u = np.asarray(u, dtype=float)
    return h_n(u, n) / CB(n + 3, 3) - float(np.prod(u)) ** (n / 4.0)


# ------------------------------------------------------ dihedral orbits (m = 4)

_D4 = [(False, 0), (False, 1), (False, 2), (False, 3),
       (True, 0), (True, 1), (True, 2), (True, 3)]


def orbit_data(d):
    """Representatives of the D4 (rotation x reversal) orbits on [d]^4."""
    seen = set()
    reps = []
    for w in itertools.product(range(d), repeat=4):
        if w in seen:
            continue
        orb = set()
        for rev, s in _D4:
            ww = w[::-1] if rev else w
            orb.add(ww[s:] + ww[:s])
        seen |= orb
        reps.append((w, sorted(orb)))
    return reps


def orbit_data_partition(spectrum):
    """Group orbits by the multiset of spectral values (the Slack value).

    Returns a list of (slack_value, [orbit_A_terms]) where each orbit_A_term is
    the list of words of that orbit; the actual A_O is computed per B.
    """
    d = len(spectrum)
    u = np.asarray(spectrum, dtype=float)
    groups = {}
    for rep, orb in orbit_data(d):
        key = round(float(slack([u[i] for i in rep], 4)), 12)  # not used; see below
        groups.setdefault(key, []).append((rep, orb))
    return groups


def delta_orbit(spectrum, B, n, reps):
    """(Delta, pos_mass, neg_mass, details) with Dihedral decomposition."""
    u = np.asarray(spectrum, dtype=float)
    tot = pos = neg = 0.0
    det = []
    for rep, orb in reps:
        A = 0j
        for w in orb:
            p = 1 + 0j
            for r in range(4):
                p *= B[w[r], w[(r + 1) % 4]]
            A += p
        Ar = A.real
        sl = slack([u[i] for i in rep], n)
        det.append((rep, Ar, sl))
        tot += sl * Ar
        if Ar >= 0:
            pos += sl * Ar
        else:
            neg += -Ar * sl
    return tot, pos, neg, det


def ratio_from(det):
    """R and delta from a details list."""
    pos = sum(sl * A for (_, A, sl) in det if A >= 0)
    neg = sum(-sl * A for (_, A, sl) in det if A < 0)
    tot = pos - neg
    denom = pos + neg
    R = (neg / pos) if pos > 0 else float("inf")
    delta = (tot / denom) if denom > 0 else 0.0
    return R, delta, tot, pos, neg


# ------------------------------------------------------- B parametrisations

def herm_vector(x, d):
    """Hermitian d x d from d^2 reals: B_ii = x_i, B_ij = x + i y (i<j)."""
    B = np.zeros((d, d), dtype=complex)
    k = 0
    for i in range(d):
        B[i, i] = x[k]
        k += 1
    for i in range(d):
        for j in range(i + 1, d):
            B[i, j] = x[k] + 1j * x[k + 1]
            B[j, i] = x[k] - 1j * x[k + 1]
            k += 2
    assert k == d * d
    return B


def psd_vector(x, d):
    """PSD B = L L^* from d^2 reals: L lower triangular, real diagonal."""
    L = np.zeros((d, d), dtype=complex)
    k = 0
    for i in range(d):
        L[i, i] = x[k]
        k += 1
        for j in range(i):
            L[i, j] = x[k] + 1j * x[k + 1]
            k += 2
    assert k == d * d
    return L @ L.conj().T


# =====================================================================
#  Exact Gaussian-rational arithmetic (for zero-tolerance verification)
# =====================================================================

class Q2:
    """Exact element of Q(i)."""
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
        return Q2(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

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

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return f"Q2({self.re},{self.im})"

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def conj(self):
        return Q2(self.re, -self.im)


def _q(x):
    return x if isinstance(x, Q2) else Q2(x)


def qmat(d, f):
    """d x d matrix of Q2 from a function f(i,j)."""
    return [[_q(f(i, j)) for j in range(d)] for i in range(d)]


def qmat_mul(X, Y):
    n, m = len(X), len(Y[0])
    k = len(Y)
    out = [[Q2(0) for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            acc = Q2(0)
            for r in range(k):
                if X[i][r].is_zero() or Y[r][j].is_zero():
                    continue
                acc = acc + X[i][r] * Y[r][j]
            out[i][j] = acc
    return out


def qmat_trace(X):
    return sum((X[i][i] for i in range(len(X))), Q2(0))


def qmat_eye(d):
    return [[Q2(1 if i == j else 0) for j in range(d)] for i in range(d)]


def qmat_diag(vals):
    d = len(vals)
    return [[_q(vals[i]) if i == j else Q2(0) for j in range(d)] for i in range(d)]


# --- truncated power-series matrices in z (coefficient lists of Q2) --------

def s_mat_const(M, N):
    """Constant series matrix from a Q2 matrix."""
    d = len(M)
    return [[[M[i][j]] + [Q2(0)] * N for j in range(d)] for i in range(d)]


def s_mat_mul(X, Y, N):
    d = len(X)
    out = [[[Q2(0)] * (N + 1) for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            c = out[i][j]
            for r in range(d):
                a, b = X[i][r], Y[r][j]
                for p in range(N + 1):
                    if a[p].is_zero():
                        continue
                    for q in range(N + 1 - p):
                        if not b[q].is_zero():
                            c[p + q] = c[p + q] + a[p] * b[q]
    return out


def s_mat_trace_coeffs(X, N):
    d = len(X)
    out = [Q2(0)] * (N + 1)
    for i in range(d):
        for p in range(N + 1):
            out[p] = out[p] + X[i][i][p]
    return out


def exact_root(x, m):
    """Exact rational m-th root of a nonnegative Fraction, or raise."""
    x = Fraction(x)
    if x == 0:
        return Fraction(0)
    assert x > 0
    nr, dr = _iroot(x.numerator, m), _iroot(x.denominator, m)
    if nr is None or dr is None:
        raise ValueError(f"{x} has no rational {m}-th root")
    return Fraction(nr, dr)


def _iroot(k, m):
    if k < 0:
        r = -_iroot(-k, m)
        return None if (m % 2 == 0 or r is None) else r
    lo, hi = 0, 1
    while hi ** m < k:
        hi *= 2
    lo = hi // 2
    while lo <= hi:
        mid = (lo + hi) // 2
        v = mid ** m
        if v == k:
            return mid
        if v < k:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


# =====================================================================
#  Vectorised m = 4 orbit evaluation (identical semantics to delta_orbit)
# =====================================================================

def h_n_rows(U, n):
    """h_n applied row-wise to U of shape (N, s).  Vectorised Newton recursion."""
    N, s = U.shape
    h = np.zeros((n + 1, N))
    h[0] = 1.0
    p = np.zeros((n + 1, N))
    for j in range(1, n + 1):
        p[j] = (U ** j).sum(axis=1)
    for k in range(1, n + 1):
        acc = np.zeros(N)
        for j in range(1, k + 1):
            acc += p[j] * h[k - j]
        h[k] = acc / k
    return h[n]


class M4Fast:
    """Precomputed dihedral-orbit structure for d^4 index tuples (m = 4)."""

    def __init__(self, d):
        self.d = d
        reps = orbit_data(d)
        self.n_orb = len(reps)
        maxlen = max(len(o) for _, o in reps)
        R = np.zeros((self.n_orb, maxlen, 4), dtype=int)
        M = np.zeros((self.n_orb, maxlen, 4), dtype=int)
        mask = np.zeros((self.n_orb, maxlen))
        rep_idx = np.zeros((self.n_orb, 4), dtype=int)
        for oi, (rep, orb) in enumerate(reps):
            rep_idx[oi] = rep
            for wi, w in enumerate(orb):
                for r in range(4):
                    R[oi, wi, r] = w[r]
                    M[oi, wi, r] = w[(r + 1) % 4]
                mask[oi, wi] = 1.0
        self.R, self.M, self.mask, self.rep_idx = R, M, mask, rep_idx

    def slacks(self, a, n):
        U = np.asarray(a, dtype=float)[self.rep_idx]        # (n_orb, 4)
        return h_n_rows(U, n) / CB(n + 3, 3) - np.prod(U, axis=1) ** (n / 4.0)

    def eval(self, a, B, n):
        G = B[self.R, self.M]                              # (n_orb, maxlen, 4)
        P = np.prod(G, axis=2) * self.mask
        A = P.sum(axis=1).real
        sl = self.slacks(a, n)
        pos = float(np.sum(np.where(A >= 0, sl * A, 0.0)))
        neg = float(np.sum(np.where(A < 0, -sl * A, 0.0)))
        tot = pos - neg
        return tot, pos, neg, A, sl


def _m4fast_eval_slack(self, sl, B):
    """Evaluate Delta/pos/neg for a *given* per-orbit slack vector."""
    G = B[self.R, self.M]
    P = np.prod(G, axis=2) * self.mask
    A = P.sum(axis=1).real
    sl = np.asarray(sl, dtype=float)
    pos = float(np.sum(np.where(A >= 0, sl * A, 0.0)))
    neg = float(np.sum(np.where(A < 0, -sl * A, 0.0)))
    return pos - neg, pos, neg, A, sl


M4Fast.eval_slack = _m4fast_eval_slack


def m4_slack_infinitesimal(self, delta):
    """Second-order (infinitesimal-spectrum) slack: sum_{r<s}(delta_r-delta_s)^2."""
    D = np.asarray(delta, dtype=float)[self.rep_idx]        # (n_orb,4)
    tot = np.zeros(self.n_orb)
    for r in range(4):
        for s in range(r + 1, 4):
            tot += (D[:, r] - D[:, s]) ** 2
    return tot


M4Fast.slack_infinitesimal = m4_slack_infinitesimal
