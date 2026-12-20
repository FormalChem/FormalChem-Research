"""WP-4B-3 shared core: exact constants, analytic Cartesian-Gaussian ERIs, quadratures.

Object (single spin channel, three dimensions)
----------------------------------------------
For a 1-RDM ``gamma`` with ``0 <= gamma <= I`` built on real Cartesian Gaussian
primitives ``g_p``::

    gamma(x,y) = sum_pq P_pq g_p(x) g_q(y)
    rho(x)     = gamma(x,x) = sum_pq P_pq g_p(x) g_q(x)    (P Hermitian)
    X(gamma)   = (1/2) int int |gamma(x,y)|^2 / |x-y|
    I[rho]     = int rho^{4/3}

and the Perdew--Sun question is whether ``X/I`` can exceed

    C_PS = (1174/1000) * (3/4) * (6/pi)^{1/3} = 1.0924372144738434...

Every threshold decision goes through the exact decimal cube test

    32*pi*1000^3*r^3 - 81*1174^3        (> 0  <=>  r > C_PS),

which is the same test implemented by the Stage-3 reference ``a3core.cube_test``.
The rounded decimal 1.0924372 is never used as a comparison threshold.

Analytic route (this module)
----------------------------
Cartesian Gaussian primitives are expanded about the Gaussian product centre
with exact binomial Hermite coefficients ``E^{ij}_t`` (the McMurchie--Davidson
``E`` coefficients, here written in the "polynomial power" convention rather
than the derivative convention), and the Coulomb integrals are reduced to
derivatives of the Boys function,

    G_{(Tx,Ty,Tz)}(W) = d_Wx^{Tx} d_Wy^{Ty} d_Wz^{Tz} F_0(rho |W|^2),
    (ab|cd) = C_s K_ab K_cd sum_T A_x[Tx] A_y[Ty] A_z[Tz] G_T(P-Q),

with ``C_s = 2 pi^{5/2} / (p q sqrt(p+q))``, ``rho = p q/(p+q)``, ``W = P-Q``.
The independent cross-check route lives in :mod:`b3fourier` (a Fourier-space
Coulomb quadrature that never touches the Boys function).

Nothing in this module is derived from, or imports, the Stage-3 scripts.
"""
from __future__ import annotations

import json
import math
from decimal import Decimal, getcontext
from pathlib import Path

import numpy as np
from scipy.special import erf, gammainc

# ---------------------------------------------------------------------------
# exact constants and the exact cube test
# ---------------------------------------------------------------------------
PS_NUM = 1174
PS_DEN = 1000

# pi to 80 digits: used only inside the exact cube test.
PI_REF = (
    "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899"
)

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = PS_NUM / PS_DEN * C_DIRAC
# Stage-3 reference value of the N=1 Lane--Emden (n=3) sharp constant, quoted
# by the plan as the calibration target at exact contact (L/R = 2).
C_1_REF = 1.0918171857861902

PI = math.pi


def cube_test(ratio: float, margin: float = 0.0) -> float:
    """Sign of ``32*pi*1000^3*ratio^3 - 81*1174^3`` in 60-digit decimal.

    Positive <=> ``ratio + margin > C_PS``.  ``margin`` is added to ``ratio``
    before the comparison (a negative margin demands a safety gap).
    """
    getcontext().prec = 60
    r = Decimal(repr(float(ratio) + float(margin)))
    lhs = r**3 * 32 * Decimal(PI_REF) * Decimal(PS_DEN) ** 3
    rhs = 81 * Decimal(PS_NUM) ** 3
    return float(lhs - rhs)


def exceeds_ps(ratio: float, margin: float = 0.0) -> bool:
    return cube_test(ratio, margin) > 0.0


def ratio_margin(ratio: float) -> float:
    """``C_PS - ratio``."""
    return C_PS - ratio


# ---------------------------------------------------------------------------
# strict RFC 8259 JSON helpers (no NaN/Infinity, no duplicate keys)
# ---------------------------------------------------------------------------
def _reject_dup_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON key {k!r}")
        obj[k] = v
    return obj


def _reject_constant(name):
    raise ValueError(f"forbidden JSON constant {name!r}")


def dump_json_strict(obj, path) -> None:
    text = json.dumps(obj, indent=1, sort_keys=False, allow_nan=False)
    Path(path).write_text(text + "\n")


def _parse_finite_float(token: str):
    v = float(token)
    if math.isfinite(v):
        return v
    return f"<nonfinite_float:{token}>"


def load_json_strict(path):
    return json.loads(
        Path(path).read_text(),
        object_pairs_hook=_reject_dup_keys,
        parse_constant=_reject_constant,
        parse_float=_parse_finite_float,
    )


# ---------------------------------------------------------------------------
# Boys function and its Cartesian derivatives
# ---------------------------------------------------------------------------
def boys(nmax: int, T) -> np.ndarray:
    """``F_n(T) = int_0^1 t^{2n} exp(-T t^2) dt`` for n = 0..nmax, elementwise.

    Small T: convergent alternating series (exact to machine precision for
    T <= 4).  Larger T: closed form through the incomplete gamma function,
    ``F_n(T) = T^{-(n+1/2)} gamma(n+1/2, T) / 2``.
    """
    T = np.asarray(T, dtype=float)
    shape = T.shape
    out = np.empty((nmax + 1,) + shape)
    Tf = T.ravel()
    flat = out.reshape(nmax + 1, -1)

    small = Tf <= 4.0
    # --- series branch -----------------------------------------------------
    if np.any(small):
        Ts = Tf[small]
        acc = np.zeros((nmax + 1, Ts.size))
        fact = 1.0
        term_pow = np.ones_like(Ts)
        for k in range(0, 90):
            if k > 0:
                fact *= k
                term_pow = term_pow * (-Ts)
            contrib = term_pow / fact
            for n in range(nmax + 1):
                acc[n] += contrib / (2.0 * n + 2.0 * k + 1.0)
            if k >= 3 and np.max(np.abs(contrib)) < 1e-20:
                break
        flat[:, np.where(small)[0]] = acc
    # --- incomplete-gamma branch ------------------------------------------
    big = ~small
    if np.any(big):
        Tb = Tf[big]
        for n in range(nmax + 1):
            s = n + 0.5
            flat[n, np.where(big)[0]] = 0.5 * Tb ** (-s) * gammainc(s, Tb) * math.gamma(s)
    return flat.reshape((nmax + 1,) + shape)


_G_TERMS_CACHE: dict = {}


def g_terms(T: tuple) -> dict:
    """Terms of ``G_T(W) = d_W^T F_0(rho |W|^2)``.

    Returns ``{(a, b, c, n, p_rho): coef}`` meaning

        G_T(W) = sum coef * Wx^a Wy^b Wz^c * rho^{p_rho} * F_n(rho |W|^2).

    Built by exact symbolic differentiation using ``F_n'(T) = -F_{n+1}(T)`` and
    ``d_Wx F_n(rho|W|^2) = -2 rho Wx F_{n+1}``.
    """
    if T in _G_TERMS_CACHE:
        return _G_TERMS_CACHE[T]
    base = {(0, 0, 0, 0, 0): 1.0}

    # d/dW_axis of a term c W^m rho^p F_n(rho|W|^2):
    #   monomial derivative  +  (-2 rho W_axis) raising that component, F_n -> F_{n+1}
    def diff2(terms, axis):
        out: dict = {}
        for (a, b, c, n, pr), cf in terms.items():
            m = [a, b, c]
            if m[axis]:
                m2 = list(m)
                m2[axis] -= 1
                key = (m2[0], m2[1], m2[2], n, pr)
                out[key] = out.get(key, 0.0) + cf * m[axis]
            m3 = list(m)
            m3[axis] += 1
            key = (m3[0], m3[1], m3[2], n + 1, pr + 1)
            out[key] = out.get(key, 0.0) - 2.0 * cf
        return out

    terms = base
    for axis in range(3):
        for _ in range(T[axis]):
            terms = diff2(terms, axis)
    _G_TERMS_CACHE[T] = terms
    return terms


# ---------------------------------------------------------------------------
# Cartesian Gaussian basis
# ---------------------------------------------------------------------------
class CGBasis:
    """Real unnormalised Cartesian Gaussians ``(x-A)^i (y-A)^j (z-A)^k exp(-a|r-A|^2)``.

    ``powers`` holds the integer triples ``(i, j, k)``; ``L = i+j+k <= 2``
    covers s, p and Cartesian d functions.
    """

    def __init__(self, centres, exponents, powers):
        A = np.atleast_2d(np.asarray(centres, dtype=float))
        a = np.asarray(exponents, dtype=float).ravel()
        pw = np.asarray(powers, dtype=int)
        if pw.ndim == 1:
            pw = pw.reshape(-1, 3)
        if A.shape[0] == 1 and a.size > 1:
            A = np.repeat(A, a.size, axis=0)
        if A.shape[0] != a.size:
            raise ValueError("centres/exponents length mismatch")
        if pw.shape[0] != a.size:
            raise ValueError("powers/exponents length mismatch")
        if np.any(a <= 0.0):
            raise ValueError("exponent must be positive")
        self.A = A
        self.a = a
        self.pw = pw
        self.n = int(a.size)
        self.Lmax = int(pw.sum(axis=1).max()) if self.n else 0
        self.tp = 2 * self.Lmax + 1          # per-pair Hermite orders t = 0..2Lmax
        self.tt = 4 * self.Lmax + 1          # exchange total orders T = 0..4Lmax
        self.S = self._overlap()
        self._pairs = None

    # ---- overlap ---------------------------------------------------------
    def _overlap(self) -> np.ndarray:
        n = self.n
        S = np.empty((n, n))
        C = np.zeros((n, n))
        for p in range(n):
            for q in range(n):
                S[p, q] = self._overlap_1(self.A[p], self.a[p], self.pw[p],
                                          self.A[q], self.a[q], self.pw[q])
        return S

    @staticmethod
    def _overlap_1(A, a, pwA, B, b, pwB) -> float:
        p = a + b
        P = (a * A + b * B) / p
        mu = a * b / p
        val = (PI / p) ** 1.5 * math.exp(-mu * float(np.dot(A - B, A - B)))
        for ax in range(3):
            acc = 0.0
            for t in range(pwA[ax] + pwB[ax] + 1):
                e = _e_coef(pwA[ax], pwB[ax], P[ax] - A[ax], P[ax] - B[ax], t)
                if e != 0.0:
                    acc += e * _gauss_moment(t, p)
            val *= acc
        return val

    # ---- pair data -------------------------------------------------------
    def pairs(self):
        """Unordered pair table (a <= b) with product-Gaussian data."""
        if self._pairs is None:
            n = self.n
            ii, jj = np.triu_indices(n)
            pa = self.a[ii] + self.a[jj]
            P = (self.a[ii][:, None] * self.A[ii] + self.a[jj][:, None] * self.A[jj]) / pa[:, None]
            mu = self.a[ii] * self.a[jj] / pa
            d2 = np.sum((self.A[ii] - self.A[jj]) ** 2, axis=1)
            K = np.exp(-mu * d2)
            pai = self.pw[ii]
            pbj = self.pw[jj]
            # Emono[ax, t] : coefficient of the MONOMIAL (x-P)^t in (x-A)^i (x-B)^j
            #   (used by the Fourier route, which needs int u^t e^{-p u^2 - i k u}).
            # Eherm[ax, t] : McMurchie--Davidson HERMITE-Gaussian coefficient of
            #   Lambda_t = (d/dP_x)^t exp(-p(x-P)^2)  (used by the ERI route).
            tp = self.tp
            Emono = np.zeros((3, tp, ii.size))
            Eherm = np.zeros((3, tp, ii.size))
            for ax in range(3):
                XPA = P[:, ax] - self.A[ii][:, ax]
                XPB = P[:, ax] - self.A[jj][:, ax]
                for t in range(tp):
                    Emono[ax, t] = _e_coef_arr(pai[:, ax], pbj[:, ax], XPA, XPB, t)
                Eh = _mcmurchie_e(pai[:, ax], pbj[:, ax], XPA, XPB, pa)
                Eherm[ax, :Eh.shape[0]] = Eh[:tp]
            self._pairs = dict(ii=ii, jj=jj, p=pa, P=P, K=K, E=Emono, Eherm=Eherm,
                               key=np.full((n, n), -1, dtype=np.int64))
            key = self._pairs["key"]
            for k in range(ii.size):
                key[ii[k], jj[k]] = k
                key[jj[k], ii[k]] = k
        return self._pairs

    # ---- analytic four-centre Coulomb integrals --------------------------
    def eri_tensor(self) -> np.ndarray:
        """Dense ``T4[p*n+q, r*n+s] = (pr|qs)`` as an ``(n^2, n^2)`` matrix.

        Row index is the ordered pair ``(p, q)``, column index ``(r, s)``, so
        ``X = 0.5 * v^H T4 v`` with ``v = P.ravel()`` reproduces the exchange
        energy ``(1/2) sum_{pqrs} P_pq conj(P_rs) (pr|qs)``.
        """
        if getattr(self, "_T4", None) is not None:
            return self._T4
        n = self.n
        C = self._pair_pair_coulomb()
        key = self.pairs()["key"]
        T4 = np.empty((n * n, n * n))
        for p in range(n):
            Kp = key[p]
            for q in range(n):
                T4[p * n + q] = C[Kp[:, None], key[q][None, :]].reshape(-1)
        self._T4 = T4
        return T4

    def exchange(self, P) -> float:
        """``X(P) = (1/2) sum_{pqrs} P_pq conj(P_rs) (pr|qs)`` (real)."""
        T4 = self.eri_tensor()
        v = np.asarray(P, dtype=complex).ravel()
        return 0.5 * float(np.real(np.conj(v) @ (T4 @ v)))

    def exchange_from_t4(self, T4, P) -> float:
        v = np.asarray(P, dtype=complex).ravel()
        return 0.5 * float(np.real(np.conj(v) @ (T4 @ v)))

    def is_pure_s(self) -> bool:
        return bool(self.Lmax == 0)

    def _pair_pair_coulomb_ss_erf(self) -> np.ndarray:
        """Pure-s pair-pair Coulomb via the closed-form ``erf`` (independent route).

        For s primitives the product ``g_p g_r`` is an s-Gaussian of exponent
        ``p_pr = a_p + a_r`` at the weighted centre with prefactor
        ``K_pr = exp(-a_p a_r/p_pr |A_p-A_r|^2)``, and

            (pr|qs) = K_pr K_qs * 2 pi^{5/2}/(p_pr p_qs sqrt(p_pr+p_qs))
                      * erf(sqrt(eta) R)/R,   eta = p_pr p_qs/(p_pr+p_qs),

        with ``R`` the centre separation.  This uses ``scipy.special.erf`` with
        no Boys function, Hermite coefficient or shared ERI tensor --- a wholly
        separate implementation from :meth:`_pair_pair_coulomb`.
        """
        if not self.is_pure_s():
            raise ValueError("erf route is only valid for pure-s bases")
        pr = self.pairs()
        p = pr["p"]
        Pcen = pr["P"]
        K = pr["K"]
        npair = p.size
        pIc = p[:, None]
        pJ = p[None, :]
        eta = np.sqrt(pIc * pJ / (pIc + pJ))          # sqrt(rho)
        R = np.sqrt(np.sum((Pcen[:, None, :] - Pcen[None, :, :]) ** 2, axis=-1))
        # overlap-integral prefactor of each product s-Gaussian: (pi/p)^{3/2} K
        ov_I = (PI / p) ** 1.5 * K
        pref = ov_I[:, None] * ov_I[None, :]
        with np.errstate(divide="ignore", invalid="ignore"):
            f = np.where(R > 1e-13, erf(eta * R) / np.where(R > 1e-13, R, 1.0),
                         2.0 * eta / math.sqrt(PI))
        return pref * f

    def exchange_erf(self, P) -> float:
        """Independent pure-s exchange via :meth:`_pair_pair_coulomb_ss_erf`."""
        n = self.n
        C = self._pair_pair_coulomb_ss_erf()
        key = self.pairs()["key"]
        T4 = np.empty((n * n, n * n))
        for p_ in range(n):
            Kp = key[p_]
            for q_ in range(n):
                T4[p_ * n + q_] = C[Kp[:, None], key[q_][None, :]].reshape(-1)
        v = np.asarray(P, dtype=complex).ravel()
        return 0.5 * float(np.real(np.conj(v) @ (T4 @ v)))

    def _pair_pair_coulomb(self, chunk: int = 0) -> np.ndarray:
        """``C[I, J] = (ab|cd)`` for unordered pairs I=(a<=b), J=(c<=d)."""
        pr = self.pairs()
        pI = pr["p"]
        Pcen = pr["P"]
        KI = pr["K"]
        EI = pr["Eherm"]
        npair = pI.size
        tp = self.tp
        # Per-axis maximum Hermite order present in the bra/ket pairs.
        tmax_ax = [int(np.max(np.nonzero(np.any(EI[ax] != 0.0, axis=1))[0], initial=0))
                   for ax in range(3)]
        Tmax = [2 * tmax_ax[ax] for ax in range(3)]
        NM = sum(Tmax)
        triples = [(Tx, Ty, Tz) for Tx in range(Tmax[0] + 1) for Ty in range(Tmax[1] + 1)
                   for Tz in range(Tmax[2] + 1) if Tx + Ty + Tz <= NM]
        gtab = {T: g_terms(T) for T in triples}
        # aggregated Hermite coefficients per axis and total order T; the ket
        # Hermite integrals carry (-1)^u because d/dQ = -d/dP for a function of
        # W = P - Q.  No 1/(2p) factors (they live inside the Eherm coefficients).
        col = max(1, min(npair, int(6_000_000 // max(1, npair))))
        C = np.empty((npair, npair))
        pIc = pI[:, None]
        for j0 in range(0, npair, col):
            j1 = min(npair, j0 + col)
            pJ = pI[None, j0:j1]
            Wx = Pcen[:, None, 0] - Pcen[None, j0:j1, 0]
            Wy = Pcen[:, None, 1] - Pcen[None, j0:j1, 1]
            Wz = Pcen[:, None, 2] - Pcen[None, j0:j1, 2]
            rho = pIc * pJ / (pIc + pJ)
            TT = rho * (Wx * Wx + Wy * Wy + Wz * Wz)
            F = boys(NM, TT)
            fac = (2.0 * PI ** 2.5) / (pIc * pJ * np.sqrt(pIc + pJ)) * KI[:, None] * KI[None, j0:j1]
            A = np.zeros((3, NM + 1, pIc.shape[0], j1 - j0))
            for ax in range(3):
                for t in range(tp):
                    Et = EI[ax, t][:, None]
                    if not np.any(Et):
                        continue
                    for u in range(tp):
                        Eu = EI[ax, u][None, j0:j1]
                        if not np.any(Eu):
                            continue
                        A[ax, t + u] += (Et * Eu) * ((-1.0) ** u)
            block = np.zeros((pIc.shape[0], j1 - j0))
            for (Tx, Ty, Tz) in triples:
                Axyz = A[0, Tx] * A[1, Ty] * A[2, Tz]
                if not np.any(Axyz):
                    continue
                acc = np.zeros_like(Axyz)
                for (a_, b_, c_, nn, pp), cf in gtab[(Tx, Ty, Tz)].items():
                    mono = cf
                    if a_:
                        mono = mono * Wx ** a_
                    if b_:
                        mono = mono * Wy ** b_
                    if c_:
                        mono = mono * Wz ** c_
                    if pp:
                        mono = mono * rho ** pp
                    acc = acc + mono * F[nn]
                block += Axyz * acc
            C[:, j0:j1] = block * fac
        return C

    # ---- density ---------------------------------------------------------
    def values(self, pts) -> np.ndarray:
        """Basis function values at Cartesian points, shape ``(npts, n)``."""
        pts = np.atleast_2d(np.asarray(pts, dtype=float))
        out = np.empty((pts.shape[0], self.n))
        for p in range(self.n):
            d = pts - self.A[p]
            v = np.exp(-self.a[p] * np.sum(d * d, axis=1))
            ii, jj, kk = self.pw[p]
            if ii:
                v = v * d[:, 0] ** ii
            if jj:
                v = v * d[:, 1] ** jj
            if kk:
                v = v * d[:, 2] ** kk
            out[:, p] = v
        return out

    def density(self, P, pts, gvals=None) -> np.ndarray:
        if gvals is None:
            gvals = self.values(pts)
        return np.real(np.einsum("ip,pq,iq->i", gvals, P, gvals))

    def density_orbital(self, orb_coeff, occ, pts) -> np.ndarray:
        """``rho(x) = sum_i occ_i |phi_i(x)|^2`` from orbital coefficients.

        Cost ``npts * n_prim * n_orb`` versus ``npts * n_prim^2`` for the full
        1-RDM form; identical result for ``P = C diag(occ) C^dagger``.
        """
        g = self.values(pts)
        V = g @ np.asarray(orb_coeff, dtype=complex)
        return np.real((np.abs(V) ** 2) @ np.asarray(occ, dtype=float))

    def moment_43(self, P, pts, wts, gvals=None) -> float:
        rho = self.density(P, pts, gvals)
        return float(np.sum(wts * np.clip(rho, 0.0, None) ** (4.0 / 3.0)))


def _gauss_moment(t: int, p: float) -> float:
    """``int u^t exp(-p u^2) du`` divided by ``sqrt(pi/p)``: 1, 1/(2p), 3/(4p^2), ...

    Normalised so that the 3D overlap prefactor ``(pi/p)^{3/2}`` is applied once
    per axis product rather than once per polynomial power.
    """
    if t % 2:
        return 0.0
    m = 1.0
    for k in range(t - 1, 0, -2):          # (t-1)!! = (t-1)(t-3)...1
        m *= k / (2.0 * p)
    return m


def _e_coef(i: int, j: int, XPA: float, XPB: float, t: int) -> float:
    """Coefficient of ``(x-P)^t`` in ``(x-A)^i (x-B)^j``."""
    s = 0.0
    for k in range(0, min(i, t) + 1):
        r = t - k
        if r > j:
            continue
        s += (math.comb(i, k) * XPA ** (i - k)) * (math.comb(j, r) * XPB ** (j - r))
    return s


def _mcmurchie_e(i, j, XPA, XPB, p):
    """McMurchie--Davidson Hermite-expansion coefficients ``E_t^{i,j}``.

    Expands ``(x-A)^i (x-B)^j exp(-mu X_AB^2 ...)`` (the K prefactor stripped)
    in Hermite Gaussians ``Lambda_t = (d/dP_x)^t exp(-p(x-P)^2)``:

        (x-A)^i (x-B)^j = sum_t E_t^{i,j} Lambda_t / <normalisation absorbed>,

    using the standard recurrences
        E_t^{i+1,j} = (1/(2p)) E_{t-1}^{i,j} + XPA E_t^{i,j} + (t+1) E_{t+1}^{i,j},
        E_t^{i,j+1} = (1/(2p)) E_{t-1}^{i,j} + XPB E_t^{i,j} + (t+1) E_{t+1}^{i,j},
    with ``E_0^{0,0} = 1`` and ``XPA = P - A``, ``XPB = P - B``.  Vectorised over
    the pair axis; returns shape ``(5, npair)`` for t = 0..4.
    """
    i = np.asarray(i, dtype=int)
    j = np.asarray(j, dtype=int)
    XPA = np.asarray(XPA, dtype=float)
    XPB = np.asarray(XPB, dtype=float)
    n = XPA.size
    oo2p = 1.0 / (2.0 * np.asarray(p, dtype=float))
    imax = int(i.max()) if n else 0
    jmax = int(j.max()) if n else 0
    tdim = imax + jmax + 1
    # E[a, b, t]
    E = np.zeros((imax + 1, jmax + 1, tdim + 1, n))
    E[0, 0, 0] = 1.0
    for a in range(imax + 1):
        for b in range(jmax + 1):
            if a == 0 and b == 0:
                continue
            if a > 0:
                for t in range(a + b + 1):
                    val = XPA * E[a - 1, b, t]
                    if t > 0:
                        val = val + oo2p * E[a - 1, b, t - 1]
                    if t + 1 <= a + b:
                        val = val + (t + 1) * E[a - 1, b, t + 1]
                    E[a, b, t] = val
            else:
                for t in range(a + b + 1):
                    val = XPB * E[a, b - 1, t]
                    if t > 0:
                        val = val + oo2p * E[a, b - 1, t - 1]
                    if t + 1 <= a + b:
                        val = val + (t + 1) * E[a, b - 1, t + 1]
                    E[a, b, t] = val
    out = np.zeros((tdim + 1, n))
    for t in range(tdim + 1):
        for k in range(n):
            out[t, k] = E[i[k], j[k], t, k]
    return out


def _e_coef_arr(i, j, XPA, XPB, t):
    """Vectorised :func:`_e_coef` over arrays of i, j, XPA, XPB."""
    s = np.zeros_like(XPA)
    kmax = int(i.max()) if i.size else 0
    for k in range(0, kmax + 1):
        r = t - k
        if r < 0:
            continue
        mA = (i >= k)
        mB = (j >= r)
        m = mA & mB
        if not np.any(m):
            continue
        cA = np.array([math.comb(int(v), k) for v in i[m]], dtype=float)
        cB = np.array([math.comb(int(v), r) for v in j[m]], dtype=float)
        s[m] += cA * XPA[m] ** (i[m] - k) * cB * XPB[m] ** (j[m] - r)
    return s




# ---------------------------------------------------------------------------
# quadrature schemes for I[rho] = int rho^{4/3}
# ---------------------------------------------------------------------------
def _gl(n):
    x, w = np.polynomial.legendre.leggauss(n)
    return x, w


def radial_rational(n: int, r_max: float, power: float = 1.0):
    """Composite Gauss--Legendre on [0, r_max] with the substitution r = r_max u^power.

    Returns ``(r, w)`` integrating ``int_0^{r_max} f(r) dr`` (no r^2 factor).
    """
    x, w = _gl(n)
    u = 0.5 * (x + 1.0)
    wu = 0.5 * w
    r = r_max * u ** power
    w = wu * r_max * power * u ** (power - 1.0)
    return r, w


def centre_grids(sites, order, rmap=0.0):
    """Per-centre spherical product grids with a rational radial map.

    ``order = (n_r, n_theta, n_phi)``.  ``rmap = 0`` uses the Lebedev-free
    tensor product with ``r = R (1+x)/(1-x)``-style mapping controlled by
    ``rmap`` (a scale in units of the site radius); ``rmap > 0`` switches to
    the same graded substitution with a finite truncation
    ``r = rmap * (1+x)/(1-x - eps)`` cut at ``r_max``.
    """
    n_r, n_theta, n_phi = order
    xt, wt = _gl(n_theta)
    phi = 2.0 * PI * (np.arange(n_phi) + 0.31) / n_phi
    ring = np.sqrt(1.0 - xt * xt)
    sph = np.stack(np.broadcast_arrays(ring[:, None] * np.cos(phi),
                                       ring[:, None] * np.sin(phi),
                                       xt[:, None]), axis=-1)          # (n_theta, n_phi, 3)
    xr, wr = _gl(n_r)
    # r = s (1+x)/(1-x), dr/dx = 2 s/(1-x)^2, r_max ~ s (2/(1-x_min))^2
    s = float(rmap) if rmap > 0 else 1.0
    u = (1.0 + xr) / (1.0 - xr)
    r = s * u
    wrr = wr * 2.0 * s / (1.0 - xr) ** 2
    offs = (r[:, None, None, None] * sph[None, :, :, :]).reshape(-1, 3)
    wts = (wrr[:, None, None] * r[:, None, None] ** 2 * wt[None, :, None]
           * np.ones(n_phi) * (2.0 * PI / n_phi)).reshape(-1)
    return np.asarray(sites, dtype=float), offs, wts


def beck_moment(basis, P, order, sites, power: float = 8.0, rho_fn=None) -> float:
    """``int rho^{4/3}`` with a smooth multi-centre (Becke-type) partition.

    One product grid (radial rational map + Gauss--Legendre in ``cos theta`` and
    uniform in ``phi``) is carried at every site; at each point the site weights
    are the normalised fuzzy-Voronoi weights ``(min_dist / dist)**power``.

    ``rho_fn(pts) -> rho`` overrides the default ``basis.density(P, pts)`` (pass
    an orbital-based density for speed).
    """
    sites = np.atleast_2d(np.asarray(sites, dtype=float))
    _, offs, wts0 = centre_grids(sites, order, rmap=_rmap_scale(sites))
    dens = rho_fn if rho_fn is not None else (lambda pts: basis.density(P, pts))
    total = 0.0
    for i in range(sites.shape[0]):
        pts = sites[i] + offs
        d = np.linalg.norm(pts[:, None, :] - sites[None, :, :], axis=-1)
        scaled = (d.min(axis=1)[:, None] / np.maximum(d, 1e-300)) ** power
        wts = wts0 * scaled[:, i] / scaled.sum(axis=1)
        rho = dens(pts)
        total += float(np.sum(wts * np.clip(rho, 0.0, None) ** (4.0 / 3.0)))
    return total


def _rmap_scale(sites) -> float:
    """Radial map scale: roughly the mean site radius, floored at 0.5."""
    sites = np.atleast_2d(np.asarray(sites, dtype=float))
    if sites.shape[0] == 0:
        return 1.0
    rad = float(np.mean(np.linalg.norm(sites, axis=1)))
    return max(rad, 1.2) * 1.15


def spherical_moment(basis, P, order, centre=(0.0, 0.0, 0.0),
                     r_max: float = 12.0, power: float = 1.0, splits=(), rho_fn=None) -> float:
    """``int rho^{4/3}`` on a single-origin graded spherical grid (independent scheme)."""
    dens = rho_fn if rho_fn is not None else (lambda pts: basis.density(P, pts))
    n_r, n_theta, n_phi = order
    if splits:
        rr, ww = [], []
        edges = [0.0] + sorted([s for s in splits if 0.0 < s < r_max]) + [r_max]
        for a, b in zip(edges[:-1], edges[1:]):
            r, w = radial_rational(n_r, b, power=power)
            m = r >= a
            rr.append(r[m])
            ww.append(w[m])
        r = np.concatenate(rr)
        w = np.concatenate(ww)
    else:
        r, w = radial_rational(n_r, r_max, power=power)
    xt, wt = _gl(n_theta)
    phi = 2.0 * PI * (np.arange(n_phi) + 0.17) / n_phi
    ring = np.sqrt(1.0 - xt * xt)
    tot = 0.0
    c = np.asarray(centre, dtype=float)
    for k in range(r.size):
        d = np.stack(np.broadcast_arrays(ring[:, None] * np.cos(phi),
                                         ring[:, None] * np.sin(phi),
                                         np.full_like(ring[:, None] * np.cos(phi), xt[:, None])),
                     axis=-1).reshape(-1, 3) * r[k]
        pts = c + d
        rho = dens(pts)
        tot += float(w[k] * r[k] ** 2 * np.sum(np.clip(rho, 0.0, None) ** (4.0 / 3.0)
                                               * np.repeat(wt, n_phi) * (2.0 * PI / n_phi)))
    return tot


# ---------------------------------------------------------------------------
# exact axisymmetric reduction of I[rho] for coaxial chains
# ---------------------------------------------------------------------------
def axial_chain_info(basis, tol: float = 1e-9):
    """Detect a coaxial chain of transverse-trivial Cartesian Gaussians.

    A state qualifies when there is an axis ``ax`` along which the primitive
    centres vary while the two transverse coordinates are shared, the two
    transverse Cartesian powers of every primitive vanish, and at least two
    distinct centres lie on the axis.  For such a state the density is exactly
    axisymmetric about the axis, ``rho(x) = R(rho_perp, z)``, so the moment
    ``I = int rho^{4/3}`` reduces to a 1D (equal exponents) or 2D (mixed
    exponents) quadrature with no multi-centre partition error.

    Returns ``None`` if the state is not a coaxial chain, else a dict with the
    axis, the two transverse axes, the shared transverse coordinates, the sorted
    distinct on-axis centre coordinates, whether all exponents are equal, and the
    min/max exponents.
    """
    A = np.atleast_2d(np.asarray(basis.A, dtype=float))
    pw = np.asarray(basis.pw, dtype=int)
    a = np.asarray(basis.a, dtype=float)
    for ax in range(3):
        others = [i for i in range(3) if i != ax]
        if np.any(pw[:, others] != 0):
            continue
        if not (np.allclose(A[:, others[0]], A[0, others[0]], atol=tol)
                and np.allclose(A[:, others[1]], A[0, others[1]], atol=tol)):
            continue
        zc = A[:, ax]
        uniq = np.unique(np.round(zc, 9))
        if uniq.size < 2:
            continue
        return dict(axis=ax, others=others,
                    c0=float(A[0, others[0]]), c1=float(A[0, others[1]]),
                    zs=np.sort(uniq), equal_exp=bool(np.allclose(a, a[0], atol=tol)),
                    a_min=float(a.min()), a_max=float(a.max()), a_eq=float(a[0]))
    return None


def _axial_z_nodes(zs, a_tail, n_panel):
    """Composite Gauss--Legendre nodes along the chain axis.

    Panels are split at the inter-centre midpoints AND at the centres themselves
    (the density bumps peak there); the two tail panels extend 8 standard
    deviations beyond the end centres.  ``n_panel`` GL nodes per panel.
    """
    pad = 8.0 / math.sqrt(a_tail)
    lo = float(zs.min()) - pad
    hi = float(zs.max()) + pad
    mids = list((zs[:-1] + zs[1:]) / 2.0)
    bnds = sorted(set([lo, hi] + list(map(float, zs)) + [float(m) for m in mids]))
    x, w = _gl(n_panel)
    Z, W = [], []
    for a_, b_ in zip(bnds[:-1], bnds[1:]):
        Z.append(0.5 * (b_ - a_) * x + 0.5 * (b_ + a_))
        W.append(0.5 * (b_ - a_) * w)
    return np.concatenate(Z), np.concatenate(W)


def _axial_density(basis, P, info, pts, rho_fn):
    if rho_fn is not None:
        return rho_fn(pts)
    return basis.density(P, pts)


def axial_moment_1d(basis, P, info, n_panel: int, rho_fn=None) -> float:
    """Exact transverse-integrated moment for an equal-exponent coaxial chain.

    With all exponents equal to ``a`` and transverse powers zero, every product
    Gaussian shares the transverse factor ``exp(-2a rho_perp^2)``, so
    ``rho(x) = exp(-2a rho_perp^2) D(z)`` with ``D(z) = rho(c0, c1, z)`` and

        I = int rho^{4/3} = (3 pi / (8 a)) int D(z)^{4/3} dz,

    because ``int exp(-(8a/3) rho_perp^2) d^2rho_perp = 3 pi/(8 a)``.  The 1D
    ``z`` integral is composite Gauss--Legendre (:func:`_axial_z_nodes`).
    """
    ax = info["axis"]
    a = info["a_eq"]
    Z, W = _axial_z_nodes(info["zs"], a, n_panel)
    pts = np.empty((Z.size, 3))
    pts[:, info["others"][0]] = info["c0"]
    pts[:, info["others"][1]] = info["c1"]
    pts[:, ax] = Z
    D = _axial_density(basis, P, info, pts, rho_fn)
    return (3.0 * PI / (8.0 * a)) * float(np.sum(W * np.clip(D, 0.0, None) ** (4.0 / 3.0)))


def axial_moment_2d(basis, P, info, n_perp: int, n_z: int, rho_fn=None) -> float:
    """Axisymmetric 2D moment for a mixed-exponent coaxial chain.

    ``I = 2 pi int_0^{Rperp} rho_perp drho_perp int dz rho(rho_perp, z)^{4/3}``
    with Gauss--Legendre in ``rho_perp`` on ``[0, Rperp]`` (``Rperp`` = 8 widest
    transverse standard deviations) and composite Gauss--Legendre in ``z``.  Used
    when the chain mixes exponents, so the transverse factor is not a single
    Gaussian and the 1D reduction does not apply.
    """
    ax = info["axis"]
    o0, o1 = info["others"]
    Rp = 8.0 / math.sqrt(info["a_min"])
    xp, wp = _gl(n_perp)
    rp = 0.5 * Rp * (xp + 1.0)
    wrp = 0.5 * Rp * wp
    Z, W = _axial_z_nodes(info["zs"], info["a_max"], n_z)
    RP, ZZ = np.meshgrid(rp, Z, indexing="ij")
    WRP, WZ = np.meshgrid(wrp, W, indexing="ij")
    pts = np.empty((RP.size, 3))
    pts[:, o0] = info["c0"] + RP.ravel()
    pts[:, o1] = info["c1"]
    pts[:, ax] = ZZ.ravel()
    D = _axial_density(basis, P, info, pts, rho_fn).reshape(RP.shape)
    integ = np.sum(WRP * RP * WZ * np.clip(D, 0.0, None) ** (4.0 / 3.0))
    return 2.0 * PI * float(integ)


def axial_moment_pair(basis, P, info, rho_fn=None):
    """Two independent axisymmetric moment estimates and the route label.

    Equal-exponent chains use the exact 1D transverse reduction at two panel
    orders (48, 64); mixed-exponent chains use the 2D axisymmetric quadrature at
    two orders ((48, 32), (64, 40)).  Returns ``(I_coarse, I_fine, route)``.
    """
    if info["equal_exp"]:
        return (axial_moment_1d(basis, P, info, 48, rho_fn),
                axial_moment_1d(basis, P, info, 64, rho_fn),
                "axial_1d_transverse_exact")
    return (axial_moment_2d(basis, P, info, 48, 32, rho_fn),
            axial_moment_2d(basis, P, info, 64, 40, rho_fn),
            "axial_2d_axisymmetric")


# ---------------------------------------------------------------------------
# Lane--Emden n = 3 droplet (continuum density, not a Gaussian basis state)
# ---------------------------------------------------------------------------
class EmdenDroplet:
    """Lane--Emden n=3 droplet, mass 1 and support radius 1.

    ``u(s)`` solves ``u'' + (2/s)u' + u^3 = 0``, ``u(0)=1``, ``u'(0)=0``, first
    zero ``s_1 = 6.8968486194``.  The physical density is

        rho(r) = A u(s_1 r)^3   for 0 <= r <= 1,   A = s_1^3 / J_3,

    with ``J_q = 4 pi int_0^{s1} u^q s^2 ds`` so that ``int rho d^3x = 1``.  The
    ratio ``X/I`` is invariant under ``rho -> lam^3 rho(lam x)``; with this
    normalisation ``X = (1/2) int int rho rho/|x-y| = C_1`` and
    ``I = int rho^{4/3} = s_1 J_4 / J_3^{4/3}`` so that ``X/I = C_1``.
    """

    def __init__(self):
        from scipy.integrate import solve_ivp, cumulative_trapezoid
        from scipy.optimize import brentq

        s0 = 1e-9
        sol = solve_ivp(lambda s, y: [y[1], -2.0 * y[1] / s - y[0] ** 3],
                        (s0, 12.0), [1.0 - s0 ** 2 / 6.0, -s0 / 3.0],
                        rtol=1e-13, atol=1e-15, dense_output=True, method="DOP853")
        self.s1 = float(brentq(lambda s: sol.sol(s)[0], 3.0, 12.0, xtol=1e-15, rtol=1e-15))
        x, w = _gl(4000)
        ss = (x + 1.0) * self.s1 / 2.0
        ww = w * self.s1 / 2.0
        uu = np.clip(sol.sol(ss)[0], 0.0, None)
        self.J3 = 4.0 * PI * float(np.sum(ww * ss ** 2 * uu ** 3))
        self.J4 = 4.0 * PI * float(np.sum(ww * ss ** 2 * uu ** 4))
        self.R = 1.0
        self.A = self.s1 ** 3 / self.J3            # amplitude for unit mass
        # tabulate u(s) on a dense grid for interpolation in physical radius
        st = np.linspace(0.0, self.s1, 8001)
        ut = np.empty_like(st)
        ut[0] = 1.0
        ut[1:] = np.clip(sol.sol(st[1:])[0], 0.0, None)
        self._st = st
        self._ut3 = ut ** 3
        # radial Newtonian potential V(r) = int rho(y)/|x-y| d^3y of one droplet
        rr = st / self.s1                          # physical radius 0..1
        rho = self.A * ut ** 3
        inner = cumulative_trapezoid(4.0 * PI * rr ** 2 * rho, rr, initial=0.0)   # int_0^r
        outer = cumulative_trapezoid(4.0 * PI * rr * rho, rr, initial=0.0)        # int_0^r 4pi t rho
        self._rV = rr
        self._V = inner / np.maximum(rr, 1e-300) + (outer[-1] - outer)
        self.mass = float(inner[-1])

    def rho(self, r):
        r = np.asarray(r, dtype=float)
        out = np.zeros_like(r)
        m = r < self.R
        out[m] = self.A * np.interp(self.s1 * r[m], self._st, self._ut3)
        return out

    def potential(self, r):
        r = np.asarray(r, dtype=float)
        V = np.interp(r, self._rV, self._V)
        return np.where(r > self.R, self.mass / np.maximum(r, 1e-300), V)

    def I4_3(self, n_r: int = 800) -> float:
        r, w = radial_rational(n_r, self.R, power=1.0)
        rho = self.rho(r)
        return 4.0 * PI * float(np.sum(w * r ** 2 * np.clip(rho, 0.0, None) ** (4.0 / 3.0)))

    def self_X(self, n_r: int = 800) -> float:
        r, w = radial_rational(n_r, self.R, power=1.0)
        rho = self.rho(r)
        V = self.potential(r)
        return 0.5 * 4.0 * PI * float(np.sum(w * r ** 2 * rho * V))

    def gaussian_fit(self, n_g: int = 8, a_min: float = 0.3, a_max: float = 40.0,
                     n_sample: int = 400):
        """Fit the real orbital ``phi(r) = sqrt(rho(r))`` by s-Gaussians.

        Returns ``(alphas, coeffs)`` with ``phi(r) ~ sum_k coeffs_k e^{-alphas_k r^2}``
        (non-negative least squares on a geometric exponent ladder).  The fit is
        used to represent an overlapping multi-centre Lane--Emden configuration
        with the validated Cartesian-Gaussian exchange/moment engines; its
        quality is pinned by matching the single-orbital ``X/I`` to ``C_1``.
        """
        from scipy.optimize import nnls
        rg = np.linspace(0.0, self.R, n_sample)
        phi = np.sqrt(np.clip(self.rho(rg), 0.0, None))
        alphas = np.geomspace(a_min, a_max, n_g)
        Bmat = np.exp(-alphas[None, :] * rg[:, None] ** 2)
        coeffs, _ = nnls(Bmat, phi)
        return alphas, coeffs


def _as_sites(sites):
    return np.atleast_2d(np.asarray(sites, dtype=float))


# ---------------------------------------------------------------------------
# high-precision (60-digit Decimal) real-space ring invariant
# ---------------------------------------------------------------------------
class _DC:
    """Minimal exact Decimal complex number for the ring recomputation."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Decimal) else Decimal(re)
        self.im = im if isinstance(im, Decimal) else Decimal(im)

    def __add__(self, o):
        return _DC(self.re + o.re, self.im + o.im)

    def __mul__(self, o):
        return _DC(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return _DC(self.re, -self.im)

    def abs(self):
        return (self.re * self.re + self.im * self.im).sqrt()


def realspace_ring_hp(record, witness, prec: int = 60) -> float:
    """``|Im(gamma_xy gamma_yz gamma_zx)| / |gamma_xy gamma_yz gamma_zx|`` in
    ``prec``-digit Decimal, from a saved state record and three real-space
    witness points.

    The real-space 1-RDM kernel is evaluated in the gauge-invariant orbital form
    ``gamma(x,y) = sum_i occ_i phi_i(x) conj(phi_i(y))`` with
    ``phi_i(x) = sum_p C_pi g_p(x)`` and ``g_p`` a real Cartesian Gaussian
    (``Decimal.exp`` for the radial factor, exact rational monomials).  This is a
    wholly independent recomputation of the binary64 real-space ring invariant
    (not the basis-matrix product ``P_ij P_jk P_ki``).
    """
    getcontext().prec = prec
    D = Decimal
    cen = [[D(repr(float(c))) for c in row] for row in record["centres"]]
    exps = [D(repr(float(e))) for e in record["exponents"]]
    pw = [list(map(int, row)) for row in record["powers"]]
    cre = record["orb_coeff_re"]
    cim = record["orb_coeff_im"]
    occ = [D(repr(float(o))) for o in record["occ"]]
    n = len(exps)
    nocc = len(occ)

    def phis(pt):
        P = [D(repr(float(c))) for c in pt]
        g = []
        for p in range(n):
            dx = P[0] - cen[p][0]
            dy = P[1] - cen[p][1]
            dz = P[2] - cen[p][2]
            v = (-exps[p] * (dx * dx + dy * dy + dz * dz)).exp()
            i, j, k = pw[p]
            if i:
                v = v * dx ** i
            if j:
                v = v * dy ** j
            if k:
                v = v * dz ** k
            g.append(v)
        out = []
        for i in range(nocc):
            acc = _DC()
            for p in range(n):
                acc = acc + _DC(D(repr(cre[p][i])) * g[p], D(repr(cim[p][i])) * g[p])
            out.append(acc)
        return out

    px, py, pz = phis(witness[0]), phis(witness[1]), phis(witness[2])

    def gamma(pa, pb):
        acc = _DC()
        for i in range(nocc):
            t = pa[i] * pb[i].conj()
            acc = acc + _DC(t.re * occ[i], t.im * occ[i])
        return acc

    R = gamma(px, py) * gamma(py, pz) * gamma(pz, px)
    den = R.abs()
    if den == 0:
        return 0.0
    return float(abs(R.im) / den)
