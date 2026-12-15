"""Numerical engines for WP-A3.

Exchange functional and density moment

    X(gamma) = (1/2) sum_{ij} lambda_i lambda_j  << rho_ij , rho_ji >> ,
    << f , g >> = int int f(x) g(y) / |x-y| dx dy ,
    rho_ij = phi_i conj(phi_j),     I[rho] = int rho^{4/3}.

Independent evaluators
  E1  s-Gaussian states: closed-form (ss|ss) integrals, exact, any centres.
  E2  single-centre states with l <= 3: radial x real-spherical-harmonic
      contraction; the angular transform is exact (band-limited), the radial
      integrals go through `couple_L`.
  E3  general states: full numerical (r,theta,phi) multipole transform about a
      common origin; used for compactly supported Lane--Emden droplets and as
      the independent quadrature check for E1/E2.

`couple_L` evaluates  int int r^2 s^2 f(r) g(s) r_<^L / r_>^{L+1} dr ds  with
off-diagonal panel blocks treated as rank-one products and diagonal blocks
split at r = s with a Duffy transformation (the kernel kink becomes analytic).
"""
from __future__ import annotations

import math

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.interpolate import CubicSpline
from scipy.special import erf, sph_harm_y

import a3core as core

PI = math.pi


# --------------------------------------------------------------------------
# panelized radial grids
# --------------------------------------------------------------------------
def panel_grid(r_max: float, n_panels: int, n_gl: int, power: float = 1.0,
               splits=()):
    """Composite Gauss--Legendre grid on [0, r_max] with r = r_max u^power.

    Returns (r, w, pid, edges_r).  `splits` are interior radii where panels
    must end (kinks of the integrand).
    """
    u_edges = [0.0]
    for s in splits:
        u = (float(s) / r_max) ** (1.0 / power)
        if 1e-13 < u < 1 - 1e-13:
            u_edges.append(u)
    u_edges.extend(np.linspace(0.0, 1.0, n_panels + 1)[1:])
    u_edges = np.array(sorted(set(u_edges)))
    xg, wg = leggauss(n_gl)
    u, wu, pid = [], [], []
    for p, (a, b) in enumerate(zip(u_edges[:-1], u_edges[1:])):
        uu = 0.5 * (b - a) * xg + 0.5 * (a + b)
        u.append(uu)
        wu.append(0.5 * (b - a) * wg)
        pid.append(np.full(n_gl, p))
    u = np.concatenate(u)
    wu = np.concatenate(wu)
    pid = np.concatenate(pid)
    r = r_max * u**power
    w = wu * r_max * power * u ** (power - 1.0)
    return r, w, pid, r_max * u_edges


def couple_L(r, w, pid, f, g, L: int, n_tri: int = 14, edges_r=None):
    """int int r^2 s^2 f(r) g(s) r_<^L / r_>^{L+1} dr ds.

    f, g are values on the composite Gauss grid (r, w, pid).
    """
    if edges_r is None:
        npan = int(pid.max()) + 1
        edges_r = np.empty(npan + 1)
        for p in range(npan):
            idx = np.flatnonzero(pid == p)
            edges_r[p] = r[idx[0]]
            edges_r[p + 1] = r[idx[-1]]
    npan = len(edges_r) - 1
    # one-dimensional panel moments
    P_f_hi = np.zeros(npan)   # int_p f r^{2+L}
    P_f_lo = np.zeros(npan)   # int_p f r^{1-L}
    P_g_hi = np.zeros(npan)
    P_g_lo = np.zeros(npan)
    for p in range(npan):
        idx = np.flatnonzero(pid == p)
        rp, wp = r[idx], w[idx]
        P_f_hi[p] = np.sum(wp * f[idx] * rp ** (2 + L))
        P_f_lo[p] = np.sum(wp * f[idx] * rp ** (1 - L))
        P_g_hi[p] = np.sum(wp * g[idx] * rp ** (2 + L))
        P_g_lo[p] = np.sum(wp * g[idx] * rp ** (1 - L))
    def shift(c):
        return np.concatenate(([0.0], np.cumsum(c)))[:-1]  # sum of panels q < p

    # r in panel p, s in panel q < p  (s < r):  r^2 s^2 s^L / r^(L+1)
    #   = [int_p f r^(1-L)] [int_q g s^(2+L)]
    total = float(np.dot(P_f_lo, shift(P_g_hi)))
    # s in panel p, r in panel q < p  (r < s):  r^2 s^2 r^L / s^(L+1)
    #   = [int_p g r^(1-L)] [int_q f s^(2+L)]
    total += float(np.dot(P_g_lo, shift(P_f_hi)))
    # diagonal blocks, split at s = r, Duffy coordinates
    fs = CubicSpline(r, f) if len(r) > 3 else (lambda x: np.interp(x, r, f))
    gs = CubicSpline(r, g) if len(r) > 3 else (lambda x: np.interp(x, r, g))
    xg, wg = leggauss(n_tri)
    U, V = np.meshgrid(0.5 * (xg + 1.0), 0.5 * (xg + 1.0), indexing="ij")
    Wt = np.outer(wg, wg) * 0.25
    uu = U
    for p in range(npan):
        a, b = edges_r[p], edges_r[p + 1]
        h = b - a
        if h <= 0:
            continue
        jac = h**2 * uu * Wt
        rr = a + h * uu
        ss = a + h * uu * V
        val = rr**2 * ss**2 * fs(np.clip(rr, r[0], r[-1])) * gs(np.clip(ss, r[0], r[-1]))
        total += float(np.sum(jac * val * ss**L / rr ** (L + 1)))
        rr2 = a + h * uu * V
        ss2 = a + h * uu
        val2 = rr2**2 * ss2**2 * fs(np.clip(rr2, r[0], r[-1])) * gs(np.clip(ss2, r[0], r[-1]))
        total += float(np.sum(jac * val2 * rr2**L / ss2 ** (L + 1)))
    return total


# --------------------------------------------------------------------------
# real spherical harmonics
# --------------------------------------------------------------------------
def real_sph(l, m, theta, phi):
    """Real spherical harmonic Y^c_{l|m|} (m>=0) or Y^s_{l|m|} (m<0), orthonormal."""
    if m >= 0:
        val = sph_harm_y(l, m, theta, phi).real * math.sqrt(2.0)
        if m == 0:
            val = val / math.sqrt(2.0)
        return val
    else:
        return sph_harm_y(l, -m, theta, phi).imag * math.sqrt(2.0)


def real_sh_basis(lmax: int, n_theta: int, n_phi: int):
    """Values of the orthonormal real spherical harmonics on a product grid.

    Returns (Y, index) with Y[i] the flattened (theta, phi) values of the i-th
    harmonic and index a list of (l, m) pairs (m sign selects cos/sin).
    """
    xg, _ = leggauss(n_theta)
    theta = np.arccos(xg)
    phi = 2 * PI * np.arange(n_phi) / n_phi
    T, P = np.meshgrid(theta, phi, indexing="ij")
    vals, idx = [], []
    for l in range(lmax + 1):
        for m in range(-l, l + 1):
            vals.append(real_sph(l, m, T, P).ravel())
            idx.append((l, m))
    return np.array(vals), idx


def real_sh_transform(vals, Y, n_theta: int, n_phi: int, theta_w):
    """Coefficients of a band-limited function: c_i = int f Y_i dOmega.

    The phi rule is the trapezoid rule (exact for trigonometric polynomials of
    degree < n_phi/2) and the theta rule is Gauss--Legendre.
    """
    wfull = np.repeat(theta_w, n_phi) * (2 * PI / n_phi)
    return (Y * wfull[None, :]) @ np.asarray(vals).ravel()


# --------------------------------------------------------------------------
# E1: s-type Gaussians
# --------------------------------------------------------------------------
class SGauss:
    """Unnormalised s Gaussians exp(-a|x-A|^2) on arbitrary centres."""

    def __init__(self, centres, exponents):
        self.A = np.atleast_2d(np.asarray(centres, dtype=float))
        self.a = np.asarray(exponents, dtype=float).ravel()
        if len(self.A) == 1 and len(self.a) > 1:
            self.A = np.repeat(self.A, len(self.a), axis=0)
        n = len(self.a)
        self.n = n
        d = np.linalg.norm(self.A[:, None, :] - self.A[None, :, :], axis=-1)
        p = self.a[:, None] + self.a[None, :]
        mu = self.a[:, None] * self.a[None, :] / p
        self.S = (PI / p) ** 1.5 * np.exp(-mu * d**2)
        self.p, self.mu, self.d = p, mu, d
        self._T4 = None
        self._Q = None

    # ---- pair bookkeeping ----------------------------------------------
    def _pair_map(self):
        if self._Q is None:
            n = self.n
            Q = np.empty((n, n), dtype=int)
            cnt = 0
            for a in range(n):
                for b in range(a, n):
                    Q[a, b] = cnt
                    Q[b, a] = cnt
                    cnt += 1
            self._Q = Q
            self._npair = cnt
        return self._Q

    def pair_eri(self):
        """(pr|qs) tabulated as T[pair(p,r), pair(q,s)].

        For s primitives the product g_p g_r is a Gaussian of exponent
        pi = a_p + a_r at the weighted centre, with prefactor
            (pi/pi)^{3/2} exp(-a_p a_r/pi |A_p - A_r|^2)   (its overlap),
        and the Coulomb integral of two such product Gaussians is
            pref_1 pref_2 * erf(eta R)/R ,  eta = sqrt(pi1 pi2/(pi1+pi2)).
        """
        Q = self._pair_map()
        npair = self._npair
        pi = np.empty(npair)
        cen = np.zeros((npair, 3))
        pref = np.empty(npair)
        a = self.a
        A = self.A
        for p in range(self.n):
            for r in range(p, self.n):
                k = Q[p, r]
                pi[k] = a[p] + a[r]
                cen[k] = (a[p] * A[p] + a[r] * A[r]) / pi[k]
                pref[k] = (PI / pi[k]) ** 1.5 * math.exp(
                    -(a[p] * a[r] / pi[k]) * np.linalg.norm(A[p] - A[r]) ** 2)
        eta = np.sqrt(pi[:, None] * pi[None, :] / (pi[:, None] + pi[None, :]))
        dist = np.linalg.norm(cen[:, None, :] - cen[None, :, :], axis=-1)
        with np.errstate(divide="ignore", invalid="ignore"):
            ratio = np.where(dist > 1e-13, erf(eta * dist) / np.where(dist > 1e-13, dist, 1.0),
                             2.0 * eta / math.sqrt(PI))
        return pref[:, None] * pref[None, :] * ratio


    def exchange(self, P: np.ndarray) -> float:
        """(1/2) sum_{pqrs} P_pq P_rs (pr|qs) for a Hermitian P."""
        v = np.asarray(P, dtype=complex).ravel()
        # X = (1/2) sum_{pqrs} P_pq conj(P_rs) (pr|qs) = (1/2) v^H T4 v
        return 0.5 * float(np.real(np.conj(v) @ (self._t4_matrix() @ v)))

    def _t4_matrix(self):
        if self._T4 is None:
            Q = self._pair_map()
            PE = self.pair_eri()
            n = self.n
            T4 = PE[Q[:, None, :, None], Q[None, :, None, :]]  # (p,q,r,s) = (pr|qs)
            self._T4 = T4.reshape(n * n, n * n)
        return self._T4

    # ---- densities ------------------------------------------------------
    def rho_xyz(self, pts, P):
        """rho(x) = sum_pq P_pq g_p(x) g_q(x) at Cartesian points."""
        g = np.exp(-self.a[None, :] * np.sum((pts[:, None, :] - self.A[None, :, :]) ** 2, axis=-1))
        return np.einsum("ip,pq,iq->i", g, P, g)


def coulomb_primitive_pair(p, A, q, B):
    """Closed form  int int exp(-p|x-A|^2) exp(-q|y-B|^2) / |x-y|."""
    R = float(np.linalg.norm(np.asarray(A) - np.asarray(B)))
    rho = p * q / (p + q)
    pref = 2.0 * PI**2.5 / (p * q * math.sqrt(p + q))
    if R < 1e-13:
        return pref
    F0 = 0.5 * math.sqrt(PI / (rho * R * R)) * erf(math.sqrt(rho) * R)
    return pref * F0


# --------------------------------------------------------------------------
# density moment quadratures (independent schemes)
# --------------------------------------------------------------------------
def moment_spherical(rho_fun, r_max, n_r=200, n_theta=90, n_phi=180, power=1.0,
                     splits=()):
    """int rho^{4/3} d^3x, single-origin spherical grid, r = r_max u^power."""
    r, w = core.radial_rule(n_r, r_max, power=power, split=splits)
    xg, wx = leggauss(n_theta)
    phi = 2 * PI * (np.arange(n_phi) + 0.5) / n_phi
    total = 0.0
    for rk, wk in zip(r, w):
        vals = rho_fun(rk, xg, phi)
        total += wk * rk**2 * np.sum(np.clip(vals, 0.0, None) ** (4.0 / 3.0), axis=1) @ wx
    return total * (2 * PI / n_phi)


def moment_cylindrical(rho_fun_cyl, r_max, z_max, n_r=140, n_z=160, n_phi=64,
                       power=1.0):
    """int rho^{4/3} d^3x in cylindrical coordinates."""
    rr, wr = core.radial_rule(n_r, r_max, power=power)
    xg, wz = leggauss(n_z)
    zz = z_max * xg
    wz = wz * z_max
    phi = 2 * PI * (np.arange(n_phi) + 0.5) / n_phi
    tot = 0.0
    for rk, wk in zip(rr, wr):
        for zk, wzk in zip(zz, wz):
            vals = np.clip(rho_fun_cyl(rk, zk, phi), 0.0, None)
            tot += wk * wzk * rk * np.sum(vals ** (4.0 / 3.0))
    return tot * (2 * PI / n_phi)


def moment_cartesian(rho_fun_xyz, lo, hi, h):
    """int rho^{4/3} on a uniform Cartesian grid."""
    axes = np.arange(lo, hi + 0.5 * h, h)
    X, Y = np.meshgrid(axes, axes, indexing="ij")
    tot = 0.0
    for z in axes:
        pts = np.stack([X, Y, np.full_like(X, z)], axis=-1).reshape(-1, 3)
        vals = np.clip(rho_fun_xyz(pts), 0.0, None)
        tot += np.sum(vals ** (4.0 / 3.0))
    return tot * h**3


# --------------------------------------------------------------------------
# multipole exchange engines
# --------------------------------------------------------------------------
def _graded_panels(edges, kinks, n_panels, n_gl):
    """Composite Gauss rule on [-1,1] split at `kinks`, graded x = kink +- c t^2.

    The seeds of the Lane--Emden droplet behave like distance^{3/2} across a
    kink, so a quadratic grading next to each kink makes the integrand smooth
    and restores spectral convergence.
    """
    xs, ws = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        left_kink = any(abs(a - k) < 1e-14 for k in kinks)
        right_kink = any(abs(b - k) < 1e-14 for k in kinks)
        for p in range(n_panels):
            lo = a + (b - a) * p / n_panels
            hi = a + (b - a) * (p + 1) / n_panels
            graded = ((p == 0 and left_kink) or (p == n_panels - 1 and right_kink))
            x, w = leggauss(n_gl)
            t = 0.5 * (x + 1.0)
            wt = 0.5 * w
            if graded:
                if p == 0 and left_kink and not right_kink:
                    u = lo + (hi - lo) * t**2
                    ww = wt * (hi - lo) * 2 * t
                elif p == n_panels - 1 and right_kink and not left_kink:
                    u = hi - (hi - lo) * (1 - t) ** 2
                    ww = wt * (hi - lo) * 2 * (1 - t)
                else:
                    u = lo + (hi - lo) * t
                    ww = wt * (hi - lo)
            else:
                u = lo + (hi - lo) * t
                ww = wt * (hi - lo)
            xs.append(u)
            ws.append(ww)
    return np.concatenate(xs), np.concatenate(ws)


class AxisymGrid:
    """Angular nodes and Legendre tables for an axisymmetric multipole expansion.

    For every radial node the u = cos(theta) rule is split at the kinks of the
    integrand (`kink_fun`) and graded there, and the Legendre table is built
    once and reused for every orbital pair.
    """

    def __init__(self, r_nodes, Lmax: int, kink_fun=None, n_gl: int = 12,
                 n_panels: int = 2):
        self.r = np.asarray(r_nodes, dtype=float)
        self.Lmax = Lmax
        self.nodes = []
        for rk in self.r:
            kinks = [k for k in (list(kink_fun(rk)) if kink_fun is not None else [])
                     if -1.0 < k < 1.0]
            edges = [-1.0] + sorted(kinks) + [1.0]
            u, wt = _graded_panels(edges, sorted(kinks), n_panels, n_gl)
            P = np.empty((Lmax + 1, len(u)))
            P[0] = 1.0
            if Lmax >= 1:
                P[1] = u
            for L in range(2, Lmax + 1):
                P[L] = ((2 * L - 1) * u * P[L - 1] - (L - 1) * P[L - 2]) / L
            self.nodes.append((u, wt, P))

    def coefficients(self, fun):
        """Legendre coefficients C_L(r) of fun(r, u): fun = sum_L C_L Y_{L0}."""
        C = np.zeros((self.Lmax + 1, len(self.r)))
        norm = math.sqrt(PI) * np.sqrt(2 * np.arange(self.Lmax + 1) + 1)
        for k, (u, wt, P) in enumerate(self.nodes):
            vals = np.asarray(fun(self.r[k], u), dtype=float)
            C[:, k] = norm * (P @ (wt * vals))
        return C

    def self_coulomb(self, fun, w, pid, edges, n_tri: int = 12, coeff=None):
        """<<f, f>> = int int f(x) f(y)/|x-y| for an axisymmetric real f."""
        C = self.coefficients(fun) if coeff is None else coeff
        tot = 0.0
        for L in range(self.Lmax + 1):
            tot += (4 * PI / (2 * L + 1)) * couple_L(
                self.r, w, pid, C[L], C[L], L, n_tri=n_tri, edges_r=edges)
        return tot


def axisym_exchange(orbitals, lambdas, grid: "AxisymGrid", w, pid, edges,
                    n_tri: int = 12, return_pairs: bool = False):
    """X for a state given by *orthonormal* axisymmetric orbitals.

    X = (1/2) sum_{ij} lambda_i lambda_j [<<Re rho_ij, Re rho_ij>> +
                                         <<Im rho_ij, Im rho_ij>>]
      with rho_ij = phi_i conj(phi_j);  for real orbitals the imaginary parts
    vanish and only i <= j contribute, giving the familiar
    X = sum_i D(rho_ii) + 2 sum_{i<j} D(rho_ij).
    """
    n = len(orbitals)
    lam = np.asarray(lambdas, dtype=float)
    total = 0.0
    acc = {}
    for i in range(n):
        for j in range(i, n):
            if lam[i] == 0.0 or lam[j] == 0.0:
                continue
            weight = lam[i] * lam[j]
            re_fun = lambda r, u, a=orbitals[i], b=orbitals[j]: np.real(
                np.asarray(a(r, u)) * np.conj(np.asarray(b(r, u))))
            im_fun = lambda r, u, a=orbitals[i], b=orbitals[j]: np.imag(
                np.asarray(a(r, u)) * np.conj(np.asarray(b(r, u))))
            val = grid.self_coulomb(re_fun, w, pid, edges, n_tri=n_tri)
            imc = grid.coefficients(im_fun)
            if np.any(imc != 0.0):
                val += grid.self_coulomb(im_fun, w, pid, edges, n_tri=n_tri, coeff=imc)
            mult = 1.0 if i == j else 2.0
            total += 0.5 * mult * weight * val
            acc[(i, j)] = val
    return (total, acc) if return_pairs else total


def general_exchange(orbitals, lambdas, r_nodes, w, pid, edges, Lmax: int,
                     Ymat, idx, n_theta: int, n_phi: int, theta_w,
                     n_tri: int = 12):
    """Same as axisym_exchange for orbitals evaluated on Cartesian points."""
    xg, wxx = np.polynomial.legendre.leggauss(n_theta)
    th = np.arccos(xg)
    phis = 2 * PI * np.arange(n_phi) / n_phi
    T, Ph = np.meshgrid(th, phis, indexing="ij")
    n = len(orbitals)
    lam = np.asarray(lambdas, dtype=float)
    total = 0.0
    for i in range(n):
        for j in range(i, n):
            if lam[i] == 0.0 or lam[j] == 0.0:
                continue
            Cre = np.zeros((len(idx), len(r_nodes)))
            Cim = np.zeros((len(idx), len(r_nodes)))
            for k, rk in enumerate(r_nodes):
                pts = np.stack([rk * np.sin(T) * np.cos(Ph), rk * np.sin(T) * np.sin(Ph),
                                rk * np.cos(T)], axis=-1).reshape(-1, 3)
                prod = np.asarray(orbitals[i](pts)) * np.conj(np.asarray(orbitals[j](pts)))
                Cre[:, k] = real_sh_transform(prod.real, Ymat, n_theta, n_phi, theta_w)
                if np.any(prod.imag != 0.0):
                    Cim[:, k] = real_sh_transform(prod.imag, Ymat, n_theta, n_phi, theta_w)
            val = 0.0
            for comp, (l, m) in enumerate(idx):
                val += (4 * PI / (2 * l + 1)) * couple_L(
                    r_nodes, w, pid, Cre[comp], Cre[comp], l, n_tri=n_tri, edges_r=edges)
                if np.any(Cim[comp] != 0.0):
                    val += (4 * PI / (2 * l + 1)) * couple_L(
                        r_nodes, w, pid, Cim[comp], Cim[comp], l, n_tri=n_tri, edges_r=edges)
            mult = 1.0 if i == j else 2.0
            total += 0.5 * mult * lam[i] * lam[j] * val
    return total


# --------------------------------------------------------------------------
# density moment for axisymmetric densities with kink splitting
# --------------------------------------------------------------------------
def moment_axisym(rho_fun, r_nodes, w, kink_fun=None, n_gl: int = 10, n_panels: int = 1):
    """2 pi int r^2 dr int_{-1}^{1} du rho^{4/3}, with kink-aware u rule."""
    tot = 0.0
    for rk, wk in zip(r_nodes, w):
        kinks = [k for k in (list(kink_fun(rk)) if kink_fun is not None else [])
                 if -1.0 < k < 1.0]
        edges = [-1.0] + sorted(kinks) + [1.0]
        u, wt = _graded_panels(edges, sorted(kinks), n_panels, n_gl)
        vals = np.clip(rho_fun(rk, u), 0.0, None) ** (4.0 / 3.0)
        tot += wk * rk**2 * (wt @ vals)
    return 2 * PI * tot
