"""Self-tests for the WP-4B-3 engines.

Every test here is a *calibration* of a numerical route against something that
is known independently: a closed form, a brute-force 3D quadrature, a finite
difference of an exact formula, an exact decimal identity, or a second
independent route.  Nothing is compared against a stored number without also
being re-derived.

Run:  python3 -B selftest.py            (exit status 0 <=> all tests pass)
"""
from __future__ import annotations

import json
import math
import sys
import time
from decimal import Decimal, getcontext

import numpy as np

import b3core as core
import b3fourier as fo
import b3states as st
import make_summary as ms
import verify_gate as vg

RESULTS = []


def check(name: str, value, tol: float, note: str = "") -> bool:
    ok = bool(np.isfinite(value) and abs(value) <= tol)
    RESULTS.append(dict(test=name, metric=float(value), tol=float(tol),
                        passed=ok, note=note))
    print(f"[{'PASS' if ok else 'FAIL'}] {name:44s} {value:+.3e} (tol {tol:.1e}) {note}")
    return ok


def expect(name: str, cond: bool, note: str = "") -> bool:
    RESULTS.append(dict(test=name, metric=1.0 if cond else 0.0, tol=1.0,
                        passed=bool(cond), note=note))
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {note}")
    return bool(cond)


def pair_index(n: int, a: int, b: int) -> int:
    """Index of the unordered pair (min,max) in ``numpy.triu_indices(n)`` order."""
    lo, hi = (a, b) if a <= b else (b, a)
    k = 0
    for i in range(n):
        for j in range(i, n):
            if i == lo and j == hi:
                return k
            k += 1
    raise KeyError((a, b))


# ---------------------------------------------------------------------------
# T1 -- Boys function
# ---------------------------------------------------------------------------
def t1_boys():
    T = np.array([0.0, 1e-9, 0.37, 1.9, 4.0, 4.0001, 9.3, 41.0, 130.0])
    F = core.boys(12, T)
    ref = np.array([0.5 * math.sqrt(math.pi / t) * math.erf(math.sqrt(t)) if t > 0 else 1.0
                    for t in T])
    check("T1 Boys F0 vs erfc closed form", float(np.max(np.abs(F[0] - ref) / np.maximum(ref, 1e-300))), 1e-13)
    worst = 0.0
    for t in (0.37, 2.5, 8.0, 30.0):
        Fn = core.boys(10, np.array([t]))[:, 0]
        rec = ((2 * np.arange(10) + 1) * Fn[:10] - math.exp(-t)) / (2 * t)
        worst = max(worst, float(np.max(np.abs(rec - Fn[1:11]) / np.abs(Fn[1:11]))))
    check("T1 Boys upward recurrence identity", worst, 1e-12)


# ---------------------------------------------------------------------------
# T2 -- overlaps against brute-force 3D Gauss--Legendre quadrature
# ---------------------------------------------------------------------------
def _brute_overlap(basis, p, q, half=7.0, n=90):
    x, w = np.polynomial.legendre.leggauss(n)
    xs = half * x
    ws = half * w
    X, Y, Z = np.meshgrid(xs, xs, xs, indexing="ij")
    pts = np.stack([X.ravel(), Y.ravel(), Z.ravel()], axis=1)
    W = np.einsum("i,j,k->ijk", ws, ws, ws).ravel()
    g = basis.values(pts)
    return float(W @ (g[:, p] * g[:, q]))


def t2_overlap():
    rng = np.random.default_rng(7)
    worst = 0.0
    b = core.CGBasis([[0.0, 0.0, 0.0], [0.41, -0.23, 0.17], [0.9, 0.55, -0.4]],
                     [0.75, 1.6, 2.4],
                     [[1, 0, 0], [2, 1, 0], [0, 0, 2]])
    for p in range(3):
        for q in range(3):
            num = _brute_overlap(b, p, q)
            if abs(b.S[p, q]) > 1e-8:
                worst = max(worst, abs(num / b.S[p, q] - 1.0))
            else:
                worst = max(worst, abs(num))
    check("T2 overlap vs brute-force 3D quadrature", worst, 2e-11,
          "s, p, d on 3 centres")
    check("T2 overlap symmetry max|S-S^T|", float(np.max(np.abs(b.S - b.S.T))), 1e-15)


# ---------------------------------------------------------------------------
# T3 -- Coulomb integrals against closed forms and exact derivative identities
# ---------------------------------------------------------------------------
def _prim_coulomb(p, P, q, Q):
    """Closed form int int exp(-p|x-P|^2) exp(-q|y-Q|^2)/|x-y|."""
    R = float(np.linalg.norm(np.asarray(P) - np.asarray(Q)))
    rho = p * q / (p + q)
    pref = 2.0 * math.pi ** 2.5 / (p * q * math.sqrt(p + q))
    if R < 1e-13:
        return pref
    F0 = 0.5 * math.sqrt(math.pi / (rho * R * R)) * math.erf(math.sqrt(rho) * R)
    return pref * F0


def _prod(a, A, b, B):
    p = a + b
    P = (a * np.asarray(A) + b * np.asarray(B)) / p
    mu = a * b / p
    K = math.exp(-mu * float(np.sum((np.asarray(A) - np.asarray(B)) ** 2)))
    return p, P, K


def t3_eri():
    A = (0.0, 0.0, 0.0)
    B = (0.37, -0.21, 0.13)
    a, b, d = 0.83, 1.7, 1.4
    # (s_A s_B | s_B s_B) with two different s functions at B
    basis = core.CGBasis([A, B, B], [a, b, d], [[0, 0, 0]] * 3)
    C = basis._pair_pair_coulomb()

    def closed(Ashift=(0.0, 0.0, 0.0)):
        p1, P1, K1 = _prod(a, np.asarray(A) + np.asarray(Ashift), b, B)
        p2, P2, K2 = _prod(b, B, d, B)
        return K1 * K2 * _prim_coulomb(p1, P1, p2, P2)

    i1 = pair_index(3, 0, 1)
    i2 = pair_index(3, 1, 2)
    check("T3 (ss|ss) vs closed-form primitive", abs(C[i1, i2] / closed() - 1.0), 1e-13)

    # exact derivative identities for p and d functions on the first centre
    h = 1e-5

    def fd(axis, order=1):
        e = np.zeros(3)
        e[axis] = h
        if order == 1:
            return (closed(e) - closed(-e)) / (2 * h)
        return (closed(e) - 2 * closed() + closed(-e)) / h ** 2

    for ax in range(3):
        pw = [0, 0, 0]
        pw[ax] = 1
        got = core.CGBasis([A, B, B], [a, b, d], [pw, [0, 0, 0], [0, 0, 0]])._pair_pair_coulomb()[i1, i2]
        check(f"T3 (p{ax} s|ss) vs d/dA_x of exact formula",
              abs(got / (fd(ax) / (2 * a)) - 1.0), 1e-8)
    got = core.CGBasis([A, B, B], [a, b, d], [[2, 0, 0], [0, 0, 0], [0, 0, 0]])._pair_pair_coulomb()[i1, i2]
    # (x-A)^2 exp(-a|x-A|^2) = [d^2/dA_x^2 + 2a] exp(-a|x-A|^2) / (4a^2)
    pred_xx = (fd(0, 2) + 2 * a * closed()) / (4 * a * a)
    check("T3 (d_xx s|ss) vs d^2/dA_x^2 of exact formula",
          abs(got / pred_xx - 1.0), 2e-5)

    def fd_mixed():
        e0 = np.array([h, 0.0, 0.0])
        e1 = np.array([0.0, h, 0.0])
        return (closed(e0 + e1) - closed(e0 - e1) - closed(-e0 + e1) + closed(-e0 - e1)) / (4 * h * h)
    got = core.CGBasis([A, B, B], [a, b, d], [[1, 1, 0], [0, 0, 0], [0, 0, 0]])._pair_pair_coulomb()[i1, i2]
    # (x-A)(y-A) exp = d^2/(dA_x dA_y) exp / (4a^2)
    check("T3 (d_xy s|ss) vs mixed derivative of exact formula",
          abs(got / (fd_mixed() / (4 * a * a)) - 1.0), 2e-5)

    # independent pure-s exchange: erf closed-form vs Boys/McMurchie--Davidson
    bs = core.CGBasis([[0.0, 0.0, 0.0], [0.6, 0.1, -0.2], [-0.3, 0.7, 0.4]],
                      [0.8, 1.3, 0.5], [[0, 0, 0]] * 3)
    Sinv = _lowdin(bs.S)
    Pss = Sinv @ np.diag([1.0, 0.6, 0.3]).astype(complex) @ Sinv
    check("T3 pure-s exchange: erf closed form vs MD ERI",
          abs(bs.exchange_erf(Pss) / bs.exchange(Pss) - 1.0), 1e-13)
    # permutation symmetry: same four functions with the y-side pair listed first
    C2 = core.CGBasis([B, B, A], [b, d, a], [[0, 0, 0]] * 3)._pair_pair_coulomb()
    j1 = pair_index(3, 0, 1)          # (s_B^b s_B^d)  -> y-side of the original
    j2 = pair_index(3, 0, 2)          # (s_B^b s_A^a)  -> x-side of the original
    check("T3 ERI symmetry under x<->y swap", abs(C2[j1, j2] / C[i1, i2] - 1.0), 1e-13)


# ---------------------------------------------------------------------------
# T4 -- exchange energy: closed form, covariance, complex phase reduction
# ---------------------------------------------------------------------------
def _norm_s(alpha):
    return math.sqrt((2.0 * alpha / math.pi) ** 1.5)


def t4_exchange():
    alpha = 1.3
    b = core.CGBasis([[0.0, 0.0, 0.0]], [alpha], [[0, 0, 0]])
    c2 = _norm_s(alpha) ** 2
    P = np.array([[c2]], dtype=complex)
    X = b.exchange(P)
    ref = c2 ** 2 * math.pi ** 2.5 / (8 * alpha ** 2.5)
    check("T4 X single Gaussian vs closed form", abs(X / ref - 1.0), 1e-14)
    I = core.spherical_moment(b, P, (48, 30, 60), r_max=14.0, power=1.6)
    refI = c2 ** (4.0 / 3.0) * (3 * math.pi / (8 * alpha)) ** 1.5
    check("T4 I single Gaussian vs closed form", abs(I / refI - 1.0), 1e-11)
    check("T4 ratio == 1/(sqrt2 (3/4)^{3/2})",
          abs((X / I) / (1.0 / (math.sqrt(2) * 0.75 ** 1.5)) - 1.0), 1e-11)

    # translation covariance of X (exact) and of I (co-moving grid) for a
    # 3-function s/p/p complex state.  Rotation is NOT tested because Cartesian
    # angular powers are frame-dependent: translating the whole state leaves X
    # and I invariant; rotating only the centres does not rotate the state.
    sites = np.array([[0.0, 0.0, 0.0], [1.15, 0.0, 0.0], [0.5, 0.9, -0.3]])
    exps = [1.0, 1.0, 1.5]
    pws = [[0, 0, 0], [1, 0, 0], [0, 1, 0]]
    rng = np.random.default_rng(3)
    M = rng.normal(size=(3, 2)) + 1j * rng.normal(size=(3, 2))
    Q, _ = np.linalg.qr(M)
    vals = []
    for shift in (np.zeros(3), np.array([0.7, -1.9, 2.2])):
        bb = core.CGBasis(sites + shift, exps, pws)
        Sinv = _lowdin(bb.S)
        P2 = Sinv @ (Q @ np.diag([1.0, 0.6]) @ Q.conj().T) @ Sinv
        I = core.spherical_moment(bb, P2, (48, 30, 60),
                                  centre=tuple(sites.mean(axis=0) + shift),
                                  r_max=14.0, power=1.6)
        vals.append((bb.exchange(P2), I))
    check("T4 X translation covariance", abs(vals[1][0] / vals[0][0] - 1.0), 1e-12)
    check("T4 I translation covariance (co-moving grid)", abs(vals[1][1] / vals[0][1] - 1.0), 1e-8)

    # d-function exchange: analytic ERI vs the independent Fourier route, so the
    # Boys-derivative Coulomb reduction for L=2 products is cross-validated.
    bb = core.CGBasis([[0.0, 0.0, 0.0], [0.8, 0.3, -0.2]], [1.1, 1.6],
                      [[2, 0, 0], [1, 1, 0]])
    Sinv = _lowdin(bb.S)
    Pd = Sinv @ np.diag([1.0, 0.5]).astype(complex) @ Sinv
    Xa = bb.exchange(Pd)
    Xf = fo.fourier_exchange(bb, Pd, order=(52, 40, 80), k_max=16.0)
    check("T4 d-function X: analytic ERI vs Fourier", abs(Xf / Xa - 1.0), 5e-6,
          f"Xa={Xa:.9f}")


def _lowdin(S):
    ev, U = np.linalg.eigh(S)
    if ev.min() <= 0:
        raise np.linalg.LinAlgError(f"singular overlap (min eig {ev.min():.3e})")
    return (U / np.sqrt(ev)) @ U.T


# ---------------------------------------------------------------------------
# T5 -- I = int rho^{4/3}: two independent grid families and convergence
# ---------------------------------------------------------------------------
def t5_moment():
    sites = np.array([[0.0, 0.0, 0.0], [1.2, 0.3, -0.2], [-0.6, 1.0, 0.5], [0.2, -1.1, 0.8]])
    cen, exps, pws = [], [], []
    for i in range(sites.shape[0]):
        for (e, pw) in ((1.1, [0, 0, 0]), (0.65, [1, 0, 0]), (1.9, [0, 1, 0])):
            cen.append(sites[i]); exps.append(e); pws.append(pw)
    bb = core.CGBasis(cen, exps, pws)
    Sinv = _lowdin(bb.S)
    rng = np.random.default_rng(13)
    M = rng.normal(size=(bb.n, 4)) + 1j * rng.normal(size=(bb.n, 4))
    Qo, _ = np.linalg.qr(M)
    P = Sinv @ (Qo @ np.diag([1.0, 1.0, 0.7, 0.5]) @ Qo.conj().T) @ Sinv
    vals = {}
    for tag, order in (("becke_a", (40, 18, 36)), ("becke_b", (64, 26, 52)),
                       ("sph_a", (40, 30, 60)), ("sph_b", (64, 44, 88))):
        t0 = time.time()
        # Two genuinely independent fuzzy-Voronoi partitions: different
        # partition power (8 vs 12) and different node counts.  Both are true
        # partitions of unity, so they converge to the same exact integral; the
        # single-origin spherical rule is only a loose sanity bound because it
        # cannot resolve several compact blobs over a large box.
        if tag == "becke_a":
            vals[tag] = core.beck_moment(bb, P, order, sites, power=8.0)
        elif tag == "becke_b":
            vals[tag] = core.beck_moment(bb, P, order, sites, power=12.0)
        else:
            vals[tag] = core.spherical_moment(bb, P, order, r_max=12.0, power=1.6,
                                              splits=(0.5, 1.0, 1.5, 2.0))
        print(f"    {tag} {order}: I={vals[tag]:.12f}  ({time.time()-t0:.1f}s)")
    ref = vals["becke_b"]
    check("T5 two independent Becke partitions agree", abs(vals["becke_a"] / ref - 1.0), 1e-5)
    # the single-origin spherical rule is recorded only as a diagnostic: it is
    # known to misintegrate several compact blobs spread over a large box and is
    # NOT used as the independent reference for multi-centre states.
    print(f"    [diagnostic] single-origin spherical a={vals['sph_a']:.9f} "
          f"b={vals['sph_b']:.9f} (not an independent reference for spread states)")
    return ref


# ---------------------------------------------------------------------------
# T6 -- independent Fourier-space exchange route
# ---------------------------------------------------------------------------
def t6_fourier():
    # J_t moments against direct quadrature
    worst = 0.0
    for p, k in ((0.7, 0.9), (1.9, -2.4), (0.3, 0.0)):
        x, w = np.polynomial.legendre.leggauss(1400)
        u = 11.0 * x
        w = 11.0 * w
        for t in range(5):
            ref = np.sum(w * (u ** t) * np.exp(-p * u * u - 1j * k * u))
            got = fo.jt_moments(np.array([p]), np.array([k]))[t, 0]
            worst = max(worst, abs(got - ref) / max(1.0, abs(ref)))
    check("T6 J_t moments vs direct quadrature", worst, 1e-8)

    alpha = 1.3
    b = core.CGBasis([[0.0, 0.0, 0.0]], [alpha], [[0, 0, 0]])
    c2 = _norm_s(alpha) ** 2
    P = np.array([[c2]], dtype=complex)
    Xa = b.exchange(P)
    for order, kmax in (((30, 26, 52), 12.0), ((44, 34, 68), 14.0)):
        t0 = time.time()
        Xf = fo.fourier_exchange(b, P, order=order, k_max=kmax)
        check(f"T6 X Fourier {(order)} vs analytic", abs(Xf / Xa - 1.0), 2e-9,
              f"{time.time()-t0:.1f}s")

    # multi-centre complex state with s, p and d functions on 3 centres
    sites = np.array([[0.0, 0.0, 0.0], [1.05, 0.2, -0.25], [0.30, 0.85, 0.4]])
    cen, exps, pws = [], [], []
    for i in range(3):
        for (e, pw) in ((1.15, [0, 0, 0]), (0.8, [1, 0, 0]), (2.0, [0, 1, 1])):
            cen.append(sites[i]); exps.append(e); pws.append(pw)
    bb = core.CGBasis(cen, exps, pws)
    Sinv = _lowdin(bb.S)
    rng = np.random.default_rng(11)
    M = rng.normal(size=(9, 3)) + 1j * rng.normal(size=(9, 3))
    Q, _ = np.linalg.qr(M)
    P2 = Sinv @ (Q @ np.diag([1.0, 0.8, 0.4]) @ Q.conj().T) @ Sinv
    Xa2 = bb.exchange(P2)
    for order, kmax in (((36, 30, 60), 13.0), ((52, 40, 80), 15.0)):
        t0 = time.time()
        Xf = fo.fourier_exchange(bb, P2, order=order, k_max=kmax)
        check(f"T6 X Fourier complex state {order}", abs(Xf / Xa2 - 1.0), 2e-7,
              f"{time.time()-t0:.1f}s")

    # genuinely complex m=3 vortex f-orbital (x+iy)^3: analytic ERI vs Fourier,
    # locking in the L=3 Cartesian support used by the vortex scan family.
    # (x + i y)^3 = x^3 + 3i x^2 y - 3 x y^2 - i y^3; powers ordered
    # [x^3, x y^2, x^2 y, y^3] so the y^3 coefficient is -i (not -1).
    pw = [[3, 0, 0], [1, 2, 0], [2, 1, 0], [0, 3, 0]]
    coef = np.array([1.0, -3.0, 3.0j, -1.0j])
    bf = core.CGBasis([[0.0, 0.0, 0.0]] * 4, [1.1] * 4, pw)
    Sf = bf.S
    c = coef / math.sqrt(float(np.real(coef.conj() @ Sf @ coef)))
    Pf = np.outer(c, c.conj())
    Xa3 = bf.exchange(Pf)
    Xf3 = fo.fourier_exchange(bf, Pf, order=(70, 52, 104), k_max=20.0)
    check("T6 vortex m=3 f-orbital: analytic ERI vs Fourier", abs(Xf3 / Xa3 - 1.0), 1e-6,
          f"tr(PS)={float(np.real(np.trace(Pf@Sf))):.6f}")


# ---------------------------------------------------------------------------
# T7 -- exact decimal cube test
# ---------------------------------------------------------------------------
def t7_cube():
    getcontext().prec = 90
    d = Decimal
    pi = d(core.PI_REF)
    c_ps = (d(1174) / d(1000)) * (d(3) / d(4)) * (d(6) / pi) ** (d(1) / d(3))
    resid = (c_ps ** 3 * 32 * pi * d(1000) ** 3 - 81 * d(1174) ** 3) / (81 * d(1174) ** 3)
    check("T7 exact decimal cube residual at C_PS (rel)", float(abs(resid)), 1e-45)
    check("T7 |C_PS - 1.0924372144738434|",
          abs(core.C_PS - 1.0924372144738434), 5e-16)
    check("T7 cube_test(C_PS) relative", abs(core.cube_test(core.C_PS) / (81 * 1174.0 ** 3)), 1e-15)
    expect("T7 cube_test(C_PS*(1+1e-9)) > 0", core.cube_test(core.C_PS * (1 + 1e-9)) > 0.0)
    expect("T7 cube_test(C_PS*(1-1e-9)) < 0", core.cube_test(core.C_PS * (1 - 1e-9)) < 0.0)
    expect("T7 exceeds_ps(1.0924) False", not core.exceeds_ps(1.0924))
    expect("T7 exceeds_ps(1.0937) True", core.exceeds_ps(1.0937))


# ---------------------------------------------------------------------------
# T8 -- Lane--Emden droplet calibration
# ---------------------------------------------------------------------------
def t8_emden():
    t0 = time.time()
    drop = core.EmdenDroplet()
    print(f"    Emden s1={drop.s1:.13f} J3={drop.J3:.10f} J4={drop.J4:.10f} mass={drop.mass:.10f}")
    check("T8 s1 vs 6.8968486193769608", abs(drop.s1 / 6.8968486193769608 - 1.0), 1e-12)
    c1 = 3 * math.pi / drop.J3 ** (2.0 / 3.0)
    check("T8 C_1 = 3 pi / J3^{2/3} vs reference", abs(c1 / core.C_1_REF - 1.0), 1e-9)
    X = drop.self_X()
    I = drop.I4_3()
    check("T8 exact droplet X/I vs C_1 (radial quadrature)",
          abs((X / I) / core.C_1_REF - 1.0), 2e-7,
          f"X={X:.9f} I={I:.9f} ({time.time()-t0:.1f}s)")

    # Gaussian fit of the droplet orbital, used by the overlap scan.  A single
    # fitted orbital must reproduce C_1 to <= 1e-4 (plan calibration target).
    alphas, coeffs = drop.gaussian_fit(n_g=8)
    gb = core.CGBasis([[0.0, 0.0, 0.0]] * len(alphas), list(alphas),
                      [[0, 0, 0]] * len(alphas))
    S = gb.S
    cc = coeffs / math.sqrt(float(coeffs @ S @ coeffs))
    Pg = np.outer(cc, cc).astype(complex)
    Xg = gb.exchange(Pg)
    Ig = core.spherical_moment(gb, Pg, (80, 40, 80), r_max=14.0, power=1.6)
    check("T8 Gaussian-fit single droplet X/I vs C_1", abs((Xg / Ig) / core.C_1_REF - 1.0),
          1e-4, f"ratio={Xg/Ig:.9f} tr(PS)={float(np.real(np.trace(Pg@S))):.6f}")
    # radial quadrature order convergence of the exact I at an overlap radius
    i1 = drop.I4_3(n_r=200)
    i2 = drop.I4_3(n_r=800)
    check("T8 I4_3 radial order convergence", abs(i1 / i2 - 1.0), 1e-8,
          f"{i1:.10f} vs {i2:.10f}")


# ---------------------------------------------------------------------------
# T9 -- gauge-invariant complexity criterion, incl. high-precision re-check
# ---------------------------------------------------------------------------
def ring_invariant(gamma, triple):
    i, j, k = triple
    prod = gamma[i, j] * gamma[j, k] * gamma[k, i]
    den = abs(prod)
    if den < 1e-18:
        return 0.0
    return float(abs(prod.imag) / den)


class DC:
    """Minimal exact Decimal complex number (re, im)."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Decimal(re)
        self.im = Decimal(im)

    def __mul__(self, o):
        return DC(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __add__(self, o):
        return DC(self.re + o.re, self.im + o.im)

    def conj(self):
        return DC(self.re, -self.im)

    def abs(self):
        return (self.re * self.re + self.im * self.im).sqrt()


def _shell_state(alpha, occ):
    """Single-centre p-shell with the two l=|1| vortex orbitals v+-=(px +- i py)
    and pz, S-orthonormalised, occupied with ``occ`` (must lie in [0, 1])."""
    pows = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    cen = [(0.0, 0.0, 0.0)] * 3
    exps = [alpha] * 3
    basis = core.CGBasis(cen, exps, pows)
    S = basis.S
    vp = np.array([1.0, 1.0j, 0.0]);  vm = np.array([1.0, -1.0j, 0.0]);  pz = np.array([0.0, 0.0, 1.0])
    O = np.array([vp, vm, pz]).T
    G = O.conj().T @ S @ O
    evG, vecG = np.linalg.eigh(G)
    O = O @ ((vecG / np.sqrt(evG)) @ vecG.conj().T)          # S-orthonormalise
    return st.State(cen, exps, pows, orb_coeff=O, occ=np.asarray(occ, dtype=float),
                    label="shell", params=f"a={alpha}")


def t9_gauge():
    # REAL-SPACE ring on ACTUAL states (gauge-invariant), not basis matrices.
    # ---- pure-gauge / real regression: a REAL 1-RDM (or real orbitals dressed
    # by a common per-site phase) has a real-space kernel gamma(x,y) that is real
    # up to a phase that cancels in the ring product -> invariant exactly 0. ----
    rng = np.random.default_rng(5)
    sites = np.array([[0.0, 0.0, 0.0], [1.3, 0.0, 0.0], [0.2, 1.1, -0.4], [-0.6, 0.3, 0.9]])
    cen, exps, pows = [], [], []
    for sidx in range(4):
        for (e, pw) in ((1.0, [0, 0, 0]), (1.3, [1, 0, 0])):
            cen.append(sites[sidx]); exps.append(e); pows.append(pw)
    basis = core.CGBasis(cen, exps, pows)
    Sinv = _lowdin(basis.S)
    Rr = rng.normal(size=(basis.n, 3))
    Qr, _ = np.linalg.qr(Rr)
    orb_real = Sinv @ Qr                                     # REAL orbitals
    sreal = st.State(cen, exps, pows, orb_coeff=orb_real.astype(complex),
                     occ=np.array([0.9, 0.6, 0.3]))
    v_real, _, _ = sreal.max_realspace_ring()
    check("T9 real 1-RDM real-space ring invariant", v_real, 1e-12,
          "P real -> gamma real -> ring exactly real")
    # pure gauge: each occupied orbital carries its own global phase e^{i theta_i}
    # (the physically irrelevant U(1) phase; when orbitals are site-localised this
    # is a per-site phase).  It leaves gamma(x,y)=sum_i occ_i phi_i(x) phi_i(y)^*
    # exactly invariant, so the real-space ring stays zero.
    theta = rng.uniform(0, 2 * math.pi, size=orb_real.shape[1])
    orb_gauge = orb_real * np.exp(1j * theta)[None, :]
    sgauge = st.State(cen, exps, pows, orb_coeff=orb_gauge, occ=np.array([0.9, 0.6, 0.3]))
    v_gauge, _, _ = sgauge.max_realspace_ring()
    check("T9 per-orbital-phase gauge real-space ring invariant", v_gauge, 1e-12,
          "irrelevant per-orbital U(1) phase cancels in the ring product")

    # ---- genuinely complex: a VALID fermionic 1-RDM (occupations in [0,1], NOT
    # 1.05) on an S-orthonormal vortex shell -> nonzero real-space ring. ----
    s_cx = _shell_state(0.9, [0.9, 0.3, 0.6])
    chk = s_cx.checks()
    expect("T9 complex state occupations in [0,1]",
           chk["min_occ"] >= -1e-8 and chk["max_occ"] <= 1.0 + 1e-8,
           f"[{chk['min_occ']:.3f},{chk['max_occ']:.3f}]")
    val, wit, _ = s_cx.max_realspace_ring()
    check("T9 vortex state real-space ring > 1e-6", -min(0.0, val - 1e-6) / 1e-6, 1e-9,
          f"value={val:.6f}")
    # independent 60-digit Decimal recomputation at the SAME spatial witnesses,
    # on the actual saved state record (not a synthetic matrix).
    hp = core.realspace_ring_hp(s_cx.record(), [list(p) for p in wit], prec=60)
    check("T9 real-space ring vs 60-digit Decimal", abs(val - hp) / max(hp, 1e-30), 1e-12,
          f"float={val:.12f} decimal={hp:.12f}")


# ---------------------------------------------------------------------------
# T10 -- verification-gate verdict logic (raw exceedance handling, trace, sync)
# ---------------------------------------------------------------------------
def _real_test_rec(trace_PS=None):
    """A small valid real s/p state as a scan record (X and ratio self-consistent)."""
    cen = [(0.0, 0.0, 0.0), (1.1, 0.0, 0.0), (0.3, 0.9, -0.2)]
    exps = [1.0, 1.2, 0.8]
    pows = [[0, 0, 0], [1, 0, 0], [0, 1, 0]]
    basis = core.CGBasis(cen, exps, pows)
    Sinv = _lowdin(basis.S)
    occ = np.array([1.0, 0.6])
    orb = Sinv[:, :2]
    state = st.State(cen, exps, pows, orb_coeff=orb.astype(complex), occ=occ)
    P = state.P()
    Xcf = basis.exchange(P)
    info = core.axial_chain_info(basis)
    rho = lambda pts: basis.density_orbital(state.orb_coeff, state.occ, pts)
    _, Ib, _, _ = vg.independent_I(basis, P, state, info, rho)
    ratio = Xcf / Ib
    chk = state.checks()
    return dict(family="TEST", label="t", params="t", record=state.record(),
                ratio=float(ratio), X=float(Xcf), I=float(Ib), cube_test=float(core.cube_test(ratio)),
                trace_PS=chk["trace_PS"] if trace_PS is None else float(trace_PS),
                exceeds_CPS_raw=False, ring_invariant=0.0)


def t10_gate():
    quiet = lambda *_a, **_k: None

    # P1-3: a valid state verifies clean; tampering saved trace to 17, or setting
    # saved trace_PS=None or X=None all trigger validity issues -> GATE_FAILED.
    good = vg.verify_one(_real_test_rec(), quiet)
    expect("T10 valid state: no validity issues", not good["validity_issues"],
           str(good["validity_issues"]))
    tampered = vg.verify_one(_real_test_rec(trace_PS=17.0), quiet)
    v_tamper, _, _, _ = vg.assemble_verdict([], [tampered], [])
    expect("T10 trace tampered to 17 -> validity issue", bool(tampered["validity_issues"]),
           str(tampered["validity_issues"]))
    expect("T10 trace tampered -> GATE_FAILED", v_tamper == "GATE_FAILED", v_tamper)

    rec_null_t = _real_test_rec(); rec_null_t["trace_PS"] = None
    null_t = vg.verify_one(rec_null_t, quiet)
    expect("T10 trace_PS=None -> validity issue", bool(null_t["validity_issues"]),
           str(null_t["validity_issues"]))
    rec_null_x = _real_test_rec(); rec_null_x["X"] = None
    null_x = vg.verify_one(rec_null_x, quiet)
    expect("T10 X=None -> validity issue", bool(null_x["validity_issues"]),
           str(null_x["validity_issues"]))

    # P1-4: tampering saved ring_witness to three origins fails direct Decimal check
    # (never masked by re-searching).
    s_cx = _shell_state(0.9, [0.9, 0.3, 0.6])
    P_cx = s_cx.P(); X_cx = s_cx.basis.exchange(P_cx)
    rec_cx = dict(family="F1", label="vortex_shell_rank3", params="a=0.9",
                  record=s_cx.record(), ratio=float(X_cx / 1.0), X=float(X_cx),
                  trace_PS=float(s_cx.checks()["trace_PS"]), exceeds_CPS_raw=False,
                  ring_invariant=0.6, ring_class="genuinely_complex",
                  ring_witness=[[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]])
    hp_sum, hp_iss = vg.audit_all_complex_witnesses([rec_cx])
    expect("T10 tampered saved witness fails all-complex audit",
           hp_sum["n_failed"] == 1 and bool(hp_iss), str(hp_sum))

    # P0-1: raw scan exceedances preserved even with malformed record={} sibling
    # or empty rows + top-level raw_exceedances.
    raw_row = dict(family="F0", label="mock", params="raw",
                   ratio=core.C_PS * 1.01, cube_test=1.0, exceeds_CPS_raw=True)
    rebuilt_ok = dict(family="F0", label="mock", params="raw",
                      ratio=core.C_PS * 0.99, cube_test=-1.0,
                      scan_exceeds_CPS_raw=True, rebuilt_exceeds_CPS=False,
                      validity_issues=[], precision_issues=[])
    rs_ext = vg.extract_raw_scan_exceedances(dict(rows=[raw_row, dict(family="F1", label="bad", params="b", ratio=0.5, record={})]))
    v1, rs1, rr1, _ = vg.assemble_verdict([], [rebuilt_ok], rs_ext)
    expect("T10 raw scan exceedance preserved (rebuilt below)", len(rs1) == 1 and len(rr1) == 0,
           f"verdict={v1} raw_scan={len(rs1)} raw_rebuilt={len(rr1)}")
    expect("T10 raw scan exceedance -> CANDIDATE", v1 == "CANDIDATE_REQUIRES_VERIFICATION", v1)
    broken = dict(family="F0", label="bad", params="b", scan_exceeds_CPS_raw=False,
                  rebuilt_exceeds_CPS=False, validity_issues=["mock reconstruction failure"],
                  precision_issues=[])
    v2, rs2, rr2, _ = vg.assemble_verdict([], [rebuilt_ok, broken], rs_ext)
    expect("T10 broken row -> GATE_FAILED, scan exceedance still present",
           v2 == "GATE_FAILED" and len(rs2) == 1,
           f"verdict={v2} raw_scan={len(rs2)}")
    rs_top = vg.extract_raw_scan_exceedances(dict(rows=[], raw_exceedances=[raw_row]))
    expect("T10 empty rows + top-level raw_exceedances preserved", len(rs_top) == 1, str(rs_top))
    todo_bad, _ = vg.build_todo([raw_row, dict(family="F1", label="bad", params="b", ratio=0.5, record={})], 5)
    expect("T10 build_todo survives malformed record={}", len(todo_bad) >= 1, str(len(todo_bad)))

    # P1-1 / P1-2: unified verdict + conclusion are consistent; incomplete gate
    # coverage or rebuilt-only candidate never contradicts status.
    dummy_rec = dict(centres=[[0.0, 0.0, 0.0]], exponents=[1.0], powers=[[0, 0, 0]], occ=[1.0])
    base_rows = [
        dict(family="F1", label="v", params="p", ratio=1.0, X=1.0, I=1.0, cube_test=-1.0, trace_PS=1.0, record=dummy_rec),
        *[dict(family="F2", label="c", params=f"N={n},s=1", ratio=0.9, X=1.0, I=1.0 / 0.9, cube_test=-1.0, trace_PS=float(n), record=dummy_rec)
          for n in sorted(ms.TARGET_N)],
        *[dict(family="F3", label="le", params=f"L/R={lr}", ratio=1.09, X=1.0, I=1.0 / 1.09, cube_test=-1.0, trace_PS=8.0, record=dummy_rec)
          for lr in (2.0, 1.5, 1.2)],
    ]
    scan_mock = dict(n_states=len(base_rows), rows=base_rows)
    rep_rows = []
    for r in base_rows:
        rr = 1.093 if r["family"] == "F1" else r["ratio"]
        rep_rows.append(dict(
            family=r["family"], label=r["label"], params=r["params"],
            ratio=rr, ratio_scan=r["ratio"],
            X_analytic=1.0, X_independent=1.0, X_rel_diff=0.0,
            I_a=1.0 / rr, I_b=1.0 / rr, I_spread=0.0,
            X_saved=r["X"], saved_trace=r["trace_PS"],
            cube_test=(1.0 if r["family"] == "F1" else -1.0),
            rebuilt_exceeds_CPS=(r["family"] == "F1"),
            validity_issues=[], precision_issues=[], gate_issues=[],
        ))
    gate_cand = dict(n_scanned=len(base_rows), n_verified=len(rep_rows),
                     verdict="CANDIDATE_REQUIRES_VERIFICATION",
                     report=rep_rows, raw_exceedances_scan=[],
                     raw_exceedances_rebuilt=[dict(family="F1", label="v", params="p", ratio=1.093, cube_test=1.0)],
                     n_invalid=0, n_precision_failures=0, global_issues=[])
    vc, iss_c, rs_c, rr_c = ms.unified_verdict(scan_mock, gate_cand, check_witnesses=False)
    cc = ms.conclusion(vc, scan_mock, gate_cand, iss_c, rs_c, rr_c)
    expect("T10 rebuilt-only candidate gate -> unified CANDIDATE",
           vc == "CANDIDATE_REQUIRES_VERIFICATION" and "1 rebuilt" in cc, cc[:90])
    gate_empty_rep = dict(gate_cand, verdict="UNDECIDED", n_verified=0, report=[], raw_exceedances_rebuilt=[])
    vb, iss_b, rs_b, rr_b = ms.unified_verdict(scan_mock, gate_empty_rep, check_witnesses=False)
    cb = ms.conclusion(vb, scan_mock, gate_empty_rep, iss_b, rs_b, rr_b)
    expect("T10 empty gate report -> GATE_FAILED", vb == "GATE_FAILED" and cb.startswith("GATE_FAILED"),
           f"{vb} {iss_b}")
    scan_above_c1 = dict(n_states=1, rows=[dict(family="F1", label="v", params="p", ratio=1.0921, trace_PS=1.0)])
    c_above = ms.conclusion("UNDECIDED", scan_above_c1, dict(report=[]), [], [], [])
    expect("T10 UNDECIDED above C_1 does not claim < C_1", "above C_1" in c_above and "< C_1" not in c_above,
           c_above[:90])


def main():
    t0 = time.time()
    print("== T1 Boys =="); t1_boys()
    print("== T2 overlaps =="); t2_overlap()
    print("== T3 Coulomb integrals =="); t3_eri()
    print("== T4 exchange =="); t4_exchange()
    print("== T5 moment quadrature =="); t5_moment()
    print("== T6 Fourier route =="); t6_fourier()
    print("== T7 cube test =="); t7_cube()
    print("== T8 Lane--Emden =="); t8_emden()
    print("== T9 gauge criterion =="); t9_gauge()
    print("== T10 verification gate logic =="); t10_gate()
    npass = sum(1 for r in RESULTS if r["passed"])
    print(f"\n{npass}/{len(RESULTS)} checks passed in {time.time()-t0:.1f}s")
    core.dump_json_strict(dict(kind="selftest", n_checks=len(RESULTS), n_passed=npass,
                               all_passed=npass == len(RESULTS), checks=RESULTS),
                          "selftest_results.json")
    return 0 if npass == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
