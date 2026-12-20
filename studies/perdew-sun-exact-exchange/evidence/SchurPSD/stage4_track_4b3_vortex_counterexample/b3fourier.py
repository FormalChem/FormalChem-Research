"""Independent Fourier-space quadrature for the exchange energy ``X(gamma)``.

This route never uses a Boys function, never builds a four-index ERI tensor and
never evaluates ``erf``: it integrates the momentum-space representation

    1/|x-y| = (1/(2 pi^2)) int d^3k e^{i k.(x-y)} / k^2 ,
    X(gamma) = (1/2) int int |gamma|^2/|x-y|
             = (1/(4 pi^2)) int d^3k W(k)/k^2 ,
    W(k) = sum_{pqrs} P_pq conj(P_rs) F_pr(k) F_qs(-k)
         = tr( U(k) P conj(U(k)) P^dag ),      U_ab(k) = int g_a g_b e^{-i k.x} dx

directly on a spherical k-grid.  The product transform is evaluated from the
Hermite (polynomial-power) coefficients of the product Gaussian,

    F_ab(k) = K_ab e^{-i k.P_ab} prod_axis sum_t E^{ab}_{axis,t} J_t(p_ab, k_axis),
    J_t(p, k) = int u^t e^{-p u^2 - i k u} du
              = sqrt(pi/p) (-i/(2 sqrt p))^t H_t(k/(2 sqrt p)) e^{-k^2/(4p)},

with ``H_t`` the Hermite polynomials.  Because ``d^3k = k^2 dk dOmega`` the
integrand is ``W(k)`` itself with radial measure ``dk``; no k^-2 singularity
survives.

Self-tests (in :mod:`selftest`) check ``J_t`` against direct quadrature, the
whole route against the closed-form single-Gaussian exchange, and then the
route against the analytic Cartesian-Gaussian ERIs of :mod:`b3core`.
"""
from __future__ import annotations

import math

import numpy as np

from b3core import PI, CGBasis, boys

# Hermite polynomials H_0..H_6 (probabilists' or physicists'?  physicists',
# H_2 = 4x^2-2), needed up to t = 4 for s/p/d products.
def _hermite(t: int, x):
    if t == 0:
        return np.ones_like(x)
    hm1 = np.ones_like(x)
    h = 2.0 * x
    if t == 1:
        return h
    for n in range(1, t):
        h, hm1 = 2.0 * x * h - 2.0 * n * hm1, h
    return h


def jt_moments(p, k, tmax: int = 4):
    """``J_t(p, k) = int u^t exp(-p u^2 - i k u) du`` for t = 0..tmax.

    ``p`` broadcasts against ``k``; returns an array of shape ``(tmax+1, ...)``.
    """
    p = np.asarray(p, dtype=float)
    k = np.asarray(k, dtype=float)
    x = k / (2.0 * np.sqrt(p))
    g = np.sqrt(PI / p) * np.exp(-k * k / (4.0 * p))
    out = np.empty((tmax + 1,) + np.broadcast(p, k).shape, dtype=complex)
    for t in range(tmax + 1):
        out[t] = (-1j / (2.0 * np.sqrt(p))) ** t * _hermite(t, x) * g
    return out


def product_transform(basis: CGBasis, kpts) -> np.ndarray:
    """``U_ab(k)`` for all unordered product pairs, shape ``(nk, npair)`` complex."""
    pr = basis.pairs()
    p = pr["p"]
    Pcen = pr["P"]
    K = pr["K"]
    E = pr["E"]
    kpts = np.atleast_2d(np.asarray(kpts, dtype=float))
    nk = kpts.shape[0]
    out = np.ones((nk, p.size), dtype=complex)
    # phase
    phase = np.exp(-1j * (kpts @ Pcen.T))
    out = out * phase * K[None, :]
    tp = basis.tp
    for ax in range(3):
        kax = kpts[:, ax]
        J = jt_moments(p[None, :], kax[:, None], tmax=tp - 1)   # (tp, nk, npair)
        poly = np.zeros((nk, p.size), dtype=complex)
        for t in range(tp):
            Et = E[ax, t]
            if not np.any(Et):
                continue
            poly += J[t] * Et[None, :]
        out = out * poly
    return out


def fourier_exchange(basis: CGBasis, P, order=(28, 26, 52), k_max: float = 7.0,
                     power: float = 1.0, return_w: bool = False):
    """``X = (1/2) int int |gamma|^2/|x-y|`` by spherical k-quadrature.

    ``order = (n_r, n_theta, n_phi)``; ``k = k_max u^power`` on ``u`` in (0,1]
    with Gauss--Legendre nodes, tensor Gauss--Legendre in ``cos theta`` and
    uniform in ``phi``.
    """
    n_r, n_theta, n_phi = order
    xu, wu = np.polynomial.legendre.leggauss(n_r)
    u = 0.5 * (xu + 1.0)
    wu = 0.5 * wu
    kk = k_max * u ** power
    wk = wu * k_max * power * u ** (power - 1.0)
    xt, wt = np.polynomial.legendre.leggauss(n_theta)
    phis = 2.0 * PI * (np.arange(n_phi) + 0.23) / n_phi
    wphi = 2.0 * PI / n_phi
    ring = np.sqrt(1.0 - xt * xt)
    dirs = np.stack(np.broadcast_arrays(ring[:, None] * np.cos(phis),
                                        ring[:, None] * np.sin(phis),
                                        np.full_like(ring[:, None] * np.cos(phis), xt[:, None])),
                    axis=-1).reshape(-1, 3)                        # (n_theta*n_phi, 3)
    wdir = (np.repeat(wt, n_phi) * wphi)                           # int dOmega
    kpts = (kk[:, None, None] * dirs[None, :, :]).reshape(-1, 3)
    wts = (wk[:, None] * wdir[None, :]).reshape(-1)
    # NOTE: d^3k = k^2 dk dOmega and the integrand carries 1/k^2, so the radial
    # measure is dk (already in wk) and the angular measure is dOmega.
    n = basis.n
    Pc = np.asarray(P, dtype=complex)
    PcH = Pc.conj().T
    key = basis.pairs()["key"].reshape(-1)
    # chunk over k-points so the (chunk, n, n) transform never exceeds ~0.5 GB
    nk = kpts.shape[0]
    chunk = max(1, min(nk, int(2_000_000 // max(1, n * n))))
    acc = 0.0
    for k0 in range(0, nk, chunk):
        k1 = min(nk, k0 + chunk)
        U = product_transform(basis, kpts[k0:k1])                  # (m, npair)
        Umat = U[:, key].reshape(-1, n, n)
        # W(k) = sum_{pqrs} P_pq conj(P_rs) conj(U_pr) U_qs = tr(conj(U) P U P^dagger)
        M = np.einsum("pq,kqs->kps", Pc, Umat)
        M = np.einsum("kps,sr->kpr", M, PcH)
        W = np.einsum("kpr,kpr->k", np.conj(Umat), M)
        acc += float(np.real(np.sum(wts[k0:k1] * W)))
    X = acc / (4.0 * PI * PI)
    return X


def fourier_exchange_convergence(basis: CGBasis, P, orders, k_max: float = 7.0):
    vals = [fourier_exchange(basis, P, order=o, k_max=k_max) for o in orders]
    return vals


def fourier_exchange_axial(basis: CGBasis, P, axis: int, order=(120, 90),
                           k_max: float = 24.0, power: float = 1.0) -> float:
    """Fourier-space exchange for a density that is axisymmetric about ``axis``.

    For a coaxial chain of transverse-trivial Cartesian Gaussians (s, p along the
    axis, d along the axis) the momentum-space weight ``W(k)`` is independent of
    the azimuthal angle about ``axis``, so the azimuthal integral is exactly
    ``2 pi`` and the quadrature collapses to a 2D ``(k, theta)`` grid.  Removing
    the wasted azimuthal dimension lets the radial and polar orders be pushed far
    higher at the same cost, which is what the extended chains need to converge
    to the analytic ERI below ``1e-5``.

    ``order = (n_k, n_theta)``; ``k = k_max u^power`` with Gauss--Legendre nodes
    in ``u`` on (0, 1], Gauss--Legendre in ``cos theta``.
    """
    n_k, n_theta = order
    xu, wu = np.polynomial.legendre.leggauss(n_k)
    u = 0.5 * (xu + 1.0)
    wu = 0.5 * wu
    kk = k_max * u ** power
    wk = wu * k_max * power * u ** (power - 1.0)
    xt, wt = np.polynomial.legendre.leggauss(n_theta)        # cos theta
    sint = np.sqrt(1.0 - xt * xt)
    o0 = next(i for i in range(3) if i != axis)              # a transverse axis
    K = kk[:, None]
    comp_axis = (K * xt[None, :]).ravel()                    # k cos theta along axis
    comp_perp = (K * sint[None, :]).ravel()                  # k sin theta in-plane
    kpts = np.zeros((comp_axis.size, 3))
    kpts[:, axis] = comp_axis
    kpts[:, o0] = comp_perp
    wts = (wk[:, None] * (wt[None, :] * 2.0 * PI)).ravel()    # dk * (2 pi sin theta dtheta)
    n = basis.n
    Pc = np.asarray(P, dtype=complex)
    PcH = Pc.conj().T
    key = basis.pairs()["key"].reshape(-1)
    nk = kpts.shape[0]
    chunk = max(1, min(nk, int(2_000_000 // max(1, n * n))))
    acc = 0.0
    for k0 in range(0, nk, chunk):
        k1 = min(nk, k0 + chunk)
        U = product_transform(basis, kpts[k0:k1])
        Umat = U[:, key].reshape(-1, n, n)
        M = np.einsum("pq,kqs->kps", Pc, Umat)
        M = np.einsum("kps,sr->kpr", M, PcH)
        W = np.einsum("kpr,kpr->k", np.conj(Umat), M)
        acc += float(np.real(np.sum(wts[k0:k1] * W)))
    return acc / (4.0 * PI * PI)
