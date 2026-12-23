"""B1 criteria for a strict nominal winner at fixed positive drive."""

from fractions import Fraction

import numpy as np


def _array(values, ndim):
    x = np.asarray(values, dtype=float)
    if x.ndim != ndim or not x.size or not np.isfinite(x).all():
        raise ValueError(f"expected a nonempty finite array of rank {ndim}")
    return x


def _box(bounds, n):
    v = np.asarray(bounds, dtype=float)
    if v.ndim == 0:
        v = np.full(n, v)
    if v.shape != (n,) or not np.isfinite(v).all() or np.any(v < 0):
        raise ValueError(f"expected {n} finite nonnegative radii or one scalar")
    return v


def certify_linear_winner(scores, coeffs, eps):
    """LinearRanking.robust_winner_iff with each row evaluated at the same δ."""
    scores = _array(scores, 1)
    coeffs = _array(coeffs, 2)
    if coeffs.shape[0] != len(scores):
        raise ValueError("one coefficient row per score required")
    i = scores.argmax()
    bounds = _box(eps, coeffs.shape[1])
    # Keep a strict open face even when decimal differences such as 0.3 - 0.2
    # have no exact binary representation.
    e = [Fraction(str(x)) for x in bounds]
    winner = [Fraction(str(x)) for x in coeffs[i]]
    top = Fraction(str(scores[i]))
    for j, row in enumerate(coeffs):
        if j != i:
            radius = sum(abs(a - Fraction(str(b))) * r for a, b, r in zip(winner, row, e))
            if top - Fraction(str(scores[j])) <= radius:
                return False
    return True


def _terms(t_matrix, beta):
    t = _array(t_matrix, 2)
    if t.shape[0] != t.shape[1] or np.any(t <= 0):
        raise ValueError("expected a positive square term table")
    if not np.isfinite(beta) or beta <= 0:
        raise ValueError("beta must be positive and finite")
    return t


def _endpoints(left, right, beta_v):
    """Sum per-column minima, retaining a scale for numerical sign checks."""
    d = left - right
    weight = np.exp(np.where(d < 0, beta_v, -beta_v))
    return (d * weight).sum(axis=1), ((left + right) * weight).sum(axis=1)


def independent_margins(t_matrix, u_bounds, v_bounds, beta):
    """B1(ii) worst row differences and their scales, excluding the winning row."""
    t = _terms(t_matrix, beta)
    u = _box(u_bounds, len(t))
    v = _box(v_bounds, len(t))
    with np.errstate(over="raise", invalid="raise", under="raise"):
        i = t.sum(axis=1).argmax()
        k = np.arange(len(t)) != i
        return _endpoints(t[i] * np.exp(-beta * u[i]),
                          t[k] * np.exp(beta * u[k, None]), beta * v)


def _strict(margins, scales):
    return bool(np.all(margins > 16 * np.finfo(float).eps * scales))


def certify_drc_independent(t_matrix, u_bounds, v_bounds, beta):
    """PhysicalDRC.independent_iff for independent transition and state shifts."""
    return _strict(*independent_margins(t_matrix, u_bounds, v_bounds, beta))


def certify_drc_shared_G(t_matrix, z_coeffs, eps_G, beta):
    """B1(iii) sufficient bound with G₀ fixed, δG₁…δGₘ₋₁ free and δZ = z δG."""
    t = _terms(t_matrix, beta)
    z = _array(z_coeffs, 2)
    if z.shape != (len(t), len(t) - 1):
        raise ValueError("expected one row per transition and one column per free state")
    eps = _box(eps_G, z.shape[1])
    with np.errstate(over="raise", invalid="raise", under="raise"):
        i = t.sum(axis=1).argmax()
        k = np.arange(len(t)) != i
        radius = np.abs(z[i] - z[k]) @ eps
        return _strict(*_endpoints(t[i] * np.exp(-beta * radius[:, None]),
                                   t[k], beta * np.r_[0., eps]))
