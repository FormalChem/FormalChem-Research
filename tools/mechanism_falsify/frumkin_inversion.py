"""Frumkin inversion bounds from an observed maximum positive Tafel curvature.

Implements B(iii) of the Direction 2 v2 blueprint (strictly the chemlib
quasi-equilibrium ``FrumkinParams`` single-cycle model):

* Simplified closed-form cubic lower bound.  With ``m = M / f`` where
  ``M = max_E d alpha_app / dE`` and ``f = F / (R T)``, solve
  ``4 m y^3 + 4 y - 3 = 0`` for ``y in (0, 3/4)``; then
  ``Gamma_lo(m) = 4 (1 - y) <= Gamma = |g|``.
* Exact quasi-equilibrium envelope.  For ``Gamma in (1, 4)``:
  ``M_max(Gamma) = max_{theta in (1/2, 1)} (Gamma theta^2 - 1)
  theta (1 - theta) / (1 - Gamma theta (1 - theta))^3``.
  ``Gamma_min(m)`` is the unique solution of ``M_max(Gamma) = m`` (``M_max`` is
  strictly increasing on ``(1, 4)``).  The maximizing ``gamma`` in [0, 1] is an
  endpoint ``gamma = 0`` or ``gamma = 1`` (symmetry theta <-> 1 - theta).

The diagnostic decision always uses the one-sided lower confidence bound
``M_low``; the point estimate is reported alongside.
"""
from __future__ import annotations

import math

from scipy.optimize import brentq

GAMMA_MIN_SIMPLE = 1.0
GAMMA_MAX_SIMPLE = 4.0


def cubic_bound(m: float) -> float:
    """Closed-form cubic lower bound ``Gamma_lo(m) >= 1`` (monotone in m)."""
    if not math.isfinite(m) or m <= 0.0:
        return GAMMA_MIN_SIMPLE
    # 4 m y^3 + 4 y - 3 = 0; at y=0: -3 < 0, at y=0.75: 4m(27/64) + 3 - 3 > 0
    y = brentq(lambda yy: 4.0 * m * yy ** 3 + 4.0 * yy - 3.0,
               0.0, 0.75, xtol=1e-15, rtol=1e-15, maxiter=200)
    return 4.0 * (1.0 - y)


def _h(Gamma: float, theta: float) -> float:
    b = theta * (1.0 - theta)
    denom = 1.0 - Gamma * b
    if denom <= 0.0:
        return -math.inf
    return (Gamma * theta * theta - 1.0) * b / denom ** 3


def _dh_numerator(Gamma: float, theta: float) -> float:
    """Numerator of d/dtheta h(Gamma, theta) (positive denominator C^4)."""
    a = Gamma * theta * theta - 1.0
    b = theta * (1.0 - theta)
    c = 1.0 - Gamma * b
    ap = 2.0 * Gamma * theta
    bp = 1.0 - 2.0 * theta
    return (ap * b + a * bp) * c + 3.0 * Gamma * a * b * bp


def _theta_star(Gamma: float) -> float:
    """Unique maximizer of h over theta in (1/sqrt(Gamma), 1)."""
    lo = max(0.5, 1.0 / math.sqrt(Gamma))
    hi = 1.0 - 1e-12
    if lo >= hi:
        return 0.5
    eps = min(1e-12, 0.25 * (hi - lo))
    a = lo + eps
    b = hi
    fa = _dh_numerator(Gamma, a)
    fb = _dh_numerator(Gamma, b)
    if fa <= 0.0 or fb >= 0.0:
        # Robust fallback: scan for sign change and pick the largest h.
        grid = [lo + (hi - lo) * (i + 1) / 201.0 for i in range(200)]
        vals = [_dh_numerator(Gamma, t) for t in grid]
        best_t = 0.5
        best_v = _h(Gamma, 0.5)
        for t in grid:
            v = _h(Gamma, t)
            if v > best_v:
                best_v, best_t = v, t
        return best_t
    return float(brentq(lambda t: _dh_numerator(Gamma, t), a, b,
                        xtol=1e-14, rtol=1e-14, maxiter=200))


def envelope_M_max(Gamma: float) -> tuple[float, float]:
    """Return ``(M_max(Gamma), theta_star)`` for the exact QE envelope."""
    if not (1.0 < Gamma < 4.0):
        if Gamma <= 1.0:
            return 0.0, 0.5
        raise ValueError("envelope_M_max is defined for 1 < Gamma < 4")
    theta_star = _theta_star(Gamma)
    return max(0.0, _h(Gamma, theta_star)), theta_star


def gamma_min_from_m(m: float) -> float:
    """Unique ``Gamma_min(m) in [1, 4)`` solving ``M_max(Gamma) = m``."""
    if not math.isfinite(m) or m <= 0.0:
        return GAMMA_MIN_SIMPLE
    lo = 1.0 + 1e-10
    hi = 4.0 - 1e-10
    m_lo, _ = envelope_M_max(lo)
    if m <= m_lo:
        return GAMMA_MIN_SIMPLE
    m_hi, _ = envelope_M_max(hi)
    if m >= m_hi:
        return hi
    return float(brentq(lambda g: envelope_M_max(g)[0] - m, lo, hi,
                        xtol=1e-11, rtol=1e-11, maxiter=200))


def inversion_report(M_point: float, M_low: float, f_V_inv: float) -> dict:
    """Structured B(iii) inversion result for a measured maximum curvature.

    Parameters
    ----------
    M_point : float
        Point estimate of ``max_E d alpha_app / dE`` in V^-1.
    M_low : float
        One-sided 95% lower confidence bound of the same quantity, V^-1.
    f_V_inv : float
        ``F / (R T)`` in V^-1.
    """
    m_point = M_point / f_V_inv
    m_low = M_low / f_V_inv
    positive_point = M_point > 0.0
    positive_low = M_low > 0.0

    gamma_point = gamma_min_from_m(m_point) if positive_point else GAMMA_MIN_SIMPLE
    gamma_low = gamma_min_from_m(m_low) if positive_low else GAMMA_MIN_SIMPLE
    cubic_point = cubic_bound(m_point) if positive_point else GAMMA_MIN_SIMPLE
    cubic_low = cubic_bound(m_low) if positive_low else GAMMA_MIN_SIMPLE

    beyond_qe_point = bool(positive_point and gamma_point >= GAMMA_MAX_SIMPLE - 1e-6)
    beyond_qe_low = bool(positive_low and gamma_low >= GAMMA_MAX_SIMPLE - 1e-6)

    return {
        "m_point": m_point,
        "m_low": m_low,
        "gamma_min_point": gamma_point,
        "gamma_min_lower_ci": gamma_low,
        "gamma_cubic_point": cubic_point,
        "gamma_cubic_lower_ci": cubic_low,
        "M_point_V_inv": M_point,
        "M_low_V_inv": M_low,
        "f_V_inv": f_V_inv,
        "positive_curvature_point": positive_point,
        "positive_curvature_lower_ci": positive_low,
        "requires_interaction_at_least": positive_low,
        "beyond_qe_frumkin_range_point": beyond_qe_point,
        "beyond_qe_frumkin_range_lower_ci": beyond_qe_low,
        "convention": "chemlib FrumkinParams g = -Gamma, gamma in [0,1]; QE single cycle",
        "decision_rule": (
            "gamma_min_lower_ci = Gamma_min(M_low / f) with M_low the one-sided 95% "
            "lower confidence bound of max_E d alpha_app / dE; gamma_min_point uses the "
            "point estimate.  If M_low <= 0 no interaction lower bound is claimed."
        ),
    }
