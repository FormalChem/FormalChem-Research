"""Scalar hypotheses of SaddlePersistence.lean on a fixed local slice."""

from fractions import Fraction


def _bounds(*values):
    bounds = tuple(Fraction(str(x)) for x in values)
    if min(bounds) < 0:
        raise ValueError("error bounds, Lipschitz constants and radii must be nonnegative")
    return bounds


def certify_saddle(gamma, L_H, eps_F, eps_H, R):
    """Check first_order_saddle at r = 2F/γ, assuming LocalBounds and index-one SplitGap."""
    gamma, L_H, eps_F, eps_H, R = _bounds(gamma, L_H, eps_F, eps_H, R)
    if not gamma:
        raise ValueError("gamma must be positive")
    radius = 2 * eps_F / gamma
    hessian_error = eps_H + L_H * radius
    if radius > R:
        reason = "radius_exceeds_domain"
    elif hessian_error > gamma / 2:
        reason = "half_gap_budget_exceeded"
    else:
        reason = "certified"
    ok = reason == "certified"
    return {
        "certified": ok,
        "displacement_bound": float(radius) if ok else None,
        "min_eigenvalue_gap": float(gamma - hessian_error) if ok else None,
        "reason": reason,
    }


def certify_barrier_error(eps_E, L_g, eps_F, gamma_ts, gamma_react):
    """A3 assumes EnergyBounds and two continuations satisfying the half-gap budgets."""
    D, G, F, ts, react = _bounds(eps_E, L_g, eps_F, gamma_ts, gamma_react)
    if not ts or not react:
        raise ValueError("both reference gaps must be positive")
    return float(2 * D + 2 * G * F**2 * (ts**-2 + react**-2))
