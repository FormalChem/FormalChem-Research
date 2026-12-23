"""HERFaithfulness.Model at positive drive, in Heyrovsky time units."""

from fractions import Fraction

import numpy as np

GRID_INTERVALS = 4096
RESIDUAL_TOL = 1e-14


def solve_steady(g, beta, a=1.0, tau=1.0, eta_drive=0.10):
    """Return θ, vacancy, current, net Tafel flux and absolute vhtRHS1D residual."""
    if not all(np.isfinite(p) and p > 0 for p in (beta, a, tau, eta_drive)):
        raise ValueError("beta, a, tau and cathodic drive must be positive and finite")
    g = np.asarray(g, dtype=float)
    if not g.size or not np.isfinite(g).all():
        raise ValueError("expected finite adsorption energies")
    # At large prefactor ratios the absolute residual can lose digits even
    # when the relative error is tiny. Retry the same equations at higher precision.
    for dtype in (np.float64, np.longdouble):
        try:
            with np.errstate(over="raise", invalid="raise", divide="raise", under="raise"):
                result = _steady(g.astype(dtype, copy=False), dtype(beta), dtype(a),
                                 dtype(tau), dtype(eta_drive))
        except FloatingPointError:
            continue
        if (np.all(result["J"] > 0) and np.all(result["residual"] < RESIDUAL_TOL)
                and np.all(result["theta"] > 0) and np.all(result["vacancy"] > 0)):
            return result
    raise ArithmeticError("VHT current or steady-state residual outside tolerance")


def _steady(g, beta, a, tau, eta_drive):
    x = np.exp(0.5 * beta * g)
    w = 0.5 * beta * eta_drive
    u = np.exp(w)
    v = 1 / u
    p, q = a * u + v, a * v + u
    x2 = x * x
    if a == 1:
        y = np.ones_like(x)
    else:
        # Model.balance in scaled odds y. Choose the cancellation-free root
        # of A y² + B y - C = 0 on each side of B = 0.
        A = q + 2 * tau * x
        B = q * x2 - p
        C = p * x2 + 2 * tau * x
        root = (np.sqrt(B * B + 4 * A * C) + np.abs(B)) / 2
        y = np.where(B >= 0, C / root, root / A)
    theta = y / (x2 + y)
    vacancy = x2 / (x2 + y)  # stable even when θ rounds to one
    # Rearrange balance to evaluate y-1 and the current numerator r+s*y
    # without subtracting nearly equal forward and reverse fluxes.
    drive = 2 * np.sinh(w)
    coupling = 2 * tau * x * (y + 1) / (x2 + y)
    y_minus_one = (a - 1) * drive / (q + coupling)
    tafel = tau * (x / (x2 + y))**2 * y_minus_one * (y + 1)
    residual = np.abs((p / x * vacancy - q * x * theta)
                      + 2 * tau * ((vacancy / x)**2 - (x * theta)**2))
    numerator = drive * (2 * a * (u + v) + (a + 1) * coupling) / (q + coupling)
    J = x * numerator / (x2 + y)
    return {"theta": theta, "vacancy": vacancy, "J": J, "tafel_flux": tafel,
            "residual": residual}


def ranking_result(g_A, g_B, eps_G, beta, a=1.0, tau=1.0, eta_drive=0.10,
                   *, shared, intervals=GRID_INTERVALS):
    """Classify either nominal order. Unresolved grid intervals never certify."""
    if not np.isfinite(eps_G) or eps_G < 0 or intervals < 1:
        raise ValueError("expected a finite nonnegative radius and positive interval count")
    args = (beta, a, tau, eta_drive)
    base = solve_steady([g_A, g_B], *args)
    if a == 1:
        A, B = sorted((Fraction(str(g_A)), Fraction(str(g_B))), key=abs)
        e = Fraction(str(eps_G))
        ok = (2 * abs(B - A) * e < B**2 - A**2 if shared
              else abs(A) + e < abs(B) - e)
        return {"certified": ok, "method": "symmetric_closed"}

    A, B = (g_A, g_B) if base["J"][0] >= base["J"][1] else (g_B, g_A)
    d = np.linspace(-eps_G, eps_G, intervals + 1)
    grid = solve_steady(np.stack((A + d, B + d)), *args)
    left, right = np.log(grid["J"]) / beta
    if shared:
        i = j = (left - right).argmin()
    else:
        i, j = left.argmin(), right.argmax()
    # log_current_global gives 1 per coordinate. Each nearest grid point
    # costs at most half a mesh width, also for the shared difference.
    gap = float(left[i] - right[j])
    mesh = 2 * eps_G / intervals
    tol = 32 * np.finfo(float).eps * max(1., abs(left[i]), abs(right[j]))
    return {
        "certified": bool(gap > mesh + tol), "method": "grid_with_global_bound",
        "grid_gap_eV": gap, "remainder_eV": mesh,
        "witness_delta_eV": [float(d[i]), float(d[j])] if gap < -tol else None,
        "max_residual": float(grid["residual"].max()),
    }


def certify_pair_ranking_product(g_A, g_B, eps_G, beta, a=1.0, tau=1.0, eta_drive=0.10):
    return ranking_result(g_A, g_B, eps_G, beta, a, tau, eta_drive, shared=False)["certified"]


def certify_pair_ranking_shared(g_A, g_B, eps_G, beta, a=1.0, tau=1.0, eta_drive=0.10):
    return ranking_result(g_A, g_B, eps_G, beta, a, tau, eta_drive, shared=True)["certified"]
