"""Four-step OER and strict pairwise overpotential rankings."""

from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

COEFF = np.array([[1, 0, 0], [-1, 1, 0], [0, -1, 1], [0, 0, -1]])
LP_TOL = 1e-9


def steps(G, U):
    """OERFaithfulness.steps, vectorized over leading axes."""
    G = np.asarray(G)
    if G.shape[-1:] != (3,) or not np.isfinite(G).all() or not np.isfinite(U):
        raise ValueError("expected finite OH, O, OOH energies and U")
    return G @ COEFF.T + np.array([0, 0, 0, 4 * U])


def eta(G, U):
    return steps(G, U).max(axis=-1) - U


def certify_pds(G, U, eps_G):
    """Compare the isotropic radius with the strict unique_iff margin in decimal input units."""
    oh, o, ooh = map(lambda x: Fraction(str(x)), G)
    e = Fraction(str(eps_G))
    if e < 0:
        raise ValueError("negative radius")
    scores = (oh, o - oh, ooh - o, 4 * Fraction(str(U)) - ooh)
    i = max(range(4), key=scores.__getitem__)
    distances = np.abs(COEFF[i] - COEFF).sum(axis=1)
    margin = min((scores[i] - scores[j]) / int(distances[j]) for j in range(4) if i != j)
    return e < margin


def _min_epigraph(scores, coeffs, e):
    # min h subject to score_j + a_j · δ ≤ h. The epigraph itself is unbounded below
    # as a variable, even when some individual step energies are negative.
    result = linprog(
        [0, 0, 0, 1], A_ub=np.column_stack((coeffs, -np.ones(4))), b_ub=-scores,
        bounds=[(-e, e)] * 3 + [(None, None)], method="highs",
        options={"primal_feasibility_tolerance": LP_TOL, "dual_feasibility_tolerance": LP_TOL},
    )
    if not result.success or not np.isfinite(result.fun):
        return None
    # A convex combination of the planes gives a lower bound over the whole box.
    # A feasible primal value alone would be an upper bound, unsafe near contact.
    weights = np.maximum(-result.ineqlin.marginals, 0)
    if not np.isfinite(weights).all() or weights.sum() == 0:
        return None
    weights /= weights.sum()
    lower = weights @ scores - e * np.abs(weights @ coeffs).sum()
    if abs(lower - result.fun) > LP_TOL:
        return None
    return float(min(lower, result.fun))


def ranking_gap(G_A, G_B, U, eps_G, *, shared):
    """Worst signed gap for the nominal ordering. None denotes an LP failure."""
    if not np.isfinite(eps_G) or eps_G < 0:
        raise ValueError("expected a finite nonnegative radius")
    a, b = sorted((steps(G_A, U), steps(G_B, U)), key=np.max)
    if b.max() - a.max() <= LP_TOL:
        return 0.0
    if not shared:
        lower = _min_epigraph(b, COEFF, eps_G)
        upper = np.max(a + eps_G * np.abs(COEFF).sum(axis=1))
        return None if lower is None else float(lower - upper)
    # min_δ(max_j b_j(δ) - max_i a_i(δ)) = min_i min_δ max_j (b_j(δ) - a_i(δ)).
    bounds = [_min_epigraph(b - s, COEFF - c, eps_G) for s, c in zip(a, COEFF)]
    return None if None in bounds else min(bounds)


def certify_pair_ranking_product(G_A, G_B, U, eps_G):
    gap = ranking_gap(G_A, G_B, U, eps_G, shared=False)
    return gap is not None and gap > LP_TOL


def certify_pair_ranking_shared(G_A, G_B, U, eps_G):
    gap = ranking_gap(G_A, G_B, U, eps_G, shared=True)
    return gap is not None and gap > LP_TOL


def verify_mae_counterexamples():
    """Evaluate KineticsCounterexamples.lean in integer hundredths of an eV."""
    G = np.array([[86, 246, 406], [86, 249, 406]])
    common = np.full((2, 3), -2)
    errors = {
        "nominal": np.zeros_like(G),
        "common": common,
        "mixed": np.array([common[0], [2, -2, -2]]),
        "smaller": np.array([[-1, 1, -1], [1, -1, 1]]),
    }
    cases = {}
    for name, delta in errors.items():
        values = eta(G + delta, 123)
        cases[name] = {
            "delta_eV": (delta / 100).tolist(), "mae_eV": int(abs(delta).sum()) / 600,
            "eta_eV": (values / 100).tolist(), "reversed": bool(values[0] > values[1]),
        }
    expected = {"nominal": (0, [0.37, 0.40]), "common": (0.02, [0.37, 0.40]),
                "mixed": (0.02, [0.37, 0.36]), "smaller": (0.01, [0.39, 0.38])}
    passed = all((cases[k]["mae_eV"], cases[k]["eta_eV"]) == v for k, v in expected.items())
    return {"G_eV": (G / 100).tolist(), "U_V": 1.23, "cases": cases, "passed": passed}
