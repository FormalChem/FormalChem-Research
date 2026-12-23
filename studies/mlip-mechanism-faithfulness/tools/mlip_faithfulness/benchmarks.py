"""Literature DFT energies with synthetic uniform error boxes, CPU only."""

from itertools import combinations, product
import platform

import numpy as np
import scipy

from . import drc_certifier as drc
from . import her_vht_certifier as her
from . import oer_certifier as oer

PROVENANCE = "literature_dft_with_synthetic_error_box"
EPSILONS = (0.02, 0.05, 0.10, 0.15)
MAE_LIMIT = 0.05
U = 1.23
DRIVE = 0.10
TEMPERATURE = 298.15
BETA = 1 / (8.617333262145e-5 * TEMPERATURE)
ALPHA = 0.5
EA = 1.0
TAU = 1.0
TIE_TOL = 1e-12

# Gunasooriya & Nørskov (2020), Table 2. Reorder O, OH, OOH into OH, O, OOH.
# Never use the printed descriptor, overpotential or PDS as an input.
OER = (
    ("IrO2(110)/Ir", "mp-2723", 0.09, 1.53, 3.33),
    ("Co(SbO3)2(101)/Co", "mp-21908", 1.25, 2.90, 4.25),
    ("CoSbO4(100)/Co", "mp-758123", 0.47, 2.19, 3.89),
    ("Fe(SbO3)2(001)/Fe", "mp-505009", 0.90, 2.84, 3.93),
    ("Fe(SbO3)2(110)/Fe", "mp-505009", 1.19, 3.16, 4.71),
    ("FeSbO4(101)/Fe", "mp-761281", 0.92, 2.82, 4.35),
    ("FeSbO4(111)/Fe", "mp-674490", 1.99, 3.99, 5.20),
    ("FeAg(MoO4)2(100)/Mo", "mp-1212730", 1.92, 3.51, 5.19),
    ("FeAg(MoO4)2(010)/Mo", "mp-1212730", 2.00, 3.90, 5.18),
    ("MoWO6(110)/W", "mvc-5033", -0.10, 1.68, 3.41),
    ("MoWO6(11-1)/Mo", "mvc-5033", 1.18, 3.08, 4.57),
    ("MoWO6(001)/Mo", "mvc-5033", 1.71, 3.61, 5.26),
    ("MoWO6(11-1)/W", "mvc-5693", 0.53, 2.02, 3.90),
    ("Ni(SbO3)2(100)/Ni", "mp-505271", 1.73, 2.88, 4.77),
    ("Ti(WO4)2(100)/W", "mvc-652", 1.68, 3.58, 4.84),
    ("Ti(WO4)2(110)/W", "mvc-652", 1.98, 3.59, 4.80),
    ("Ti(WO4)2(101)/W", "mvc-652", 1.37, 3.40, 4.97),
)

# J. Phys. Chem. C (2020), Table 1, footnote b, first H at a threefold fcc site.
HER = {
    "Pt": -0.22, "Ni": -0.69, "Au": 0.67, "Ag": 0.38, "Cu": 0.02,
    "Co": -0.61, "Ir": -0.06, "Pd": -0.37, "Rh": -0.25, "Al": 0.66,
}

# State zero is fixed. c and z implement stateShift and zCoeff, respectively.
C = np.eye(4)[:, 1:]
Z = (1 - ALPHA) * C + ALPHA * np.roll(C, -1, axis=0)
TERM_COEFF = (Z[:, None, :] - C).reshape(16, 3)
CORNERS = np.array(list(product((-1, 1), repeat=3)))


def _rate(n, d):
    return n / d if d else None


class _Summary:
    """Aggregate counts over group × trial, keeping zero denominators explicit."""

    def __init__(self, criterion="exact"):
        self.criterion = criterion
        self.groups = self.total = self.reversed = self.tied = self.reversed_groups = 0
        self.counts = {name: [0, 0, 0] for name in ("lipschitz", criterion, "mae")}

    def add(self, gap, mae, lip, certified):
        rev = gap < -TIE_TOL
        tie = np.abs(gap) <= TIE_TOL
        nr, nt = int(rev.sum()), int(tie.sum())
        self.groups += 1
        self.total += gap.size
        self.reversed += nr
        self.tied += nt
        self.reversed_groups += int(nr > 0)
        for name, accepted in (("lipschitz", lip), (self.criterion, certified)):
            if accepted:
                if nr or nt:
                    raise ArithmeticError(f"{name} accepted a nonpositive sampled gap")
                self.counts[name][0] += gap.size
        accepted = mae <= MAE_LIMIT
        counts = self.counts["mae"]
        counts[0] += int(accepted.sum())
        counts[1] += int((accepted & rev).sum())
        counts[2] += int((accepted & tie).sum())

    def result(self):
        stats = {
            "provenance": PROVENANCE, "groups": self.groups, "outcomes": self.total,
            "reversals": self.reversed, "ties": self.tied,
            "groups_with_reversals": self.reversed_groups,
        }
        for name, (accepted, reversed_in, tied_in) in self.counts.items():
            stats[name] = {
                "provenance": PROVENANCE,
                "accepted_groups": None if name == "mae" else accepted * self.groups // self.total,
                "accepted": accepted, "accepted_reversals": reversed_in, "accepted_ties": tied_in,
                "coverage": _rate(accepted, self.total),
                "rejection_rate": _rate(self.total - accepted, self.total),
                "reversal_detection_rate": _rate(self.reversed - reversed_in, self.reversed),
                "accepted_reversal_rate": _rate(reversed_in, accepted),
                "accepted_error_rate": _rate(reversed_in + tied_in, accepted),
            }
        return stats


def _gap(scores, winner):
    """Signed gap to the strongest competitor. Input is a scratch array."""
    winning = scores[:, winner].copy()
    scores[:, winner] = -np.inf
    return winning - scores.max(axis=1)


def _top_gap(scores):
    ranked = np.sort(scores)
    return ranked[-1] - ranked[-2]


def _log_terms_eV(g):
    # Core.logTerm0 / β - slopeX * f * η / β, with ν=n=1 and f=β.
    # The equilibrium cyclic state energies are G_j - jU, not the raw inputs.
    states = g - U * np.arange(1, 4)
    i, j = np.indices((4, 4))
    terms = EA + (Z @ states)[:, None] - C @ states - ((i - j) % 4 + ALPHA) * DRIVE
    # All inputs here are multiples of 0.01 eV with α=1/2. Restore the exact
    # decimal scores before comparing strict faces of the linear error box.
    return terms.round(3)


def _vertex_check(t, e, v, shared_ok):
    i = t.sum(axis=1).argmax()
    k = np.arange(4) != i
    delta = e * CORNERS
    columns = np.exp(-BETA * (delta @ C.T))
    rows = columns @ t.T
    # Independent Z has adverse signs fixed by monotonicity. Enumerate all
    # eight remaining G corners independently of the column endpoint formula.
    left = rows[:, [i]] * np.exp(-BETA * e)
    right = rows[:, k] * np.exp(BETA * e)
    observed = (left - right).min(axis=0)
    predicted, _ = drc.independent_margins(t, e, v, BETA)
    error = np.max(abs(predicted - observed) / (left + right).max(axis=0))
    if not error <= 1e-14:
        raise ArithmeticError("independent DRC endpoint and vertex minima disagree")
    # For fixed Ea the same δ shifts Z and G. Vertices can disprove but
    # cannot in general prove this nonlinear ranking.
    actual = rows * np.exp(BETA * (delta @ Z.T))
    gaps = np.log(actual[:, i] / actual[:, k].max(axis=1)) / BETA
    witness = int(gaps.argmin())
    if shared_ok and gaps[witness] <= TIE_TOL:
        raise ArithmeticError("shared DRC certificate fails at a vertex")
    return float(error), delta[witness].tolist() if gaps[witness] < -TIE_TOL else None


def _oer_single(g, e, trials, rng):
    pds, term, independent = _Summary(), _Summary(), _Summary()
    shared = _Summary("sufficient")
    eta = []
    mae = []
    witnesses = {}
    max_vertex_error = 0.
    max_derivative_error = 0.
    v = np.array([0., e, e, e])
    for row, energies in enumerate(g):
        delta = rng.uniform(-e, e, (trials, 3))
        dz = rng.uniform(-e, e, (trials, 4))
        mae_g = abs(delta).mean(axis=1)
        mae.append(mae_g)
        nominal = oer.steps(energies, U)
        sampled = oer.steps(energies + delta, U)
        eta.append(sampled.max(axis=1) - U)
        pds.add(_gap(sampled, nominal.argmax()), mae_g, _top_gap(nominal) > 4 * e + TIE_TOL,
                oer.certify_pds(energies, U, e))

        logs = _log_terms_eV(energies)
        scores = logs.ravel()
        term.add(_gap(scores + delta @ TERM_COEFF.T, scores.argmax()), mae_g,
                 _top_gap(scores) > 4 * e + TIE_TOL,
                 drc.certify_linear_winner(scores, TERM_COEFF, e))

        t = np.exp(BETA * logs)
        rows = t.sum(axis=1)
        i = rows.argmax()
        lip = _top_gap(np.log(rows) / BETA) > 4 * e + TIE_TOL
        shifted = np.log(np.exp(-BETA * (delta @ C.T)) @ t.T) / BETA
        mae_zg = (abs(dz).sum(axis=1) + abs(delta).sum(axis=1)) / 7
        independent.add(_gap(shifted + dz, i), mae_zg, lip,
                        drc.certify_drc_independent(t, e, v, BETA))
        shared_ok = drc.certify_drc_shared_G(t, Z, e, BETA)
        shared.add(_gap(shifted + delta @ Z.T, i), mae_g, lip, shared_ok)
        err, witness = _vertex_check(t, e, v, shared_ok)
        max_vertex_error = max(max_vertex_error, err)
        if witness is not None:
            witnesses[OER[row][0]] = witness

        # Central difference of log flux with respect to -β Ea_i. Fixed drive
        # cancels the numerator. Ratios avoid subtracting large absolute logs.
        h = 1e-5
        shares = rows / rows.sum()
        derivative = (np.log1p(np.expm1(h) * shares)
                      - np.log1p(np.expm1(-h) * shares)) / (2 * h)
        max_derivative_error = max(max_derivative_error, float(abs(derivative - shares).max()))

    results = {"oer_pds": pds.result(), "oer_dominant_term": term.result(),
               "drc_independent": independent.result(), "drc_shared_G": shared.result()}
    results["drc_independent"].update(
        vertices_per_group=len(CORNERS), max_normalized_vertex_error=max_vertex_error,
        max_central_difference_error=max_derivative_error, difference_step=h,
    )
    results["drc_shared_G"].update(
        vertices_per_group=len(CORNERS), reversal_witnesses_eV=witnesses,
        unresolved=len(g) - results["drc_shared_G"]["sufficient"]["accepted_groups"] - len(witnesses),
    )
    return results, np.array(eta), np.array(mae)


def _oer_pairs(g, e, trials, rng, eta_product, mae_product):
    base = oer.eta(g, U)
    delta = rng.uniform(-e, e, (trials, 3))
    eta_shared = np.array([oer.eta(row + delta, U) for row in g])
    mae_shared = abs(delta).mean(axis=1)
    results = {}
    for shared, label in ((False, "product"), (True, "shared")):
        summary = _Summary()
        failures = contacts = excluded = 0
        values = eta_shared if shared else eta_product
        for i, j in combinations(range(len(g)), 2):
            if abs(base[i] - base[j]) <= TIE_TOL:
                excluded += 1
                continue
            if base[i] > base[j]:
                i, j = j, i
            bound = oer.ranking_gap(g[i], g[j], U, e, shared=shared)
            if bound is None:
                failures += 1
            elif abs(bound) <= oer.LP_TOL:
                contacts += 1
            mae = mae_shared if shared else (mae_product[i] + mae_product[j]) / 2
            summary.add(values[j] - values[i], mae, base[j] - base[i] > 4 * e + TIE_TOL,
                        bound is not None and bound > oer.LP_TOL)
        results["oer_" + label] = dict(summary.result(), excluded_nominal_ties=excluded,
                                       lp_failures=failures, contacts_within_lp_tolerance=contacts)
    return results


def _her_pairs(g, e, trials, rng):
    results = {}
    max_residual = 0.
    for shared, label in ((False, "product"), (True, "shared")):
        delta = rng.uniform(-e, e, (1 if shared else len(g), trials))
        for a in (1, 2):
            args = (BETA, a, TAU, DRIVE)
            base = her.solve_steady(g, *args)
            ref = np.log(base["J"]) / BETA
            max_residual = max(max_residual, float(base["residual"].max()))
            values = []
            for idx, energy in enumerate(g):
                sampled = her.solve_steady(energy + delta[0 if shared else idx], *args)
                max_residual = max(max_residual, float(sampled["residual"].max()))
                values.append(np.log(sampled["J"]) / BETA)
            summary = _Summary()
            witnesses = {}
            unresolved = 0
            for i, j in combinations(range(len(g)), 2):
                if ref[i] < ref[j]:
                    i, j = j, i
                check = her.ranking_result(g[i], g[j], e, *args, shared=shared)
                if a == 1:
                    lip = abs(g[j]) - abs(g[i]) > 2 * e + TIE_TOL
                else:
                    lip = ref[i] - ref[j] > 2 * e + TIE_TOL
                    max_residual = max(max_residual, check["max_residual"])
                    if check["witness_delta_eV"] is not None:
                        metals = list(HER)
                        witnesses[f"{metals[i]}>{metals[j]}"] = check["witness_delta_eV"]
                    elif not check["certified"]:
                        unresolved += 1
                mae = abs(delta[0]) if shared else (abs(delta[i]) + abs(delta[j])) / 2
                summary.add(values[i] - values[j], mae, lip, check["certified"])
            task = summary.result()
            task.update(a=a, method=check["method"])
            if a == 2:
                task.update(reversal_witnesses_eV=witnesses, unresolved=unresolved,
                            grid_intervals=her.GRID_INTERVALS, remainder_eV=check["remainder_eV"])
            results[f"her_a{a}_{label}"] = task
    return results, max_residual


def benchmark(trials, seed):
    if trials < 1:
        raise ValueError("trials must be positive")
    rng = np.random.Generator(np.random.PCG64(seed))
    g = np.array([row[2:] for row in OER])
    h = np.array(list(HER.values()))
    asymmetric = her.solve_steady(h, BETA, 2, TAU, DRIVE)
    fraction = asymmetric["tafel_flux"] / asymmetric["J"]
    counterexamples = oer.verify_mae_counterexamples()
    if not counterexamples["passed"]:
        raise ArithmeticError("KineticsCounterexamples mismatch")
    results = []
    for e in EPSILONS:
        tasks, values, mae = _oer_single(g, e, trials, rng)
        tasks.update(_oer_pairs(g, e, trials, rng, values, mae))
        her_tasks, residual = _her_pairs(h, e, trials, rng)
        tasks.update(her_tasks)
        results.append({"provenance": PROVENANCE, "epsilon_eV": e, "tasks": tasks,
                        "max_abs_vht_rhs": residual})
    return {
        "provenance": PROVENANCE,
        "runtime": {"python": platform.python_version(), "numpy": np.__version__,
                    "scipy": scipy.__version__, "rng": "numpy.PCG64", "seed": seed,
                    "trials_per_group_per_epsilon": trials},
        "sources": {
            "oer": {
                "provenance": PROVENANCE, "doi": "10.1021/acsenergylett.0c02030",
                "reference": "Gunasooriya & Nørskov, ACS Energy Lett. (2020), Table 2",
                "columns": ["surface/site", "material_id", "G_OH_eV", "G_O_eV", "G_OOH_eV"],
                "rows": OER, "recomputed_eta_V": oer.eta(g, U).round(2).tolist(),
            },
            "her": {
                "provenance": PROVENANCE, "doi": "10.1021/acs.jpcc.0c05243",
                "reference": "J. Phys. Chem. C (2020), Table 1, footnote b",
                "site": "fcc(111), threefold fcc, first adsorbed H", "G_H_eV": HER,
            },
        },
        "model": {
            "provenance": PROVENANCE, "temperature_K": TEMPERATURE, "beta_per_eV": BETA,
            "U_V": U, "drive_V": DRIVE, "Ea_eV": EA, "alpha": ALPHA, "nu": 1, "n": 1,
            "f_per_V": BETA, "tau": TAU, "a": [1, 2],
            "nominal_a2_tafel_flux_over_J_range": [float(fraction.min()), float(fraction.max())],
            "drc_states": ["0", "G_OH-U", "G_O-2U", "G_OOH-3U"],
            "drc_independent_errors": ["Z0", "Z1", "Z2", "Z3", "G1", "G2", "G3"],
            "drc_shared_G_z_coeffs": Z.tolist(),
        },
        "protocol": {
            "provenance": PROVENANCE, "box": "iid uniform [-epsilon,epsilon] per free coordinate",
            "product": "independent draws per material reused across pairs",
            "shared": "one offset vector per trial applied to all materials",
            "mae_threshold_eV": MAE_LIMIT, "mae": "mean absolute sampled free-coordinate error",
            "rates": "fractions over group-trial outcomes, null for zero denominator",
            "accepted_error_rate": "(accepted reversals + accepted ties) / accepted",
            "accepted_reversal_rate": "accepted strict reversals / accepted",
            "reversal_detection_rate": "rejected strict reversals / strict reversals",
            "lipschitz_gap_thresholds": {"oer_and_drc": "4 epsilon (log terms or row sums divided by beta for kinetics)",
                                         "her_a1": "2 epsilon on |g|", "her_a2": "2 epsilon on log(J)/beta"},
            "tie_tolerance_eV": TIE_TOL, "highs_tolerance": oer.LP_TOL,
            "vertex_normalization": "max over corners of sum of two adverse row values",
            "vht_residual_limit": her.RESIDUAL_TOL,
        },
        "B5": {"provenance": PROVENANCE, "source": "KineticsCounterexamples.lean", **counterexamples},
        "results": results,
    }
