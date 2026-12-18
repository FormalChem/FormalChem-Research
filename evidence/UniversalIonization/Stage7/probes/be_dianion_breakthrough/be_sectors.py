"""Exterior sector estimates, escape coefficients, and pair-operator bounds."""
from fractions import Fraction as F
from math import comb, sqrt
from pathlib import Path
import json

from low_z import gamma
from radial import enclose, occupied
from slater import energy

ROOT = Path(__file__).resolve().parent
PI_UPPER = F(355, 113)
PI_LOWER = F(333, 106)
CORE_LOWER = [F(0), F(-8), F("-13.655794"), F("-14.435")]
EXACT_BE_TRIAL = energy(4,F("3.7"),F("0.96"),F(1))
THOMSON = (0, 0, F(1, 2), sqrt(3), 3*sqrt(6)/2,
           1/2 + sqrt(3) + 3*sqrt(2), 3/2 + 6*sqrt(2))
EXACT_COEFFICIENTS = ["12*sqrt(2)-21", "2*sqrt(3)+6*sqrt(2)-14",
                      "3*sqrt(6)-8", "2*sqrt(3)-3", "1", "1", "0"]


def compare_unweighted(k, r1, r2, scale=F(0), tangent=F(1), threshold_upper=F("-14.665")):
    cost = PI_UPPER**2 / (8 * (r2 - r1)**2)
    screening = (k, r2, cost, scale, tangent)
    m = 6 - k
    levels = [enclose(4, None, ell, fill=3, start=r1, screening=screening)
              for ell in range(3)]
    # All higher angular momenta are bounded below by the ell=2 ground floor.
    assert m <= 6
    lower, fill = occupied(levels, m)
    if scale:
        lower -= tangent**2 / (2 * scale)
    result = lower - k * cost + CORE_LOWER[k] - threshold_upper
    return {"k": k, "r1": str(r1), "r2": str(r2), "lower": float(result),
            "lower_exact": str(result), "outer_lower": str(lower), "threshold_upper": str(threshold_upper),
            "status": "passed" if result > 0 else "failed",
            "enclosures": levels, "fill": [[str(e), ell, j] for e, ell, j in fill]}


def angular_hinge_lower(k, r2):
    """Uniform additive lower bound on the hinge-weight part for bounded core."""
    m = 6 - k
    if m == 1:
        gamma_m, upper_minorant = 0, F(0)
    else:
        gamma_m = gamma(m)
        certificates = json.loads((ROOT / "geometry.json").read_text())
        upper_minorant = sum(F(value, certificates[str(m)]["denominator"])
                             for _, _, value in certificates[str(m)]["coefficients"])
    slope = gamma_m + k - 4
    assert slope > 0
    return -(3*k*m + 4*comb(m, 2)*upper_minorant) * r2 - F(m, 2)


def simple_unweighted(k, r1, r2):
    """Keeps each outer pair through 1/d >= 1/(2 max(r_i,r_j))."""
    r1, r2 = F(r1), F(r2)
    m = 6 - k
    ims = 6 * PI_UPPER**2 / (8 * (r2-r1)**2)
    effective_charge = 4 - k * r1 / (r1 + r2)
    lower = (CORE_LOWER[k] - EXACT_BE_TRIAL - ims
             - sum(max(0, effective_charge-F(rank, 2)) / r1 for rank in range(m)))
    return lower


def overlap_witness(k, r2):
    """Upper bound on relaxed k=4,5 worst-case screened exterior form per beta."""
    m = 6-k
    r2 = F(r2)
    # Dirichlet sine in [r2/2,r2], spin-opposite s waves if m=2.
    nuclear_and_cross = m * (F(-4, 1) + F(k, 2)) / r2
    repulsion = 2 * comb(m, 2) / r2
    kinetic = m * 2 * PI_UPPER**2 / r2**2
    ims = m * PI_LOWER**2 / (2 * r2**2)
    return kinetic + repulsion + nuclear_and_cross - ims


def confined_lower(k, r1, r2, split=F(1, 2)):
    # Pauli hydrogenic ground sum for k=4,5,6 is -16-2*(k-2).
    independent = -16 - 2*(k-2)
    return (independent/split + k*(1-split)*PI_LOWER**2/(2*r2**2)
            + F(comb(k, 2), 2)/r2 - k*PI_UPPER**2/(8*(r2-r1)**2))


def temple(eta):
    # With two hydrogenic 1s orbitals of exponent 4: <V>=5/2, Var(V)=53/12.
    shift = F(5, 2)*eta
    return shift - F(53, 12)*eta**2/(6-shift)


def hall_post(eta):
    # For three pair copies of H_{2,4}(5 eta). Temple only while the mean < -10.
    gain = temple(5*eta) if 5*eta < F(12, 5) else None
    return 3*(-16+gain) if gain is not None else None


def inner_weight_probe(r1, r2, beta):
    """w=epsilon*r^2+hinge in the same relaxed IMS decomposition."""
    rows = []
    for epsilon in map(F, ("0.01", "0.1")):
        m, k = 3, 3
        # Extra IMS is only in the overlap. Use the worst overlap radius.
        extra_ims = 6 * r2**2 * PI_UPPER**2 / (8 * (r2-r1)**2)
        # Inner attraction plus second derivative, and k cross terms r_j-R2.
        extra_loss = 4*k*r2 + k*r2*m + 3 + extra_ims
        k3 = simple_unweighted(k,r1,r2)+(angular_hinge_lower(k,r2)-epsilon*extra_loss)/beta
        exteriors = {}
        for k in (4,5):
            m = 6-k
            # Upper bound for the relaxed exterior using the same radial sine packet.
            # Drop its negative terms and let the inner numerator be epsilon*r2^2.
            bump = m*(r2**2*2*PI_UPPER**2/(r2-r1)**2+2*k*r2) + 4*comb(m,2)*r2
            upper = overlap_witness(k,r2) + epsilon*bump/beta
            exteriors[k] = {"upper": str(upper), "upper_float": float(upper),
                            "status": "failed" if upper < 0 else "unknown"}
        rows.append({"epsilon": str(epsilon), "k3_lower": str(k3), "k3_lower_float": float(k3),
                     "k3_status": "passed" if k3 > 0 else "failed",
                     "k4_k5_relaxed": exteriors, "k6_status": "not_run"})
    return rows


def main():
    result = {"phase0_comparison": [], "asymptotics": [], "pair": [], "combined_sectors": []}
    for k in range(7):
        m = 6-k
        coefficient = 2*THOMSON[m]+m*(k-4)
        result["asymptotics"].append({"k": k, "m": m, "coefficient": float(coefficient), "coefficient_exact": EXACT_COEFFICIENTS[k],
                                      "exponents": [1.5, 2, 2.5, 3, 4]})
    for r1, r2 in [(8, 15), (10, 18), (16, 32), (24, 48), (48, 96)]:
        for k in (2, 3):
            for keep_pair in (False, True):
                row = compare_unweighted(k, F(r1), F(r2),
                                         F(r1) if keep_pair else F(0),
                                         F(6-k, 2)-F(1, 4))
                row["outer_pairs_included"] = keep_pair
                result["phase0_comparison"].append(row)
                print("unweighted", r1, r2, k, keep_pair, row["lower"], flush=True)

    r1, r2, beta = F(128), F(256), F(1_000_000)
    for k in range(7):
        row = {"k": k, "r1": str(r1), "r2": str(r2), "beta": str(beta)}
        if k <= 2:
            row.update(status="failed", reason="negative weighted equal-shell escape")
        elif k == 3:
            unweighted = simple_unweighted(k, r1, r2)
            weighted = angular_hinge_lower(k, r2)
            margin = unweighted + weighted / beta
            row.update(status="passed" if margin > 0 else "failed",
                       unweighted_lower=float(unweighted), hinge_lower=float(weighted),
                       normalized_lower=float(margin), normalized_lower_exact=str(margin))
        elif k in (4, 5):
            upper = overlap_witness(k, r2)
            row.update(status="failed", relaxed_exterior_upper=float(upper),
                       relaxed_exterior_upper_exact=str(upper))
        else:
            estimate = confined_lower(k, r1, r2)
            row.update(status="not_run", analytic_box_lower=float(estimate),
                       analytic_box_lower_exact=str(estimate),
                       threshold_upper=float(EXACT_BE_TRIAL))
        result["combined_sectors"].append(row)
        print("combined", row, flush=True)
    result["hinge_threshold_upper"] = str(EXACT_BE_TRIAL)
    result["hinge_threshold_upper_float"] = float(EXACT_BE_TRIAL)
    result["inner_weight"] = inner_weight_probe(r1,r2,beta)
    for cutoff in (F(1,4), F(1,2), r2):
        lower = confined_lower(6,cutoff/8,cutoff,F(1,4)) - EXACT_BE_TRIAL
        result.setdefault("illustrative_confined_k6",[]).append(
            {"r1": str(cutoff/8), "r2": str(cutoff), "core_minus_threshold_lower": str(lower),
             "core_minus_threshold_lower_float": float(lower), "status": "passed" if lower>0 else "failed"})
    result["singlet_pair_counts_by_total_spin"] = {spin: 6-spin*(spin+1)//2 for spin in range(4)}
    result["hall_post_full_coupling_hydrogenic_trial_upper"] = str(-3*(4-F(25,16))**2)
    for eta in map(F, ("0.1", "0.2", "0.22", "0.25", "0.3", "0.4", "0.5", "1")):
        row = {"eta": str(eta), "localized_temple_gain": str(temple(eta)),
               "localized_temple_gain_float": float(temple(eta)),
               "hydrogenic_optimized_trial_upper_gain": str(F(5,2)*eta-F(25,256)*eta**2),
               "hydrogenic_optimized_trial_upper_gain_float": float(F(5,2)*eta-F(25,256)*eta**2),
               "fixed_hydrogenic_expectation_geometry_cost": float(F(5,2)*eta),
               "global_hall_post_temple_lower": str(hall_post(eta)) if hall_post(eta) else None}
        result["pair"].append(row)
        print("pair", eta, float(temple(eta)), flush=True)
    for name in ("phase0_comparison","combined_sectors"):
        result[name+"_counts"] = {status:sum(row["status"]==status for row in result[name])
                                  for status in ("passed","failed","not_run")}
    (ROOT / "be_results.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
