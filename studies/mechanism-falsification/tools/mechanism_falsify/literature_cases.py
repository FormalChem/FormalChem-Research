"""Structured feature-level demonstrations on literature-reported classic cases.

IMPORTANT DATA-HONESTY NOTE
---------------------------
These cases are **feature-level demonstrations**, not digitized curves.  The
values below are the qualitative/classical features explicitly reported in
``project_lit_p2_mechanism_falsification.md`` (Tafel-slope regimes and their
DOIs).  No discrete ``(E, j)`` points and no confidence intervals are invented.
Quantitative curvature ``M`` and the Frumkin inversion lower bound ``Gamma_lo``
require digitized ``E(j)`` points with uncertainties and are therefore reported
as ``None`` / ``not_computed`` here.

The only quantitative operations performed are exact unit conversions between
Tafel slope ``b`` (mV/dec) and apparent transfer coefficient
``alpha_app = ln(10) * 1000 / (f * b)`` at 298.15 K, and the C1 cone
predictions ``[r_min alpha_app, r_max alpha_app]`` derived from stated
candidate bounds.
"""
from __future__ import annotations

import math

F_CONST = 96485.33212
R_CONST = 8.314462618
LN10 = math.log(10.0)


def alpha_from_tafel_slope(b_mV_dec: float, T_K: float = 298.15) -> float:
    """Tafel slope b (mV/dec) -> apparent transfer coefficient alpha_app."""
    f = F_CONST / (R_CONST * T_K)
    return LN10 * 1000.0 / (f * b_mV_dec)


def tafel_slope_from_alpha(alpha: float, T_K: float = 298.15) -> float:
    f = F_CONST / (R_CONST * T_K)
    return LN10 * 1000.0 / (f * alpha)


def build_literature_feature_cases() -> dict:
    """Return the structured literature-feature demonstration set."""
    cases: list[dict] = []

    # ------------------------------------------------------------------ 1
    b_lo_lo = 30.0   # mV/dec at lower overpotential (30-60 mV/dec range)
    b_lo_hi = 60.0
    b_hi = 120.0     # mV/dec at higher overpotential
    a_30 = alpha_from_tafel_slope(b_lo_lo)
    a_60 = alpha_from_tafel_slope(b_lo_hi)
    a_120 = alpha_from_tafel_slope(b_hi)
    cases.append({
        "case_id": "OER_IrO2_NiFeLDH_tafel_slope_increase_30_60_to_120",
        "title": (
            "OER on IrO2 / NiFe-LDH classes: reported Tafel slope increases with overpotential "
            "(~30-60 -> ~120 mV/dec)"
        ),
        "data_type": "literature_feature_demo",
        "raw_curve_digitized": False,
        "quantitative_CI": None,
        "reported_feature": {
            "description": (
                "Literature reports for OER on IrO2 / RuO2 / NiFe-LDH classes that the Tafel "
                "slope increases with increasing overpotential from ~30-60 mV/dec at low "
                "overpotential to ~120 mV/dec at higher overpotential (Shinagawa et al. 2015; "
                "Marshall & Vaisson-Bethune 2015; van der Heijden et al. 2024).  This corresponds "
                "to decreasing alpha_app (negative curvature), consistent with the ideal "
                "unicyclic + first-order mass-transport family and repulsive Frumkin behaviour.  "
                "Reported as a qualitative literature feature, not a digitized curve."
            ),
            "tafel_slope_low_overpotential_mV_per_dec_range": [b_lo_lo, b_lo_hi],
            "tafel_slope_high_overpotential_mV_per_dec": b_hi,
            "potential_difference_dE_V": None,
        },
        "sources": [
            {"doi": "10.1038/srep13801",
             "citation": "Shinagawa, Garcia-Esparza, Takanabe, Sci. Rep. 5, 13801 (2015)"},
            {"doi": "10.1016/j.elecom.2015.09.019",
             "citation": "Marshall & Vaisson-Bethune, Electrochem. Commun. 61, 23 (2015)"},
            {"doi": "10.1021/acsenergylett.4c00266",
             "citation": "van der Heijden et al., ACS Energy Lett. 9, 1871 (2024)"},
        ],
        "derived_quantities": {
            "alpha_app_at_30_mV_per_dec": a_30,
            "alpha_app_at_60_mV_per_dec": a_60,
            "alpha_app_at_120_mV_per_dec": a_120,
            "delta_alpha_60_to_120": a_120 - a_60,
            "qualitative_curvature_sign": "negative" if a_120 < a_60 else "positive",
        },
        "diagnostic": {
            "status": "qualitative_feature_only",
            "qualitative_positive_curvature_sign": bool(a_120 > a_60),
            "M_point_V_inv": None,
            "M_low_V_inv": None,
            "gamma_min_point": None,
            "gamma_min_lower_ci": None,
            "A3_family_implication": (
                "The literature-reported increase of Tafel slope from ~30-60 to ~120 mV/dec "
                "with increasing overpotential is negative curvature (decreasing alpha_app) and "
                "is CONSISTENT with the ideal unicyclic + first-order mass-transport family (A3) "
                "and with repulsive Frumkin single cycles (B1); it is not a falsification signal.  "
                "Only an anomalous experimental observation of a DECREASING Tafel slope (positive "
                "curvature, increasing alpha_app) with increasing overpotential would falsify A3/B1 "
                "and require attractive Frumkin interaction, parallel pathways or surface "
                "reconstruction.  No quantitative Gamma lower bound is claimed without digitized "
                "E-j points (missing Delta E and measurement uncertainty)."
            ),
            "premise_gate_status": "unknown (no digitized E-j data with uncertainties)",
            "caveats": (
                "Literature review item 2.1 notes that slope drift is often misattributed to an "
                "RDS switch; coverage changes, Frumkin interaction, surface reconstruction, "
                "ohmic drop and mass transport can all contribute.  M7: an observed positive "
                "curvature is conservative falsification evidence only if not an artefact; the "
                "usual reported OER slope increase is negative curvature and not such evidence."
            ),
        },
    })

    # ------------------------------------------------------------------ 2
    slopes = {"Volmer": 120.0, "Heyrovsky": 40.0, "Tafel": 30.0}
    alpha_map = {k: alpha_from_tafel_slope(v) for k, v in slopes.items()}
    # C1 cone illustration for a single-electron, single-proton step (n=1, nu=1)
    # candidate 0 < alpha_i <= 1 -> r_min = 1, r_max = 1/alpha_i.
    cone_predictions = {}
    for name, b in slopes.items():
        a = alpha_map[name]
        # using the reported alpha itself as the step transfer coefficient:
        valid_step = bool(a <= 1.0 + 1e-12)
        r_min = 1.0 if valid_step else None
        r_max = (1.0 / a) if (valid_step and a > 0) else None
        order_cone_low = r_min * a if valid_step else None
        order_cone_high = r_max * a if (valid_step and r_max is not None) else None
        if (order_cone_low is not None and order_cone_high is not None
                and order_cone_low > order_cone_high):
            order_cone_low = None
            order_cone_high = None
        cone_predictions[name] = {
            "tafel_slope_mV_per_dec": b,
            "alpha_app": a,
            "candidate_n": 1.0,
            "candidate_nu": 1.0,
            "r_min": r_min,
            "r_max": r_max,
            "order_cone_low": order_cone_low,
            "order_cone_high": order_cone_high,
            "valid_C1_step_alpha_le_1": valid_step,
        }
    cases.append({
        "case_id": "HER_classical_tafel_slopes_Volmer_Heyrovsky_Tafel",
        "title": "HER classical Tafel slopes 120 / 40 / 30 mV/dec (Volmer / Heyrovsky / Tafel)",
        "data_type": "literature_feature_demo",
        "raw_curve_digitized": False,
        "quantitative_CI": None,
        "reported_feature": {
            "description": (
                "Classical HER Tafel-slope signatures: Volmer ~120 mV/dec, Heyrovsky ~40 mV/dec, "
                "Tafel recombination ~30 mV/dec.  These are distinct rate-determining-step "
                "signatures from microkinetic Tafel-slope tables, not a single continuous curve."
            ),
            "tafel_slopes_mV_per_dec": slopes,
        },
        "sources": [
            {"doi": "10.1007/s10008-008-0670-8", "citation": "Fletcher, J. Solid State Electrochem. 13, 537 (2009)"},
            {"doi": "10.1038/srep13801", "citation": "Shinagawa, Garcia-Esparza, Takanabe, Sci. Rep. 5, 13801 (2015)"},
        ],
        "derived_quantities": {
            "alpha_app": alpha_map,
        },
        "diagnostic": {
            "status": "qualitative_feature_only",
            "A3_note": (
                "If a single continuous curve showed the slope decreasing 120 -> 40 -> 30 mV/dec "
                "with increasing overpotential, that positive curvature would falsify A3/B1. "
                "Distinct slopes assigned to different mechanisms/catalysts are NOT a curvature "
                "measurement and are not a falsification input."
            ),
            "C1_order_alpha_cone_predictions": cone_predictions,
            "C1_note": (
                "Cone predictions are derived from the reported slopes with an assumed single-electron, "
                "single-proton step (n=1, nu=1).  They are not measured reaction orders.  The Volmer "
                "signature (alpha_app = 0.493) gives a cone [0.493, 1.0] for p_H+, consistent with the "
                "classical unit proton order; Heyrovsky/Tafel alpha_app values exceed 1 and therefore "
                "lie outside the C1 single-step premise 0 < alpha_i <= 1 (gate unknown for those steps)."
            ),
        },
    })

    # ------------------------------------------------------------------ 3
    cases.append({
        "case_id": "CO2RR_Cu_hydrodynamics_tafel_slope_change",
        "title": "CO2RR on Cu: hydrodynamics change Tafel slopes (Watkins et al. 2023)",
        "data_type": "literature_feature_demo",
        "raw_curve_digitized": False,
        "quantitative_CI": None,
        "reported_feature": {
            "description": (
                "Hydrodynamic conditions (rotation/stirring) alter the Tafel slopes of C2H4 and CH4 "
                "on Cu, showing that mass transport changes measured Tafel slopes.  Reported as a "
                "qualitative feature; the public SI was not digitized in this run."
            ),
            "public_si": "Caltech authors library record mxr3m-q3p21 (nz3c00442_si_001.pdf)",
        },
        "sources": [
            {"doi": "10.1021/acsenergylett.3c00442",
             "citation": "Watkins et al., ACS Energy Lett. 8, 2185-2192 (2023), Hydrodynamics Change Tafel Slopes in Electrochemical CO2 Reduction on Copper"},
        ],
        "derived_quantities": {},
        "diagnostic": {
            "status": "feature_level_consistency_only",
            "theorem_link": (
                "Consistent with A1/A2: first-order Nernst mass transport contributes a strictly "
                "negative curvature term -f s alpha_k^2 (KL) or -p s(1-s)/(1-s+ps)^3 (g ln j_k)^2, "
                "so transport cannot create positive curvature; it reduces the apparent slope and "
                "makes curvature more negative."
            ),
            "M7_note": (
                "Uncompensated R_u (>= 0) and mass transport only strengthen negative curvature; "
                "observed negative curvature without transport/iR correction cannot exclude a true "
                "positive curvature, while observed positive curvature remains conservative evidence."
            ),
            "premise_gate_status": "unknown (no digitized E-j or rotation-dependent data extracted)",
            "quantitative_verdict": "not_run",
            "implication_for_experiment": (
                "Hydrodynamic slope changes are expected within the A3 family and must not be read "
                "as a new RDS; transport corrections (j_L or rotation series) and iR correction "
                "should be supplied before applying the curvature falsification test."
            ),
        },
    })

    return {
        "label": "literature_feature_demo",
        "note": (
            "All entries are structured demonstrations of literature-reported classic features "
            "(with DOIs from project_lit_p2_mechanism_falsification.md).  They are NOT raw "
            "digitized curves; no discrete data points or confidence intervals are fabricated."
        ),
        "cases": cases,
    }
