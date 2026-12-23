"""Structured theorem registry and executable premise gates.

Every theorem id below mirrors a statement in the Direction 2 v2 blueprint and
binds to the Lean declaration name planned under
``lean/Conjectures/MechanismFalsification`` (WP1/WP2, not yet merged into this
tree; the status is recorded explicitly in ``lean_status``).

Premise gate semantics
----------------------
``check_premises(theorem_id, context)`` returns a three-state verdict:

* ``satisfied`` -- every premise is explicitly true;
* ``unknown``   -- at least one premise is missing / not supplied;
* ``violated``  -- at least one premise is explicitly false.

Falsification decisions only ever accept ``satisfied``.  Both ``unknown`` and
``violated`` map to ``unknown`` in the mechanism-family verdict (a theorem
whose premises do not hold cannot falsify anything).
"""
from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from typing import Any, Mapping


@dataclass(frozen=True)
class PremiseSpec:
    key: str
    description: str


@dataclass(frozen=True)
class TheoremSpec:
    theorem_id: str
    lean_id: str
    lean_module: str
    lean_declarations: tuple[str, ...]
    family: str
    statement: str
    implication: str
    premises: tuple[PremiseSpec, ...]
    lean_status: str = "planned_blueprint_v2_not_yet_merged"


def _p(*pairs: tuple[str, str]) -> tuple[PremiseSpec, ...]:
    return tuple(PremiseSpec(k, d) for k, d in pairs)


_COMMON_UNICYCLIC = (
    ("unicyclic", "single cycle (cycle rank 1), no parallel channels"),
    ("u_positive", "driving u = n_tot f eta + sum_k N_k sigma_k > 0 (positive net anodic flux)"),
    ("products_buffered", "product activities fixed / buffered (only reactants depleted)"),
    ("no_frumkin", "no Frumkin lateral interaction (ideal Langmuir-like cycle)"),
    ("n_i_nonnegative", "all step electron numbers n_i >= 0 and n_tot > 0"),
    ("stoich_nonnegative", "reactant stoichiometries nu_{i,k} >= 0"),
)

THEOREMS: dict[str, TheoremSpec] = {
    "A1_KL": TheoremSpec(
        theorem_id="A1_KL",
        lean_id="Conjectures.MechanismFalsification.Transport.apparentAlpha_kl_curvature",
        lean_module="Conjectures.MechanismFalsification.Transport",
        lean_declarations=("apparentAlpha_kl_curvature", "kl_curvature_nonpos"),
        family="ideal_unicyclic_plus_first_order_mass_transport",
        statement=(
            "Koutecky-Levich coupling j = j_k j_L / (j_k + j_L): "
            "d alpha_app / d eta = (1-s)[d alpha_k / d eta - f s alpha_k^2] <= 0 "
            "whenever the kinetic curvature is <= 0."
        ),
        implication=(
            "Requires parallel pathways (cycle rank >= 2), attractive Frumkin |g| above the "
            "inversion bound, surface reconstruction, non-ideal transport, or measurement artefacts."
        ),
        premises=_p(
            *_COMMON_UNICYCLIC,
            ("j_below_jL", "0 < j < j_L,k for every reacting species"),
            ("first_order_boundary_layer", "first-order Nernst boundary layer with constant j_L"),
            ("j_positive", "positive current j > 0"),
        ),
    ),
    "A2_ConstOrder": TheoremSpec(
        theorem_id="A2_ConstOrder",
        lean_id="Conjectures.MechanismFalsification.Transport.generalizedKL_curvature_nonpos",
        lean_module="Conjectures.MechanismFalsification.Transport",
        lean_declarations=("generalizedKL_curvature_nonpos",),
        family="ideal_unicyclic_plus_first_order_mass_transport",
        statement=(
            "General constant reaction order p > 0: j = j_k (1 - j/j_L)^p gives "
            "d^2 ln j / d eta^2 = h(s) d^2 ln j_k / d eta^2 "
            "- p s(1-s)/(1-s+ps)^3 (d ln j_k / d eta)^2 <= 0."
        ),
        implication=(
            "Same as A1: positive curvature requires mechanisms outside the ideal "
            "unicyclic + constant-order mass-transport family."
        ),
        premises=_p(
            *_COMMON_UNICYCLIC,
            ("j_below_jL", "0 < j < j_L,k for every reacting species"),
            ("reaction_order_p_positive", "constant mass-transport reaction order p > 0"),
            ("j_positive", "positive current j > 0"),
        ),
    ),
    "A3_MultiReactant": TheoremSpec(
        theorem_id="A3_MultiReactant",
        lean_id="Conjectures.MechanismFalsification.Transport.coupled_curvature_nonpos",
        lean_module="Conjectures.MechanismFalsification.Transport",
        lean_declarations=("coupled_curvature_identity", "coupled_curvature_nonpos",
                           "unicyclic_logFlux_jointlyConcave",
                           "unicyclic_coupled_curvature_nonpos"),
        family="ideal_unicyclic_plus_first_order_mass_transport",
        statement=(
            "For any ideal reversible unicyclic cycle (arbitrary rates, step electrons, "
            "transfer coefficients and multi-reactant stoichiometry) coupled to first-order "
            "Nernst boundary layers c_s,k = c_b,k (1 - j/j_L,k) on u > 0, j < j_L,k: "
            "d^2 ln j / d eta^2 <= 0.  Hessian identity: "
            "nabla^2 G = -e^u/(e^u - 1)^2 a a^T - Cov_w(M) <= 0."
        ),
        implication=(
            "Observed positive Tafel curvature falsifies the entire ideal unicyclic + "
            "first-order mass-transport family.  Alternatives: parallel pathways (cycle "
            "rank >= 2), attractive Frumkin interaction (|g| >= Gamma_min(M/f)), surface "
            "reconstruction, non-ideal transport, or measurement artefacts."
        ),
        premises=_p(
            *_COMMON_UNICYCLIC,
            ("j_below_jL", "0 < j < j_L,k for every reacting species"),
            ("first_order_boundary_layer", "first-order Nernst boundary layer with constant j_L"),
            ("j_positive", "positive current j > 0"),
            ("ohmic_conservative",
             "Ohmic_Conservative gate satisfied (M7: R_u >= 0, j > 0, g >= 0, 1 + R_u j g > 0)"),
        ),
    ),
    "Ohmic_Conservative": TheoremSpec(
        theorem_id="Ohmic_Conservative",
        lean_id="Conjectures.MechanismFalsification.Transport.ohmic_drop_curvature_identity",
        lean_module="Conjectures.MechanismFalsification.Transport",
        lean_declarations=("ohmic_drop_curvature_identity",),
        family="ohmic_drop_conservative_rule",
        statement=(
            "For E_meas = eta + R_u j: d^2 ln j / dE_meas^2 = "
            "(g' - R_u j g^3)/(1 + R_u j g)^3.  With R_u >= 0, j > 0, g >= 0, "
            "1 + R_u j g > 0 and g' <= 0 the measured curvature is <= 0.  Therefore "
            "g_E' > 0 implies g' > 0 (positive measured curvature is conservative "
            "falsification evidence), while g_E' <= 0 does not rule out g' > 0."
        ),
        implication=(
            "Uncorrected ohmic drop only strengthens negative curvature.  Positive curvature "
            "remains valid evidence without iR correction; negative curvature without a "
            "known R_u cannot exclude a hidden positive curvature."
        ),
        premises=_p(
            ("R_u_nonnegative", "R_u >= 0 (ohmic series resistance non-negative)"),
            ("j_positive", "positive current j > 0"),
            ("g_nonnegative", "g = d ln j / d eta >= 0 on the measured anodic branch"),
            ("denominator_positive", "1 + R_u j g > 0 over the analysed window"),
        ),
        lean_status="auxiliary_blueprint_2_2_not_named_in_lean_signature_list",
    ),
    "B1_FrumkinRepulsive": TheoremSpec(
        theorem_id="B1_FrumkinRepulsive",
        lean_id="Conjectures.MechanismFalsification.FrumkinCurvature.apparentAlpha_frumkinEC_curvature_neg",
        lean_module="Conjectures.MechanismFalsification.FrumkinCurvature",
        lean_declarations=("deriv_frumkinResponse_eq", "frumkin_curvature_repulsive_neg",
                           "apparentAlpha_frumkinEC_curvature_neg"),
        family="frumkin_repulsive_single_cycle",
        statement=(
            "Repulsive Frumkin interaction g > 0 (single cycle, chemlib QE FrumkinParams, "
            "g in (-4, inf)): d R_g / d theta = -(g u + 1)/(1 + g theta(1-theta))^2 < 0 and "
            "d theta / d eta > 0, hence d alpha_app / d eta < 0 (EC/VT/VH currents).  "
            "g > 0 also satisfies the monostability condition g > -4."
        ),
        implication=(
            "Positive curvature falsifies the repulsive-Frumkin single-cycle family; "
            "requires attractive interaction, parallel channels, or a non-Frumkin mechanism."
        ),
        premises=_p(
            ("frumkin_QE_model", "chemlib quasi-equilibrium FrumkinParams model, single cycle"),
            ("frumkin_repulsive", "g > 0 (repulsive lateral interaction)"),
            ("frumkin_g_gt_minus4", "FrumkinParams.g_gt : -4 < g (automatic for g > 0)"),
            ("gamma_in_0_1", "gamma in [0, 1]"),
            ("unicyclic", "single cycle (no parallel channels)"),
            ("products_buffered", "coverage quasi-equilibrium with buffered products"),
            ("u_positive", "driving u > 0 (positive net anodic flux)"),
            ("j_positive", "positive current j > 0"),
            ("branch_anodic", "positive-slope anodic branch (not cathodic negative-slope data)"),
            ("ohmic_conservative",
             "Ohmic_Conservative gate satisfied (M7: R_u >= 0, j > 0, g >= 0, 1 + R_u j g > 0)"),
        ),
    ),
    "B2_FrumkinQEThreshold": TheoremSpec(
        theorem_id="B2_FrumkinQEThreshold",
        lean_id="Conjectures.MechanismFalsification.FrumkinCurvature.frumkin_threshold_iff",
        lean_module="Conjectures.MechanismFalsification.FrumkinCurvature",
        lean_declarations=("frumkin_curvature_positive_iff", "frumkin_threshold_iff"),
        family="frumkin_attractive_single_cycle",
        statement=(
            "Attractive Frumkin g = -Gamma (QE FrumkinParams single cycle): "
            "d alpha_app / d eta > 0 iff Gamma u(theta, gamma) > 1 with "
            "u = (1-gamma)(1-theta)^2 + gamma theta^2.  Exact threshold "
            "Gamma > Gamma_c(gamma) = 1/max(gamma, 1-gamma) in [1, 2], for 1 < Gamma < 4 "
            "(single-valued stable regime; multistability threshold is 4)."
        ),
        implication=(
            "Explains positive curvature inside a monostable attractive-Frumkin regime "
            "well below the multistability threshold |g| = 4."
        ),
        premises=_p(
            ("frumkin_QE_model", "chemlib QE FrumkinParams single cycle"),
            ("gamma_in_0_1", "gamma in [0, 1]"),
            ("Gamma_in_1_4", "1 < Gamma < 4"),
            ("stable_branch", "1 - Gamma theta (1-theta) > 0"),
            ("products_buffered", "coverage quasi-equilibrium, c > 0"),
            ("u_positive", "driving u > 0 (positive net anodic flux)"),
            ("j_positive", "positive current j > 0"),
            ("branch_anodic", "positive-slope anodic branch (not cathodic negative-slope data)"),
            ("ohmic_conservative",
             "Ohmic_Conservative gate satisfied (M7: R_u >= 0, j > 0, g >= 0, 1 + R_u j g > 0)"),
        ),
    ),
    "B3_FrumkinGammaLowerBound": TheoremSpec(
        theorem_id="B3_FrumkinGammaLowerBound",
        lean_id="Conjectures.MechanismFalsification.FrumkinCurvature.frumkin_interaction_lower_bound_of_curvature",
        lean_module="Conjectures.MechanismFalsification.FrumkinCurvature",
        lean_declarations=("frumkin_curvature_upper_bound",
                           "frumkin_interaction_lower_bound_of_curvature"),
        family="frumkin_attractive_single_cycle",
        statement=(
            "Measured max curvature M = max_E d alpha_app/dE > 0, m = M/f: "
            "M <= M_max(Gamma) = max_{theta in (1/2,1)} "
            "(Gamma theta^2 - 1) theta(1-theta)/(1 - Gamma theta(1-theta))^3, "
            "and the closed-form cubic bound 4 m y^3 + 4 y - 3 = 0, y = 1 - Gamma/4, "
            "gives Gamma >= Gamma_lo(m) = 4(1-y).  The diagnostic report MUST use the "
            "one-sided lower confidence bound M_low and also report the point estimate."
        ),
        implication=(
            "If M_low > 0, either an attractive Frumkin interaction with "
            "|g| >= Gamma_min(M_low/f) is present (QE single cycle), or the mechanism "
            "needs parallel pathways / reconstruction / non-ideal transport."
        ),
        premises=_p(
            ("frumkin_QE_model", "chemlib QE FrumkinParams single cycle"),
            ("gamma_in_0_1", "gamma in [0, 1]"),
            ("Gamma_in_1_4", "1 < Gamma < 4"),
            ("stable_branch", "1 - Gamma theta (1-theta) > 0"),
            ("c_positive", "reactant concentration c > 0"),
            ("curvature_lower_ci_used",
             "decision uses the simultaneous 95% lower confidence bound M_low (with zero tolerance)"),
            ("u_positive", "driving u > 0 (positive net anodic flux)"),
            ("j_positive", "positive current j > 0"),
            ("branch_anodic", "positive-slope anodic branch (not cathodic negative-slope data)"),
            ("ohmic_conservative",
             "Ohmic_Conservative gate satisfied (M7: R_u >= 0, j > 0, g >= 0, 1 + R_u j g > 0)"),
        ),
    ),
    "C1_OrderAlphaCoupling": TheoremSpec(
        theorem_id="C1_OrderAlphaCoupling",
        lean_id="Conjectures.MechanismFalsification.ReactantOrders.reactionOrder_linkage",
        lean_module="Conjectures.MechanismFalsification.ReactantOrders",
        lean_declarations=("unicyclic_reactionOrder_gibbs", "reactionOrder_linkage"),
        family="unicyclic_all_electrochemical_with_stoich_bounds",
        statement=(
            "Unicyclic all-electrochemical cycle (n_i > 0, 0 < alpha_i <= 1, nu_{i,k} >= 0, "
            "u > 0) with arbitrary unknown rate constants satisfies "
            "r_-^(k) alpha_app <= p_k <= r_+^(k) alpha_app, where "
            "r_-^(k) = min_i nu_{i,k}/n_i and r_+^(k) = max_i nu_{i,k}/(alpha_i n_i). "
            "If stoich bounds r_min, r_max are declared for the candidate family, the "
            "observed reaction order must lie in [r_min alpha_app, r_max alpha_app]."
        ),
        implication=(
            "Violation requires a zero-electron chemical step, parallel/non-unicyclic "
            "network, reaction orders outside the declared stoichiometric bounds, or "
            "non-elementary kinetics."
        ),
        premises=_p(
            ("unicyclic", "single cycle"),
            ("all_steps_electrochemical", "n_i > 0 for every step (no zero-electron chemical step)"),
            ("alpha_in_0_1", "0 < alpha_i <= 1 for every step"),
            ("nu_nonnegative", "nu_{i,k} >= 0"),
            ("u_positive", "u > 0"),
            ("stoich_bounds_provided", "stoich_bounds (r_min, r_max or step table) provided"),
            ("stoich_bounds_valid",
             "declared bounds finite with 0 <= r_min <= r_max and valid steps (n > 0, 0 < alpha <= 1, nu >= 0)"),
            ("concentration_series_present", "at least 3 positive reactant concentration levels"),
        ),
    ),
    "C2_SelectivityBox": TheoremSpec(
        theorem_id="C2_SelectivityBox",
        lean_id="Conjectures.MechanismFalsification.Selectivity.selectivity_box_bound",
        lean_module="Conjectures.MechanismFalsification.Selectivity",
        lean_declarations=("selectivity_slope_identity", "selectivity_box_bound"),
        family="parallel_branch_selectivity",
        statement=(
            "For two parallel independent branches J_A, J_B: "
            "d ln(J_A/J_B)/d eta = f (alpha_A - alpha_B) and "
            "d^2 ln(J_A+J_B)/d eta^2 = f^2 [p_A c_A + p_B c_B + p_A p_B (a_A - a_B)^2], "
            "so positive curvature can come solely from parallel-path variance competition. "
            "The selectivity slope lies in the box induced by the per-branch alpha envelopes "
            "(which assume unit electron number: thm2a_alphaTilde_envelope_unit_n)."
        ),
        implication=(
            "Selectivity slope outside the declared branch-envelope box falsifies the "
            "parallel two-branch envelope model (with unit electron number)."
        ),
        premises=_p(
            ("linear_network", "parallel linear (first-order) branches"),
            ("unit_electron_number", "each elementary step has unit electron number n_i = 1"),
            ("alpha_bounds_provided", "per-branch alpha envelope bounds provided"),
            ("selectivity_data_present", "two product partial currents / Faradaic efficiencies present"),
        ),
    ),
}


def _tri(value: Any) -> str:
    """Coerce a premise value to one of satisfied / unknown / violated."""
    if value is None:
        return "unknown"
    if isinstance(value, str):
        token = value.strip().lower()
        if token in {"satisfied", "true", "yes", "assumed", "pass", "provided"}:
            return "satisfied"
        if token in {"violated", "false", "no", "fail", "missing"}:
            return "violated"
        return "unknown"
    if isinstance(value, bool):
        return "satisfied" if value else "violated"
    # numpy bool and numeric flags
    try:
        if value == 1:
            return "satisfied"
        if value == 0:
            return "violated"
    except Exception:  # pragma: no cover - defensive
        pass
    return "unknown"


def check_premises(theorem_id: str, context: Mapping[str, Any]) -> dict:
    """Evaluate the structured premise gate of ``theorem_id``.

    Returns a dictionary with the overall three-state ``status`` and per-premise
    details.  ``status == "satisfied"`` is the ONLY state that permits
    falsification.
    """
    if theorem_id not in THEOREMS:
        raise KeyError(f"unknown theorem_id: {theorem_id!r}")
    spec = THEOREMS[theorem_id]
    details: dict[str, dict] = {}
    states: list[str] = []
    for premise in spec.premises:
        raw = context.get(premise.key)
        state = _tri(raw)
        states.append(state)
        details[premise.key] = {
            "state": state,
            "value": raw,
            "description": premise.description,
        }
    if any(s == "violated" for s in states):
        overall = "violated"
    elif any(s == "unknown" for s in states):
        overall = "unknown"
    else:
        overall = "satisfied"
    return {
        "theorem_id": spec.theorem_id,
        "lean_id": spec.lean_id,
        "status": overall,
        "applicable": overall == "satisfied",
        "premises": details,
    }


def theorem_manifest() -> list[dict]:
    """Serialisable theorem registry manifest."""
    return [
        {
            "theorem_id": s.theorem_id,
            "lean_id": s.lean_id,
            "lean_module": s.lean_module,
            "lean_declarations": list(s.lean_declarations),
            "family": s.family,
            "statement": s.statement,
            "implication": s.implication,
            "premises": [{"key": p.key, "description": p.description} for p in s.premises],
            "lean_status": s.lean_status,
        }
        for s in THEOREMS.values()
    ]


def theorem_manifest_hash() -> str:
    payload = json.dumps(theorem_manifest(), sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()
