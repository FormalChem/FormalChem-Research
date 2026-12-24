"""D1-D8 experimental atlas mapped onto the dynamic-electrocatalysis bounds.

Each of the eight public experimental systems (D1-D8) is mapped to:

(1) a pure-potential No-Go / static-mixing-bound diagnosis, and
(2) a D2 electrolyzer efficiency-cutoff feasibility region with an explicit
    C_dl sensitivity band (default 10-40 uF/cm^2 around 20 uF/cm^2).

Data honesty
------------
Every quantity is tagged as either:

* ``verified``: reported in the paper abstract or in the open-access full text
  (sources are recorded), or a direct stoichiometric / standard-thermodynamic
  constant, or
* ``assumed`` / ``illustrative``: NOT reported publicly; substituted with an
  explicitly labelled assumption for a sensitivity calculation.

Missing public parameters are recorded as ``None`` with the missing fields
listed; no experimental number is invented.

Sources
-------
D1 Gopeesingh et al., ACS Catal. 2020, 10, 9932-9942, 10.1021/acscatal.0c02201
D2 JACS 2021, 10.1021/jacs.1c03443 (volume/year pending DOI verification)
D3 DiDomenico & Hanrath, ACS Energy Lett. 2022, 7, 292-299,
   10.1021/acsenergylett.1c02166
D4 Casebolt DiDomenico et al., ACS Catal. 2024, 14, 785-796,
   10.1021/acscatal.3c04224
D5 Ye et al., Nat. Commun. 2024, 15, 9781, 10.1038/s41467-024-54122-3
   (open access PMC11557597; potentials verified in full text)
D6 Lim, Hulsey, Yan, JACS Au 2021, 1, 536-542, 10.1021/jacsau.1c00044
D7 Alkemper et al., ChemElectroChem 2026, 13, e70341, 10.1002/celc.70341
D8 Wu et al., ACS Appl. Mater. Interfaces 2026, 18, 10016-10024,
   10.1021/acsami.5c25634; related open-access Huang et al., Nat. Commun.
   2023, 14, 7368, 10.1038/s41467-023-43179-1 (PMC10645723; potentials
   verified in full text)
"""

from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

from .bounds import (
    DEFAULT_CDL_BAND_UF_CM2,
    DEFAULT_CDL_SPECIFIC_UF_CM2,
    DEFAULT_SITE_DENSITY_CM2,
    cdl_site_from_specific,
    d2_f_max,
    d2_f_max_cdl_band,
)

EPS_T_LIST = (0.3, 0.5, 0.7)


def p_cap_band(delta_E_V: float, f_Hz: float,
               cdl_band=DEFAULT_CDL_BAND_UF_CM2,
               cdl_nominal_uF_cm2: float = DEFAULT_CDL_SPECIFIC_UF_CM2,
               site_density_cm2: float = DEFAULT_SITE_DENSITY_CM2) -> dict:
    """Capacitive power per site ``C_dl DeltaE^2 f`` with a C_dl band."""
    def val(c):
        return cdl_site_from_specific(c, site_density_cm2) * delta_E_V ** 2 * f_Hz
    low = val(cdl_band[0])   # smaller C_dl -> smaller loss
    high = val(cdl_band[1])
    return {
        "nominal_W_per_site": float(val(cdl_nominal_uF_cm2)),
        "band_W_per_site": [float(low), float(high)],
        "C_dl_uF_cm2_band": [float(cdl_band[0]), float(cdl_band[1])],
    }


def compute_d2_feasibility(n_tot, E_thermo, E_cell, delta_E, J_max, f_exp,
                           cdl_nominal_uF_cm2: float = DEFAULT_CDL_SPECIFIC_UF_CM2,
                           cdl_band=DEFAULT_CDL_BAND_UF_CM2,
                           site_density_cm2: float = DEFAULT_SITE_DENSITY_CM2,
                           eps_list=EPS_T_LIST) -> dict:
    """Compute D2 f_max and feasibility with a C_dl sensitivity band."""
    missing = []
    for name, value in (("n_tot", n_tot), ("E_thermo_V", E_thermo),
                        ("E_cell_V", E_cell), ("delta_E_V", delta_E),
                        ("J_max_s-1", J_max)):
        if value is None:
            missing.append(name)
    if missing:
        return {
            "status": "insufficient_public_parameters",
            "missing_parameters": missing,
            "eps_t_rows": None,
            "f_exp_Hz": f_exp,
        }
    rows = []
    for eps_t in eps_list:
        nom = d2_f_max(n_tot, J_max, E_thermo, E_cell, eps_t, delta_E,
                       cdl_uF_cm2=cdl_nominal_uF_cm2,
                       site_density_cm2=site_density_cm2)
        band = d2_f_max_cdl_band(n_tot, J_max, E_thermo, E_cell, eps_t, delta_E,
                                 cdl_band_uF_cm2=cdl_band,
                                 site_density_cm2=site_density_cm2)
        f_max = nom["f_max_Hz"]
        band_lo, band_hi = band["f_max_Hz_band"]
        if f_exp is None:
            feasible = None
            feasible_band = None
            cdl_max = None
        else:
            feasible = bool(f_max > 0 and f_exp <= f_max)
            if band_lo > 0:
                if f_exp <= band_lo:
                    feasible_band = "feasible_throughout_band"
                elif f_exp > band_hi:
                    feasible_band = "infeasible_throughout_band"
                else:
                    feasible_band = "partial_band"
            else:
                feasible_band = "infeasible_throughout_band"
            cdl_max = (cdl_nominal_uF_cm2 * f_max / f_exp) if (f_max > 0 and f_exp > 0) else None
        rows.append({
            "eps_t": float(eps_t),
            "bracket_V": nom["bracket_V"],
            "f_max_Hz_nominal": float(f_max),
            "C_dl_nominal_uF_cm2": float(cdl_nominal_uF_cm2),
            "f_max_Hz_Cdl_band": [float(band_lo), float(band_hi)],
            "C_dl_band_uF_cm2": [float(cdl_band[0]), float(cdl_band[1])],
            "feasible_at_f_exp_nominal": feasible,
            "feasibility_across_Cdl_band": feasible_band,
            "max_C_dl_uF_cm2_for_feasibility": cdl_max,
            "target_achievable_with_zero_cap_loss": nom["target_achievable_with_zero_cap_loss"],
        })
    status = "computed"
    if all(r["feasible_at_f_exp_nominal"] is None for r in rows):
        status = "computed_frequency_missing"
    return {
        "status": status,
        "missing_parameters": [],
        "eps_t_rows": rows,
        "f_exp_Hz": f_exp,
    }


def build_atlas() -> dict:
    cases = []

    # ------------------------------------------------------------------
    # D1: Pt formic acid oxidation (Gopeesingh et al. ACS Catal. 2020)
    # ------------------------------------------------------------------
    d1_d2 = compute_d2_feasibility(
        n_tot=2, E_thermo=0.199, E_cell=0.4, delta_E=0.8, J_max=20.0,
        f_exp=100.0)
    d1_d2["assumptions_note"] = (
        "E_cell=0.4 V is an illustrative mean of the 0-0.8 V vs NHE window "
        "(eta_bar~0.2 V); D1 is a three-electrode half-reaction study. "
        "E_thermo=0.199 V/electron (HCOOH/CO2 standard potential); "
        "J_max=20 s^-1 from the abstract TOF; DeltaE=0.8 V from the reported window."
    )
    cases.append({
        "id": "D1",
        "citation": "Gopeesingh, Ardagh, Shetty, Burke, Dauenhauer, Abdelrahman, "
                    "ACS Catal. 2020, 10, 9932-9942",
        "doi": "10.1021/acscatal.0c02201",
        "reaction": "formic acid oxidation",
        "catalyst": "Pt",
        "verified": {
            "frequency_Hz": 100.0,
            "frequency_range_Hz": [1e-3, 1e3],
            "potentials_text": "square wave 0-0.8 V vs NHE",
            "delta_E_V": 0.8,
            "reported_TOF_s-1": 20.0,
            "reported_gain_text": "TOF ~20 s^-1, ~20x best constant potential",
            "reported_gain_factor": 20.0,
            "source_note": "abstract (frequency scan in SI)",
        },
        "assumed_or_derived": {
            "n_tot": {"value": 2, "basis": "HCOOH -> CO2 + 2H+ + 2e-",
                      "is_assumption": False},
            "E_thermo_V": {"value": 0.199,
                           "basis": "HCOOH/CO2 standard potential per electron",
                           "is_assumption": False},
            "E_cell_V": {"value": 0.4,
                         "basis": "illustrative mean of the 0-0.8 V vs NHE window",
                         "is_assumption": True},
            "J_max_s-1": {"value": 20.0, "basis": "abstract TOF ~20 s^-1",
                          "is_assumption": False},
            "C_dl_uF_cm2": {"value": DEFAULT_CDL_SPECIFIC_UF_CM2,
                            "band": list(DEFAULT_CDL_BAND_UF_CM2),
                            "basis": "explicit sensitivity band 10-40 uF/cm^2",
                            "is_assumption": True},
        },
        "no_go_diagnosis": {
            "verdict": "exceeds_static_mixing_bound",
            "observed_gain_factor": 20.0,
            "static_baseline": "best constant-potential TOF (1x); any two-level "
                               "static mixing bound is <= max static endpoint <= best "
                               "constant-potential rate",
            "reasoning": (
                "The reported ~20x TOF enhancement over the best constant potential "
                "exceeds the static mixing bound and the pure-potential fixed-G0 "
                "unicyclic No-Go ceiling. It therefore requires a mechanism outside "
                "that model (binding-energy modulation / coverage resonance, or "
                "surface oxidation/reconstruction during the 0-0.8 V square wave)."
            ),
            "mechanisms_outside_model": [
                "binding-energy modulation (Dauenhauer surface resonance)",
                "coverage dynamics / transient adsorbate competition",
                "surface oxidation/reconstruction in the 0-0.8 V vs NHE window",
            ],
        },
        "d2_feasibility": d1_d2,
    })

    # ------------------------------------------------------------------
    # D2: Cu CO2RR pulsed gas-fed flow cell (JACS 2021)
    # ------------------------------------------------------------------
    d2_d2 = compute_d2_feasibility(
        n_tot=12, E_thermo=1.15, E_cell=1.6, delta_E=1.6, J_max=1.0,
        f_exp=0.5)
    d2_d2["assumptions_note"] = (
        "n_tot=12 (CO2->C2H4); E_thermo=1.15 V is a blueprint thermodynamic "
        "estimate (not reported in the abstract); E_cell=1.6 V is an illustrative "
        "assumption numerically equal to the reported working-electrode swing "
        "DeltaE=1.6 V at E_an=0.9 V vs RHE (cathode fixed at -0.7 V vs RHE); "
        "DeltaE is a single working-electrode potential swing, not a two-electrode "
        "cell voltage; DeltaE=1.6 V at E_an=0.9 V (C2 condition) and 1.9 V at "
        "E_an=1.2 V (CH4 condition; range 1.3-2.2 V across E_an=0.6-1.5 V); "
        "J_max=1 s^-1 is an explicit assumption (TOF not reported)."
    )
    cases.append({
        "id": "D2",
        "citation": "JACS 2021, DOI 10.1021/jacs.1c03443 "
                    "(volume/year pending DOI verification)",
        "doi": "10.1021/jacs.1c03443",
        "reaction": "CO2 reduction (C2H4 / ethanol / CH4)",
        "catalyst": "Cu nanocrystals, gas-fed flow cell",
        "verified": {
            "frequency_Hz": 0.5,
            "duty": 0.5,
            "potentials_text": "cathode -0.7 V vs RHE 1 s; anode 0.6-1.5 V vs RHE 1 s",
            "delta_E_V": 1.6,
            "delta_E_range_V": [1.3, 2.2],
            "reported_FE": {
                "C2H4_at_Ean_0.9V_percent": 43.6,
                "C2H4_static_percent": 40.9,
                "ethanol_at_Ean_0.9V_percent": 19.8,
                "ethanol_static_percent": 11.0,
                "CH4_at_Ean_1.2V_percent": 48.3,
                "CH4_static_percent": 0.1,
            },
            "reported_gain_factors": {
                "C2H4": 43.6 / 40.9,
                "ethanol": 19.8 / 11.0,
                "CH4": 48.3 / 0.1,
            },
            "reported_gain_text": "C2H4 FE 43.6% vs 40.9%; ethanol 19.8% vs 11%; "
                                  "CH4 (E_an=1.2 V) 48.3% vs 0.1%",
            "source_note": "abstract gives key FE values; full data in SI",
        },
        "assumed_or_derived": {
            "n_tot": {"value": 12, "basis": "CO2 -> C2H4 (12 e-)",
                      "is_assumption": False},
            "E_thermo_V": {"value": 1.15,
                           "basis": "blueprint estimate for CO2->C2H4 + OER",
                           "is_assumption": True},
            "E_cell_V": {"value": 1.6,
                         "basis": "assumed illustrative cell voltage, numerically equal to reported DeltaE=1.6 V at E_an=0.9 V",
                         "is_assumption": True},
            "J_max_s-1": {"value": 1.0,
                          "basis": "assumed per-site TOF (not reported)",
                          "is_assumption": True},
            "C_dl_uF_cm2": {"value": DEFAULT_CDL_SPECIFIC_UF_CM2,
                            "band": list(DEFAULT_CDL_BAND_UF_CM2),
                            "basis": "explicit sensitivity band 10-40 uF/cm^2",
                            "is_assumption": True},
        },
        "no_go_diagnosis": {
            "verdict": "mixed_reported_baselines_strong_CH4_exceeds_static",
            "observed_gain_factors": {"C2H4": 43.6 / 40.9,
                                      "ethanol": 19.8 / 11.0,
                                      "CH4": 48.3 / 0.1},
            "static_baseline": "reported static FE values at matched conditions "
                               "(40.9% C2H4, 11% ethanol, 0.1% CH4)",
            "reasoning": (
                "C2H4 (43.6% vs 40.9%, +6.6%) and ethanol (19.8% vs 11%, 1.8x) "
                "are modest gains relative to the reported static baselines; CH4 "
                "at E_an=1.2 V (48.3% vs 0.1%, ~483x) strongly exceeds the static "
                "baseline and the static mixing bound. The full static FE(E) curve "
                "is not in the abstract, so a strict mixing-bound test for C2H4 is "
                "not possible. Authors attribute the changes to structural "
                "reconstruction and local pH rather than pure kinetic potential "
                "modulation; the nonlinear CO2RR network also lies outside the "
                "unicyclic single-site assumptions."
            ),
            "mechanisms_outside_model": [
                "surface reconstruction",
                "local pH changes",
                "nonlinear CO2RR network (bimolecular dimerization) and *CO/*H competition",
            ],
        },
        "d2_feasibility": d2_d2,
    })

    # ------------------------------------------------------------------
    # D3: Cu CO2RR symmetric pulse (DiDomenico & Hanrath 2022)
    # ------------------------------------------------------------------
    cases.append({
        "id": "D3",
        "citation": "DiDomenico, Hanrath, ACS Energy Lett. 2022, 7, 292-299",
        "doi": "10.1021/acsenergylett.1c02166",
        "reaction": "CO2 reduction (C2 products)",
        "catalyst": "Cu",
        "verified": {
            "frequency_Hz": None,
            "duty": 0.5,
            "pulse_symmetry": "symmetric pulse optimal for C2",
            "potentials_text": "pulse potential/duration/shape scanned; positive "
                               "anodic current observed at upper potential",
            "delta_E_V": None,
            "reported_FE_C2_percent": 76.0,
            "reported_findings": "symmetric pulse gives C2 FE up to 76%; pulse "
                                 "duration has little effect; pulse symmetry matters",
            "reported_gain_text": "symmetric pulse C2 FE up to 76% "
                                  "(static baseline not in abstract)",
            "source_note": "abstract; systematic scan data in SI",
        },
        "assumed_or_derived": {},
        "no_go_diagnosis": {
            "verdict": "insufficient_public_baseline",
            "observed_gain_factor": None,
            "static_baseline": "not reported in abstract",
            "reasoning": (
                "The abstract reports C2 FE 76% for symmetric pulses but no "
                "matched static baseline FE and no frequency/potential window; a "
                "quantitative static-mixing-bound test is not possible from public "
                "abstract data. The strong dependence on pulse symmetry (with "
                "positive anodic current / anion coadsorption) indicates "
                "interfacial and coverage mechanisms outside the pure-potential "
                "fixed-G0 model."
            ),
            "mechanisms_outside_model": [
                "pulse-symmetry / anodic positive current (anion coadsorption)",
                "interfacial coverage and reconstruction",
            ],
        },
        "d2_feasibility": {
            "status": "insufficient_public_parameters",
            "missing_parameters": ["frequency_Hz", "delta_E_V", "E_thermo_V",
                                   "E_cell_V", "J_max_s-1"],
            "eps_t_rows": None,
            "f_exp_Hz": None,
            "notes": "frequency and potential window are not in the abstract (SI needed).",
        },
    })

    # ------------------------------------------------------------------
    # D4: Cu CO2RR 33x C2 TOF (Casebolt DiDomenico et al. ACS Catal. 2024)
    # ------------------------------------------------------------------
    cases.append({
        "id": "D4",
        "citation": "Casebolt DiDomenico et al., ACS Catal. 2024, 14, 785-796",
        "doi": "10.1021/acscatal.3c04224",
        "reaction": "CO2 reduction (C2 products)",
        "catalyst": "Cu",
        "verified": {
            "frequency_Hz": None,
            "duty": None,
            "potentials_text": "pulsed potential; frequency dependence; specific "
                               "f/duty/E1/E2 need original/SI",
            "delta_E_V": None,
            "reported_gain_text": "C2 product TOF up to 33x vs constant potential",
            "reported_gain_factor": 33.0,
            "source_note": "abstract gives 33x; full parameters in SI",
        },
        "assumed_or_derived": {},
        "no_go_diagnosis": {
            "verdict": "exceeds_static_mixing_bound",
            "observed_gain_factor": 33.0,
            "static_baseline": "constant-potential C2 TOF (1x)",
            "reasoning": (
                "33x C2 TOF over constant potential exceeds the static mixing bound "
                "and the unicyclic pure-potential fixed-G0 No-Go. The CO2RR/HER "
                "network is nonlinear and multi-species (bimolecular *CO-*CO "
                "dimerization), so pure potential modulation can produce "
                "coverage/selectivity gains outside the unicyclic assumptions "
                "(cf. C2 witness). Authors attribute the gain to transient *CO/*H "
                "coverage competition."
            ),
            "mechanisms_outside_model": [
                "*CO and *H transient coverage competition",
                "nonlinear CO2RR network / bimolecular dimerization",
            ],
        },
        "d2_feasibility": {
            "status": "insufficient_public_parameters",
            "missing_parameters": ["frequency_Hz", "delta_E_V", "E_thermo_V",
                                   "E_cell_V", "J_max_s-1"],
            "eps_t_rows": None,
            "f_exp_Hz": None,
            "notes": "frequency, duty and potential window are pending original/SI.",
        },
    })

    # ------------------------------------------------------------------
    # D5: Ye et al. Nat. Commun. 2024 (Ag/Cu pulsed CO2RR)
    # ------------------------------------------------------------------
    pcap_d5_ag = p_cap_band(1.8, 0.05)
    pcap_d5_cu = p_cap_band(1.7, 0.05)
    cases.append({
        "id": "D5",
        "citation": "Ye et al., Nat. Commun. 2024, 15, 9781",
        "doi": "10.1038/s41467-024-54122-3",
        "reaction": "CO2 reduction (Ag: CO/formate; Cu: C2+)",
        "catalyst": "polycrystalline Ag and Cu",
        "verified": {
            "frequency_Hz": 0.05,
            "duty": 0.5,
            "pulse_durations_s": {"t_cathodic": 10.0, "t_anodic": 10.0},
            "potentials_text": "Ag: Ea=+0.7 V, Ec=-1.1 V vs RHE; "
                               "Cu: Ea=+0.6 V, Ec=-1.1 V vs RHE",
            "delta_E_V": 1.8,
            "delta_E_Cu_V": 1.7,
            "reported_findings": "after anodic pulses surface CO2 concentration "
                                 "increases and HER is suppressed (H2 production "
                                 "rate below one-third of static electrolysis in "
                                 "2 h DEMS); mild oxidative pulses roughen the "
                                 "surface and create under-coordinated sites",
            "reported_gain_text": "HER suppressed (H2 rate <1/3 of static); "
                                  "surface CO2 replenished (full text)",
            "source_note": "open-access full text (PMC11557597) and report; "
                           "no single-number TOF/FE enhancement factor in abstract",
        },
        "assumed_or_derived": {
            "n_tot": {"value": None,
                      "basis": "product-dependent (CO 2 e- on Ag; C2+ varies on Cu); "
                               "not fixed in the abstract",
                      "is_assumption": False},
            "E_thermo_V": {"value": None, "basis": "not reported (three-electrode H-cell)",
                           "is_assumption": False},
            "E_cell_V": {"value": None, "basis": "not reported (three-electrode H-cell)",
                         "is_assumption": False},
            "J_max_s-1": {"value": None, "basis": "not reported in abstract",
                          "is_assumption": False},
        },
        "no_go_diagnosis": {
            "verdict": "mechanism_outside_model_mass_transport_reconstruction",
            "observed_gain_factor": None,
            "static_baseline": "static electrolysis at -1.1 V vs RHE; H2 production "
                               "rate suppressed below one-third of static after "
                               "anodic pulses",
            "reasoning": (
                "The authors attribute the promotion to CO2 replenishment after "
                "anodic pulses (mass transport), local pH, and surface "
                "roughening/under-coordinated sites (reconstruction). This is not "
                "pure-potential coverage kinetics; HER suppression below one-third "
                "of static is a selectivity effect of a branched/nonlinear network "
                "plus local environment."
            ),
            "mechanisms_outside_model": [
                "mass transport / CO2 replenishment after anodic pulses",
                "local pH",
                "surface roughening and under-coordinated sites",
            ],
        },
        "d2_feasibility": {
            "status": "partial_verified_parameters_missing_for_fmax",
            "missing_parameters": ["n_tot", "E_thermo_V", "E_cell_V", "J_max_s-1"],
            "eps_t_rows": None,
            "f_exp_Hz": 0.05,
            "verified_delta_E_V": {"Ag": 1.8, "Cu": 1.7},
            "capacitive_power_per_site": {
                "Ag": pcap_d5_ag,
                "Cu": pcap_d5_cu,
            },
            "feasibility_condition": (
                "f <= f_max(eps_t) requires e*n_tot*J_max*(E_thermo/eps_t - E_cell) "
                ">= C_dl*DeltaE^2*f_exp; the RHS (= P_cap) is given above, but "
                "E_thermo, E_cell, n_tot and J_max are not public for this "
                "three-electrode study."
            ),
            "notes": "At 0.05 Hz the capacitive power per site is tiny "
                     "(~1e-21 W/site); feasibility cannot be finalized without "
                     "cell-voltage and TOF data.",
        },
    })

    # ------------------------------------------------------------------
    # D6: Lim, Hulsey, Yan JACS Au 2021 (Pd/C ethylene hydrogenation)
    # ------------------------------------------------------------------
    pcap_d6 = p_cap_band(0.8, 0.1)
    cases.append({
        "id": "D6",
        "citation": "Lim, Hulsey, Yan, JACS Au 2021, 1, 536-542",
        "doi": "10.1021/jacsau.1c00044",
        "reaction": "ethylene hydrogenation (non-Faradaic dynamic promotion)",
        "catalyst": "Pd/C",
        "verified": {
            "frequency_Hz": 0.1,
            "duty": 0.99,
            "potentials_text": "cycle -0.25 to 0.55 V vs NHE",
            "delta_E_V": 0.8,
            "reported_gain_text": "rate enhancement up to 553%; no promotion at "
                                  "static potential",
            "reported_gain_percent": 553.0,
            "reported_gain_factor_interpretations": {
                "if_increase_by_percent": 1.0 + 5.53,
                "if_percent_of_baseline": 5.53,
            },
            "source_note": "abstract gives core parameters; SI data",
        },
        "assumed_or_derived": {
            "n_tot": {"value": None,
                      "basis": "non-Faradaic reaction: no net electron transfer",
                      "is_assumption": False},
        },
        "no_go_diagnosis": {
            "verdict": "non_faradaic_dynamic_promotion_exceeds_static",
            "observed_gain_factor": 1.0 + 5.53,
            "observed_gain_note": "reported as up to 553% enhancement; either "
                                  "reading (5.53x or 6.53x) is well above static",
            "static_baseline": "static potential shows no promotion",
            "reasoning": (
                "Ethylene hydrogenation is non-Faradaic; static potentials give no "
                "promotion while pulsed operation gives up to 553% enhancement. "
                "This is a dynamic surface/adsorbate promotion outside the static "
                "Sabatier picture and outside the Faradaic unicyclic model."
            ),
            "mechanisms_outside_model": [
                "dynamic adsorbate/coverage modulation",
                "non-Faradaic surface charging / double-layer effects",
            ],
        },
        "d2_feasibility": {
            "status": "not_applicable_non_faradaic",
            "missing_parameters": ["n_tot (no net Faradaic electron transfer)",
                                   "E_thermo_V", "E_cell_V"],
            "eps_t_rows": None,
            "f_exp_Hz": 0.1,
            "verified_delta_E_V": 0.8,
            "capacitive_power_per_site": pcap_d6,
            "notes": "D2 electrolyzer efficiency requires a Faradaic electron flux "
                     "n_tot*J; it is not defined for non-Faradaic hydrogenation. "
                     "The capacitive power per site is reported for context.",
        },
    })

    # ------------------------------------------------------------------
    # D7: Alkemper et al. ChemElectroChem 2026 (IrOx OER)
    # ------------------------------------------------------------------
    d7_d2 = compute_d2_feasibility(
        n_tot=4, E_thermo=1.23, E_cell=1.53, delta_E=0.5, J_max=1.0,
        f_exp=None)
    d7_d2["status"] = "pending_frequency_SI_illustrative_parameters"
    d7_d2["missing_parameters"] = ["frequency_Hz (pending SI)"]
    d7_d2["assumptions_note"] = (
        "n_tot=4 (OER) and E_thermo=1.23 V are stoichiometric/thermodynamic; "
        "E_cell=1.53 V (1.23+0.30), DeltaE=0.5 V and J_max=1 s^-1 are "
        "illustrative assumptions pending SI (as in the v2 blueprint). "
        "Frequency is not in the abstract, so feasibility is pending."
    )
    cases.append({
        "id": "D7",
        "citation": "Alkemper et al., ChemElectroChem 2026, 13, e70341",
        "doi": "10.1002/celc.70341",
        "reaction": "oxygen evolution reaction (acidic)",
        "catalyst": "Ir oxide",
        "verified": {
            "frequency_Hz": None,
            "potentials_text": "square-wave potential; optimized parameters in SI",
            "delta_E_V": None,
            "reported_gain_text": "OER activity enhancement up to 480%; operando "
                                  "NEXAFS + DFT microkinetics attributed to surface "
                                  "deprotonation and decoupling mechanism",
            "reported_gain_percent": 480.0,
            "reported_gain_factor_interpretations": {
                "if_increase_by_percent": 1.0 + 4.80,
                "if_percent_of_baseline": 4.80,
            },
            "source_note": "abstract gives 480%; frequency/window pending original/SI",
        },
        "assumed_or_derived": {
            "n_tot": {"value": 4, "basis": "OER (4 e-)", "is_assumption": False},
            "E_thermo_V": {"value": 1.23, "basis": "water oxidation thermodynamics",
                           "is_assumption": False},
            "E_cell_V": {"value": 1.53, "basis": "illustrative 1.23+0.30 V",
                         "is_assumption": True},
            "delta_E_V": {"value": 0.5, "basis": "illustrative assumption pending SI",
                          "is_assumption": True},
            "J_max_s-1": {"value": 1.0, "basis": "illustrative assumption pending SI",
                          "is_assumption": True},
            "C_dl_uF_cm2": {"value": DEFAULT_CDL_SPECIFIC_UF_CM2,
                            "band": list(DEFAULT_CDL_BAND_UF_CM2),
                            "basis": "explicit sensitivity band 10-40 uF/cm^2",
                            "is_assumption": True},
        },
        "no_go_diagnosis": {
            "verdict": "exceeds_static_mixing_bound",
            "observed_gain_factor": 1.0 + 4.80,
            "observed_gain_note": "reported as up to 480% enhancement; either "
                                  "reading (4.8x or 5.8x) exceeds static",
            "static_baseline": "static OER activity (1x)",
            "reasoning": (
                "A 480% activity enhancement over static exceeds the static mixing "
                "bound and the pure-potential fixed-G0 unicyclic No-Go if it is an "
                "intrinsic TOF enhancement. The authors attribute it to surface "
                "deprotonation coverage and a decoupled mechanism, i.e. "
                "surface-state/binding-energy modulation outside fixed-G0 pure "
                "potential control."
            ),
            "mechanisms_outside_model": [
                "surface deprotonation coverage",
                "decoupled OER mechanism / surface-state modulation",
            ],
        },
        "d2_feasibility": d7_d2,
    })

    # ------------------------------------------------------------------
    # D8: Wu et al. ACS Appl. Mater. Interfaces 2026 (CuMn) + Huang 2023 (RuIn3/C)
    # ------------------------------------------------------------------
    pcap_d8_huang = p_cap_band(0.7, 1.0 / 4.5)
    cases.append({
        "id": "D8",
        "citation": "Wu et al., ACS Appl. Mater. Interfaces 2026, 18, 10016-10024; "
                    "related open-access Huang et al., Nat. Commun. 2023, 14, 7368",
        "doi": "10.1021/acsami.5c25634",
        "related_doi": "10.1038/s41467-023-43179-1",
        "reaction": "nitrate reduction to ammonia (NRA)",
        "catalyst": "CuMn alloy (Wu 2026); RuIn3/C (Huang 2023)",
        "verified": {
            "reported_gain_text": "Wu 2026: FE 94.03% (1.42x static), yield 2.10x; "
                                  "Huang 2023: FE 97.6% vs 65.8%, yield 2.45x",
            "wu_2026": {
                "frequency_Hz": 1.0 / 6.0,
                "pulse_durations_s": {"less_negative": 2.0, "more_negative": 4.0},
                "duty_more_negative": 4.0 / 6.0,
                "potentials_text": "not reported in abstract",
                "delta_E_V": None,
                "reported_FE_percent": 94.03,
                "reported_yield_mg_h_cm2": 9.13,
                "reported_gain_factors": {"FE": 1.42, "yield": 2.10,
                                          "FE_at_2000ppm": 1.73},
                "FE_at_2000ppm_percent": 66.32,
                "source_note": "abstract gives core values; voltage window not in report",
            },
            "huang_2023_open_access": {
                "frequency_Hz": 1.0 / 4.5,
                "pulse_durations_s": {"t_cathodic": 4.0, "t_anodic": 0.5},
                "potentials_text": "Ec=-0.1 V, Ea=+0.6 V vs RHE "
                                   "(optimal energy efficiency at Ec=0 V variant)",
                "delta_E_V": 0.7,
                "reported_FE_percent": 97.6,
                "reported_FE_static_percent": 65.8,
                "reported_yield_mmol_h_mgRu": 2.7,
                "reported_yield_static_mmol_h_mgRu": 1.1,
                "reported_conversion_percent": 96.4,
                "reported_conversion_static_percent": 54.1,
                "reported_gain_factors": {"FE": 97.6 / 65.8,
                                          "yield": 2.7 / 1.1,
                                          "conversion": 96.4 / 54.1},
                "source_note": "open-access full text (PMC10645723)",
            },
        },
        "assumed_or_derived": {
            "n_tot": {"value": 8,
                      "basis": "NO3- -> NH3 (N +5 to -3, 8 e-)",
                      "is_assumption": False},
            "E_thermo_V": {"value": None,
                           "basis": "not reported in the abstract/report",
                           "is_assumption": False},
            "E_cell_V": {"value": None,
                         "basis": "not reported in the abstract/report",
                         "is_assumption": False},
            "J_max_s-1": {"value": None,
                          "basis": "not reported in the abstract/report",
                          "is_assumption": False},
            "C_dl_uF_cm2": {"value": DEFAULT_CDL_SPECIFIC_UF_CM2,
                            "band": list(DEFAULT_CDL_BAND_UF_CM2),
                            "basis": "explicit sensitivity band 10-40 uF/cm^2",
                            "is_assumption": True},
        },
        "no_go_diagnosis": {
            "verdict": "exceeds_static_mixing_bound",
            "observed_gain_factors": {"Wu2026_FE": 1.42, "Wu2026_yield": 2.10,
                                      "Huang2023_FE": 97.6 / 65.8,
                                      "Huang2023_yield": 2.7 / 1.1},
            "static_baseline": "static FE/yield reported: Wu 2026 (1.42x/2.10x), "
                               "Huang 2023 static FE 65.8%, yield 1.1 mmol h^-1 mg_Ru^-1",
            "reasoning": (
                "Both the CuMn asymmetric pulse (Wu 2026: FE 94.03%, 1.42x static; "
                "yield 2.10x static) and the RuIn3/C pulse (Huang 2023: FE 97.6% vs "
                "65.8%, yield 2.45x) exceed the reported static baselines and the "
                "static mixing bound for total FE/rate. Mechanisms attributed to "
                "local microenvironment optimization (NO3- coverage, nitrogen "
                "intermediates, HER suppression) and mass transport, outside the "
                "unicyclic pure-potential fixed-G0 model."
            ),
            "mechanisms_outside_model": [
                "local microenvironment / NO3- coverage and intermediate accumulation",
                "HER suppression by adsorbate competition",
                "mass transport under asymmetric pulse",
            ],
        },
        "d2_feasibility": {
            "status": "partial_verified_parameters_missing_for_fmax",
            "missing_parameters": ["E_thermo_V", "E_cell_V", "J_max_s-1"],
            "eps_t_rows": None,
            "f_exp_Hz": {"Wu_2026": 1.0 / 6.0, "Huang_2023": 1.0 / 4.5},
            "verified_delta_E_V": {"Wu_2026": None, "Huang_2023": 0.7},
            "capacitive_power_per_site": {"Huang_2023": pcap_d8_huang},
            "feasibility_condition": (
                "f <= f_max(eps_t) requires e*n_tot*J_max*(E_thermo/eps_t - E_cell) "
                ">= C_dl*DeltaE^2*f_exp. For Huang 2023 (f=0.2222 Hz, DeltaE=0.7 V) "
                "P_cap is given; Wu 2026 DeltaE is not public."
            ),
            "notes": "n_tot=8 from stoichiometry; E_thermo/E_cell/J_max not public.",
        },
    })

    atlas = {
        "title": "D1-D8 pulsed electrocatalysis experimental atlas",
        "date": "2026-12-22",
        "data_policy": {
            "verified": "abstract or open-access full-text values, or direct "
                        "stoichiometric/standard-thermodynamic constants",
            "assumed": "explicitly labelled illustrative assumptions for sensitivity; "
                       "never presented as measured values",
            "C_dl_band_uF_cm2": list(DEFAULT_CDL_BAND_UF_CM2),
            "C_dl_nominal_uF_cm2": DEFAULT_CDL_SPECIFIC_UF_CM2,
            "site_density_cm-2": DEFAULT_SITE_DENSITY_CM2,
        },
        "cases": cases,
    }
    # Summary counts
    verdicts = {}
    statuses = {}
    for c in cases:
        v = c["no_go_diagnosis"]["verdict"]
        verdicts[v] = verdicts.get(v, 0) + 1
        s = c["d2_feasibility"]["status"]
        statuses[s] = statuses.get(s, 0) + 1
    atlas["summary"] = {
        "n_cases": len(cases),
        "no_go_verdict_counts": verdicts,
        "d2_status_counts": statuses,
        "cases_with_quantitative_d2_rows": [
            c["id"] for c in cases
            if c["d2_feasibility"].get("eps_t_rows") is not None
        ],
    }
    return atlas


def write_csv(atlas: dict, path: Path) -> None:
    keys = [
        "id", "citation", "doi", "reaction", "catalyst",
        "f_exp_Hz", "duty", "delta_E_V", "n_tot", "E_thermo_V", "E_cell_V",
        "J_max_s-1", "eps_t", "f_max_Hz_nominal", "C_dl_nominal_uF_cm2",
        "f_max_Hz_Cdl_low", "f_max_Hz_Cdl_high", "feasible_at_f_exp_nominal",
        "feasibility_across_Cdl_band", "no_go_verdict", "d2_status",
        "assumptions_note",
    ]
    with open(path, "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(keys)
        for c in atlas["cases"]:
            d2 = c["d2_feasibility"]
            ver = c["verified"]
            f_exp = d2.get("f_exp_Hz", ver.get("frequency_Hz"))
            if isinstance(f_exp, dict):
                f_exp = json.dumps(f_exp)
            delta_E = ver.get("delta_E_V")
            assumed = c.get("assumed_or_derived", {})
            n_tot = assumed.get("n_tot", {}).get("value")
            E_th = assumed.get("E_thermo_V", {}).get("value")
            E_cell = assumed.get("E_cell_V", {}).get("value")
            J_max = assumed.get("J_max_s-1", {}).get("value")
            note = d2.get("assumptions_note") or d2.get("notes", "")
            if d2.get("eps_t_rows"):
                for r in d2["eps_t_rows"]:
                    band = r["f_max_Hz_Cdl_band"]
                    w.writerow([
                        c["id"], c["citation"], c["doi"], c["reaction"], c["catalyst"],
                        f_exp, ver.get("duty"), delta_E, n_tot, E_th, E_cell, J_max,
                        r["eps_t"], f"{r['f_max_Hz_nominal']:.6g}",
                        r["C_dl_nominal_uF_cm2"], f"{band[0]:.6g}", f"{band[1]:.6g}",
                        r["feasible_at_f_exp_nominal"],
                        r["feasibility_across_Cdl_band"],
                        c["no_go_diagnosis"]["verdict"], d2["status"], note,
                    ])
            else:
                w.writerow([
                    c["id"], c["citation"], c["doi"], c["reaction"], c["catalyst"],
                    f_exp, ver.get("duty"), delta_E, n_tot, E_th, E_cell, J_max,
                    "", "", DEFAULT_CDL_SPECIFIC_UF_CM2, "", "", "", "",
                    c["no_go_diagnosis"]["verdict"], d2["status"], note,
                ])


def build_report_markdown(atlas: dict, co2rr_scan: dict | None = None) -> str:
    lines = []
    lines.append("# Dynamic / pulsed electrocatalysis atlas report")
    lines.append("")
    lines.append("- Date: 2026-12-22 (Asia/Shanghai)")
    lines.append("- Package: `studies/dynamic-electrocatalysis/tools/dynamic_electrocatalysis/`")
    lines.append("- Scope: D1-D8 public experimental systems mapped to (1) the "
                 "pure-potential No-Go / static mixing bound and (2) the D2 "
                 "electrolyzer efficiency cutoff with a C_dl sensitivity band.")
    lines.append("")
    lines.append("## Data honesty policy")
    lines.append("")
    lines.append("- **verified**: reported in the abstract or open-access full text "
                 "(source recorded), or a direct stoichiometric / standard-thermodynamic "
                 "constant.")
    lines.append("- **assumed / illustrative**: not publicly reported; explicitly "
                 "labelled assumptions used only for sensitivity calculations.")
    lines.append("- Missing public parameters are recorded as `null` with the missing "
                 "field list; no experimental value is invented.")
    lines.append("- Default C_dl band: 10-40 uF/cm^2 (nominal 20 uF/cm^2, "
                 "1e15 sites/cm^2 -> 2e-20 F/site).")
    lines.append("")
    lines.append("## Summary")
    lines.append("")
    lines.append(f"- Cases: {atlas['summary']['n_cases']}")
    lines.append(f"- No-Go verdict counts: `{json.dumps(atlas['summary']['no_go_verdict_counts'])}`")
    lines.append(f"- D2 status counts: `{json.dumps(atlas['summary']['d2_status_counts'])}`")
    lines.append(f"- Cases with quantitative D2 rows: "
                 f"{', '.join(atlas['summary']['cases_with_quantitative_d2_rows'])}")
    lines.append("")
    lines.append("## D1-D8 mapping table")
    lines.append("")
    lines.append("| ID | Reaction / catalyst | f_exp (Hz) | ΔE (V) | Reported gain | "
                 "No-Go verdict | D2 status (eps_t=0.5, nominal / C_dl band) |")
    lines.append("|---|---|---:|---:|---|---|---|")
    for c in atlas["cases"]:
        ver = c["verified"]
        d2 = c["d2_feasibility"]
        f = ver.get("frequency_Hz")
        if f is None and isinstance(d2.get("f_exp_Hz"), dict):
            f = d2["f_exp_Hz"]
        if isinstance(f, dict):
            f_txt = ", ".join(f"{k}={v:.4g}" for k, v in f.items())
        elif f is None:
            f_txt = "pending SI"
        else:
            f_txt = f"{f:.4g}"
        dE = ver.get("delta_E_V")
        if dE is None and isinstance(d2.get("verified_delta_E_V"), dict):
            dE = d2["verified_delta_E_V"].get("Huang_2023")
        dE_txt = f"{dE:.3g}" if isinstance(dE, (int, float)) else "pending/none"
        gain = ver.get("reported_gain_text") or ver.get("reported_gain_percent")
        if gain is None:
            gain = "not in abstract (qualitative)"
        elif isinstance(gain, (int, float)):
            gain = f"{gain}%"
        row = None
        if d2.get("eps_t_rows"):
            row = next(r for r in d2["eps_t_rows"] if abs(r["eps_t"] - 0.5) < 1e-9)
        if row:
            band = row["f_max_Hz_Cdl_band"]
            d2_txt = (f"f_max={row['f_max_Hz_nominal']:.3g} Hz; band "
                      f"[{band[0]:.3g}, {band[1]:.3g}] Hz; "
                      f"feasible={row['feasible_at_f_exp_nominal']}")
        else:
            d2_txt = d2["status"]
        lines.append(f"| {c['id']} | {c['reaction']} / {c['catalyst']} | {f_txt} | "
                     f"{dE_txt} | {gain} | {c['no_go_diagnosis']['verdict']} | {d2_txt} |")
    lines.append("")
    lines.append("## Per-case details")
    lines.append("")
    for c in atlas["cases"]:
        lines.append(f"### {c['id']} — {c['reaction']} on {c['catalyst']}")
        lines.append("")
        lines.append(f"- Citation: {c['citation']} (DOI `{c['doi']}`)")
        lines.append(f"- No-Go verdict: **{c['no_go_diagnosis']['verdict']}**")
        lines.append(f"- Reasoning: {c['no_go_diagnosis']['reasoning']}")
        d2 = c["d2_feasibility"]
        lines.append(f"- D2 status: **{d2['status']}**")
        if d2.get("missing_parameters"):
            lines.append(f"- Missing public parameters: {', '.join(d2['missing_parameters'])}")
        if d2.get("eps_t_rows"):
            for r in d2["eps_t_rows"]:
                band = r["f_max_Hz_Cdl_band"]
                lines.append(
                    f"  - eps_t={r['eps_t']}: f_max={r['f_max_Hz_nominal']:.4g} Hz "
                    f"(bracket {r['bracket_V']:.4f} V), C_dl band "
                    f"[{band[0]:.4g}, {band[1]:.4g}] Hz, "
                    f"feasible at f_exp={r['feasible_at_f_exp_nominal']} "
                    f"({r['feasibility_across_Cdl_band']})"
                    + (f", C_dl_max={r['max_C_dl_uF_cm2_for_feasibility']:.3g} uF/cm^2"
                       if r.get("max_C_dl_uF_cm2_for_feasibility") else "")
                )
        if d2.get("capacitive_power_per_site"):
            lines.append(f"- Capacitive power per site (C_dl band): "
                         f"`{json.dumps(d2['capacitive_power_per_site'])}`")
        note = d2.get("assumptions_note") or d2.get("notes")
        if note:
            lines.append(f"- Notes: {note}")
        lines.append("")
    if co2rr_scan is not None:
        lines.append("## CO2RR/HER 5-species periodic shooting scan")
        lines.append("")
        lines.append(f"- Grid: {len(co2rr_scan['freqs_Hz'])} frequencies "
                     f"({min(co2rr_scan['freqs_Hz']):.3g}-{max(co2rr_scan['freqs_Hz']):.3g} Hz) "
                     f"× {len(co2rr_scan['deltas'])} duties")
        lines.append(f"- eta1={co2rr_scan['eta1']} V, eta2={co2rr_scan['eta2']} V; "
                     f"full CO2RRBVParams witness recorded in `co2rr_periodic_scan.json`")
        lines.append(f"- Static window max FE: {co2rr_scan['FE_static_max_window']:.6f} "
                     f"(at eta={co2rr_scan['eta_static_max']:.6f} V)")
        lines.append(f"- Fast-limit FE at delta=0.5: "
                     f"{co2rr_scan['FE_fast_at_delta_0p5']:.6f}; slow-limit FE: "
                     f"{co2rr_scan['FE_slow_at_delta_0p5']:.6f}")
        bp = co2rr_scan["best_point"]
        lines.append(f"- Best grid point: FE={bp['FE_CO2RR']:.6f} at "
                     f"delta={bp['delta']:.3f}, f_sw={bp['f_sw_Hz']:.4g} Hz "
                     f"(gain over static window max "
                     f"{bp['gain_over_static_window_max']:.4f}x)")
        ff = co2rr_scan.get("finite_frequency_check", {})
        lines.append(f"- Finite-frequency check: FE_best / FE_fast at best duty = "
                     f"{ff.get('ratio_best_over_fast')}; exceeds fast limit = "
                     f"{ff.get('exceeds_fast_limit_at_best_duty')}; exceeds static "
                     f"window max = {ff.get('exceeds_static_window_max')}")
        lines.append(f"- Max periodic residual over the grid: "
                     f"{co2rr_scan['max_periodicity_residual']:.3e}; all converged: "
                     f"{co2rr_scan['all_converged']}")
        val = co2rr_scan.get("validation", {})
        if val:
            lines.append("- Validation: fast-limit (T=1e-6) abs diff = "
                         f"{val['fast_limit_T_1e-6']['abs_diff']:.3e}; slow-limit "
                         f"(T=1e6) abs diff = {val['slow_limit_T_1e6']['abs_diff']:.3e}; "
                         f"best-point BDF residual = "
                         f"{val['best_point_bdf']['periodicity_residual_bdf']:.3e}; "
                         f"best-point Radau residual = "
                         f"{val['best_point_radau']['periodicity_residual_radau']:.3e}; "
                         f"BDF subgrid max residual = "
                         f"{val['bdf_subgrid_check']['max_periodicity_residual_bdf']:.3e}")
        lines.append("")
    lines.append("## Figures")
    lines.append("")
    lines.append("- `fig1_envelope_vs_resonance.png/.pdf`: pure-potential No-Go vs "
                 "Dauenhauer binding-energy resonance (2-step and 3-step static top, "
                 "slow/fast limits, frequency response, Theorem U envelope).")
    lines.append("- `fig2_d2_capacitive_atlas.png/.pdf`: D2 cutoff boundaries in the "
                 "(DeltaE, f) plane with D1/D2/D5/D6/D8 working points and C_dl band.")
    lines.append("- `fig3_co2rr_her_selectivity_map.png/.pdf`: 5D CO2RR/HER periodic "
                 "shooting frequency/duty Faradaic-efficiency gain map.")
    lines.append("")
    return "\n".join(lines)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Build the D1-D8 experimental atlas.")
    parser.add_argument("--output-dir", type=str, default=str(Path.cwd() / "exp_benchmark"))
    parser.add_argument("--co2rr-scan", type=str, default=None,
                        help="optional path to co2rr_periodic_scan.json for the report")
    args = parser.parse_args(argv)
    out = Path(args.output_dir)
    out.mkdir(parents=True, exist_ok=True)
    atlas = build_atlas()
    with open(out / "atlas_results.json", "w", encoding="utf-8") as fh:
        json.dump(atlas, fh, indent=2, ensure_ascii=False)
    write_csv(atlas, out / "atlas_results.csv")
    scan = None
    if args.co2rr_scan and Path(args.co2rr_scan).is_file():
        with open(args.co2rr_scan, encoding="utf-8") as fh:
            scan = json.load(fh)
    with open(out / "atlas_report.md", "w", encoding="utf-8") as fh:
        fh.write(build_report_markdown(atlas, scan))
    print(f"wrote {out / 'atlas_results.json'}, {out / 'atlas_results.csv'}, "
          f"{out / 'atlas_report.md'}")
    for c in atlas["cases"]:
        d2 = c["d2_feasibility"]
        row = None
        if d2.get("eps_t_rows"):
            row = next((r for r in d2["eps_t_rows"] if abs(r["eps_t"] - 0.5) < 1e-9), None)
        print(f"  {c['id']}: no_go={c['no_go_diagnosis']['verdict']}; "
              f"d2_status={d2['status']}"
              + (f"; f_max(0.5)={row['f_max_Hz_nominal']:.3g} Hz" if row else ""))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
