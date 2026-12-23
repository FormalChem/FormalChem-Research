"""Dynamic / pulsed electrocatalysis bounds, microkinetic models and design rules.

This package implements the analytical bounds and numerical tools of the
v2 dynamic-electrocatalysis blueprint:

* ``bounds.py``: Theorem U (universal dynamic envelope bound), Corollary 1
  (pure-potential No-Go), Corollary 2 (Dauenhauer binding-energy modulation
  envelope and two-step closed form), A2 convexity threshold, D2 electrolyzer
  efficiency cutoff frequency and galvanic cutoff, plus the unicyclic
  microkinetic model (mirror of ``ElectrocatalysisGlobalLimits/Core.lean``).
* ``co2rr_periodic.py``: periodic shooting solver for the 5-species, 7-step
  CO2RR/HER network (mirror of ``NonlinearCO2RR.lean``) and frequency/duty/
  potential-window scans.
* ``pulsed_design_calculator.py``: command-line design calculator for
  experimental electrochemists.
* ``exp_atlas.py``: mapping of the D1-D8 public experimental systems to the
  No-Go diagnosis and D2 capacitive feasibility boundaries.
* ``figures.py``: publication-quality figures (300 dpi PNG + vector PDF).

Dependencies: Python standard library, numpy, scipy, matplotlib. CPU only.
"""

from .bounds import (
    E_CHARGE,
    DEFAULT_CDL_SPECIFIC_UF_CM2,
    DEFAULT_SITE_DENSITY_CM2,
    cdl_site_from_specific,
    christiansen_denom,
    unicyclic_net_flux,
    unicyclic_steady,
    rates_from_G,
    rates_from_dG,
    theorem_u_envelope_bound,
    sabatier_ceiling,
    sabatier_het_global_ceiling,
    corollary1_pure_potential_bound,
    two_step_lsr_closed_form_envelope,
    binding_energy_envelope_bound,
    a2_g,
    a2_u_c,
    a2_fast_limit_analysis,
    d2_f_max,
    d2_f_max_galvanic,
    d2_efficiency,
    periodic_average_flux_square,
)

__all__ = [
    "E_CHARGE",
    "DEFAULT_CDL_SPECIFIC_UF_CM2",
    "DEFAULT_SITE_DENSITY_CM2",
    "cdl_site_from_specific",
    "christiansen_denom",
    "unicyclic_net_flux",
    "unicyclic_steady",
    "rates_from_G",
    "rates_from_dG",
    "theorem_u_envelope_bound",
    "sabatier_ceiling",
    "sabatier_het_global_ceiling",
    "corollary1_pure_potential_bound",
    "two_step_lsr_closed_form_envelope",
    "binding_energy_envelope_bound",
    "a2_g",
    "a2_u_c",
    "a2_fast_limit_analysis",
    "d2_f_max",
    "d2_f_max_galvanic",
    "d2_efficiency",
    "periodic_average_flux_square",
]
