"""Pulsed-electrocatalysis design calculator (command-line tool).

Usage (from the repository root)::

    PYTHONPATH=studies/dynamic-electrocatalysis/tools python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator --help
    PYTHONPATH=studies/dynamic-electrocatalysis/tools python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator \
        --n-tot 12 --E-thermo 1.15 --E-cell 1.6 --delta-E 1.6 \
        --J-max 1 --C-dl 20 --eps-t 0.5 --alpha 0.5 \
        --eta-low 0.1225 --eta-high 0.2708 --duty 0.5822 --f 0.5 --A-x 0.1

Alternatively run from ``studies/dynamic-electrocatalysis/tools``::

    python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator --help

Outputs four sections for an experimentalist:

(a) Pure-potential pulse No-Go diagnosis: whether a pure potential pulse can
    exceed the static ceiling at ``eta_max`` (it cannot under the unicyclic
    single-site linear-BV fixed-G0 assumptions), plus a physical-mechanism
    checklist for enhancements observed outside those assumptions.
(b) A2 equal-alpha fast-pulse Jensen gain/loss relative to the mean potential,
    with the convexity threshold ``u_c = 2 ln((1-alpha)/alpha)``.
(c) D2 electrolyzer efficiency cutoff frequency ``f_max(eps_t)`` with the
    C_dl sensitivity band, capacitive loss share, and galvanic cutoff.
(d) Theorem U binding-energy-modulation (Dauenhauer) super-volcano
    amplification upper bound for a given amplitude ``A_x``.

All numbers are model outputs for the supplied parameters; no experimental
values are invented.  The default parameters are the illustrative D2 (JACS
2021 Cu CO2RR) example from the v2 blueprint and are labelled as such.
"""

from __future__ import annotations

import argparse
import json
import math
import sys

import numpy as np

from .bounds import (
    DEFAULT_CDL_BAND_UF_CM2,
    DEFAULT_CDL_SPECIFIC_UF_CM2,
    DEFAULT_SITE_DENSITY_CM2,
    a2_fast_limit_analysis,
    a2_g,
    a2_u_c,
    binding_energy_envelope_bound,
    cdl_site_from_specific,
    corollary1_pure_potential_bound,
    d2_efficiency,
    d2_f_max,
    d2_f_max_cdl_band,
    d2_f_max_galvanic,
    rates_from_G,
    sabatier_ceiling,
    two_step_lsr_closed_form_envelope,
    unicyclic_net_flux,
)

F_OVER_RT_298 = 96485.33212 / (8.314462618 * 298.15)  # ~38.9217 V^-1


def f_therm_from_temperature(T_K: float) -> float:
    if T_K <= 0:
        raise ValueError("temperature must be positive")
    return 96485.33212 / (8.314462618 * T_K)


def _fmt(x, nd=4):
    if x is None:
        return "n/a"
    if isinstance(x, (int, float)):
        if x == 0:
            return "0"
        if abs(x) >= 1e4 or abs(x) < 1e-3:
            return f"{x:.{nd}e}"
        return f"{x:.{nd}f}"
    return str(x)


def build_report(args) -> dict:
    f_th = args.f_therm if args.f_therm is not None else f_therm_from_temperature(args.temperature)
    eta_low, eta_high = float(args.eta_low), float(args.eta_high)
    eta_max = max(eta_low, eta_high)
    delta = float(args.duty)
    alpha = float(args.alpha)
    beta = float(args.beta)
    nu, Ea = float(args.nu), float(args.Ea)

    # ------------------------------------------------------------------
    # (a) Pure-potential pulse No-Go
    # ------------------------------------------------------------------
    u_low, u_high = f_th * eta_low, f_th * eta_high
    # Equal-alpha 2-step unicyclic reference with G0 = (0, 0)
    G0 = np.zeros(2)
    alpha_vec = np.array([alpha, alpha])
    nu_vec = np.array([nu, nu])
    Ea_vec = np.array([Ea, Ea])
    n_vec = np.ones(2)
    cor1 = corollary1_pure_potential_bound(
        G0, Ea_vec, alpha_vec, nu_vec, n_vec, beta, f_th, eta_max)
    kp_hi, km_hi = rates_from_G(G0, Ea_vec, alpha_vec, nu_vec, n_vec, beta, f_th, eta_max)
    J_ss_eta_max = unicyclic_net_flux(kp_hi, km_hi)
    sab_ceiling = sabatier_ceiling(alpha, eta_max, nu_vec, Ea_vec, beta, f_th)
    # A2 fast-limit upper bound at the pulse duty (strictly 0 < alpha < 1)
    if 0.0 < alpha < 1.0:
        a2 = a2_fast_limit_analysis(alpha, u_low, u_high, delta,
                                    nu=nu_vec, Ea=Ea_vec, beta=beta)
        fast_upper = a2.get("max_G0_fast_upper_bound")
    else:
        a2 = {
            "alpha": float(alpha),
            "u1": float(u_low),
            "u2": float(u_high),
            "delta": float(delta),
            "u_bar": float(delta * u_low + (1.0 - delta) * u_high),
            "u_eff": float("nan"),
            "Phi": float("nan"),
            "E_g": float("nan"),
            "g_u_bar": float("nan"),
            "jensen_gain_ratio": None,
            "u_c": None,
            "domain_ok": False,
            "jensen_regime": "out_of_domain",
            "max_G0_upper_bound_coeff": float("nan"),
            "max_G0_equality_condition": "endpoint alpha in {0,1}: strict A2 statement does not apply",
        }
        fast_upper = None
    # Slow-limit static flux at the two endpoints (for the equal-alpha 2-step)
    J1 = unicyclic_net_flux(*rates_from_G(G0, Ea_vec, alpha_vec, nu_vec, n_vec,
                                          beta, f_th, eta_low))
    J2 = unicyclic_net_flux(*rates_from_G(G0, Ea_vec, alpha_vec, nu_vec, n_vec,
                                          beta, f_th, eta_high))
    J_slow = delta * J1 + (1.0 - delta) * J2

    no_go = {
        "assumptions": [
            "unicyclic single-site m-step Langmuir model with fixed G0",
            "linear Butler-Volmer / BEP rates with n_i = 1 and 0 < alpha_i < 1",
            "periodic potential waveform with eta(t) <= eta_max",
            "eta_max > 0",
        ],
        "eta_max_V": eta_max,
        "u_max": f_th * eta_max,
        "J_static_at_eta_max": float(J_ss_eta_max),
        "sabatier_ceiling_at_eta_max": float(sab_ceiling),
        "A2_fast_limit_max_G0_upper_bound": float(fast_upper) if fast_upper is not None else None,
        "slow_limit_flux": float(J_slow),
        "can_pure_potential_exceed_static_ceiling_at_eta_max": False,
        "corollary1_bound": cor1["bound"],
        "no_go_statement": (
            "Under these assumptions any periodic eta(t) <= eta_max has "
            "Jbar <= p.flux(eta_max) <= static Sabatier/heterogeneous ceiling. "
            "Pure potential modulation with fixed binding energies cannot exceed "
            "the static value at the most positive potential eta_max; it can only "
            "beat the static value at the time-averaged potential eta_bar when "
            "J_ss is convex on the pulse range."
        ),
        "mechanism_checklist_if_enhancement_observed": [
            "Binding-energy modulation DeltaG_i(t) (Dauenhauer surface resonance; see section d)",
            "Coverage-dependent barriers / Frumkin lateral interactions / non-ideal adsorption",
            "Nonlinear or bimolecular steps (e.g. CO-CO dimerization k2*c^2) or multi-site ensembles",
            "Mass transport / local pH / CO2 replenishment / bubble and electrolyte effects",
            "Surface reconstruction, roughening, oxidation-reduction or deprotonation",
            "Non-ideal potential transients (RC, iR drop, waveform distortion) or reference/area normalization",
            "Selectivity (FE) shifts or transient cathodic-segment FE rather than full-cycle total TOF",
        ],
    }

    # ------------------------------------------------------------------
    # (b) A2 gain / loss
    # ------------------------------------------------------------------
    u_c = a2_u_c(alpha) if 0.0 < alpha < 1.0 else None
    if 0.0 < alpha < 1.0:
        convex_interval = (max(u_c, 0.0), "infinity")
        pulse_in_concave = bool(alpha < 0.5 and min(u_low, u_high) < u_c)
        if not a2["domain_ok"]:
            regime_text = "out of A2 domain (requires u(t) >= 0 and u_eff > 0): no gain/loss verdict"
        elif alpha >= 0.5:
            regime_text = "positive half-line convex: Jensen gain expected"
        elif max(u_low, u_high) <= u_c:
            regime_text = "pulse entirely in concave region (0, u_c): Jensen loss expected"
        elif min(u_low, u_high) >= u_c:
            regime_text = "pulse entirely in convex region (u_c, inf): Jensen gain expected"
        else:
            regime_text = "pulse straddles u_c: compare E[g(u)] with g(u_bar) numerically"
    else:
        convex_interval = None
        pulse_in_concave = None
        regime_text = "endpoint alpha in {0,1}: strict A2 statement does not apply"
    a2_section = dict(a2)
    a2_section.update({
        "u_low": u_low,
        "u_high": u_high,
        "u_c": u_c,
        "convex_region_u_gt": convex_interval,
        "pulse_touches_concave_region": pulse_in_concave,
        "regime_text": regime_text,
        "jensen_gain_percent": (
            100.0 * (a2["jensen_gain_ratio"] - 1.0)
            if a2.get("jensen_gain_ratio") is not None else None),
    })

    # ------------------------------------------------------------------
    # (c) D2 electrolyzer efficiency cutoff
    # ------------------------------------------------------------------
    C_dl_site = cdl_site_from_specific(args.C_dl, args.site_density)
    d2 = d2_f_max(args.n_tot, args.J_max, args.E_thermo, args.E_cell,
                  args.eps_t, args.delta_E, C_dl=C_dl_site)
    band = d2_f_max_cdl_band(
        args.n_tot, args.J_max, args.E_thermo, args.E_cell,
        args.eps_t, args.delta_E,
        cdl_band_uF_cm2=(args.cdl_band_low, args.cdl_band_high),
        site_density_cm2=args.site_density)
    # At the operating frequency and J = J_max (upper-bound TOF), compute epsilon
    # and capacitive share.
    op = d2_efficiency(args.J_max, args.n_tot, args.E_thermo, args.E_cell,
                       args.delta_E, args.f, C_dl=C_dl_site)
    feasible_at_f = bool(args.f <= d2["f_max_Hz"] and d2["target_achievable_with_zero_cap_loss"])
    galv = d2_f_max_galvanic(args.n_tot, args.J_max, args.E_thermo,
                             max(args.E_cell - args.E_thermo, 0.0),
                             args.delta_E, C_dl=C_dl_site)
    d2_section = {
        "inputs": {
            "n_tot": args.n_tot, "E_thermo_V": args.E_thermo,
            "E_cell_V": args.E_cell, "delta_E_V": args.delta_E,
            "J_max_s-1": args.J_max, "C_dl_uF_cm2": args.C_dl,
            "site_density_cm-2": args.site_density,
            "C_dl_site_F": C_dl_site, "eps_t": args.eps_t,
            "f_exp_Hz": args.f,
        },
        "f_max": d2,
        "f_max_Cdl_band": band,
        "feasible_at_f_exp": feasible_at_f,
        "operating_point_at_J_max": op,
        "galvanic_mode_with_eta_bar_from_E_cell": galv,
        "model_assumptions": [
            "ideal capacitive double layer C_dl per active site",
            "two-level step-voltage square wave, peak-to-peak Delta E",
            "ideal step voltage source without energy recovery: P_cap = C_dl*(Delta E)^2*f",
            "epsilon = e*n_tot*J*E_thermo / (e*n_tot*J*E_cell + P_cap)",
            "epsilon >= eps_t requires f <= f_max(eps_t); no net-efficiency<0 claim",
        ],
    }

    # ------------------------------------------------------------------
    # (d) Binding-energy resonance Theorem U upper bound
    # ------------------------------------------------------------------
    eta_base = args.eta_base if args.eta_base is not None else 0.5 * (eta_low + eta_high)
    u_base = f_th * eta_base
    A_x = float(args.A_x)
    cf = two_step_lsr_closed_form_envelope(alpha, nu, Ea, beta, u_base, A_x, x_c=0.0)
    # General m=2 envelope with dG_min = (-A_x, -A_x) (dG=(x,-x), x in [-A_x,A_x])
    env_gen = binding_energy_envelope_bound(
        [alpha, alpha], [nu, nu], [Ea, Ea], beta, u_base,
        [-A_x, -A_x], n=1.0)
    static_volcano = 0.5 * nu * math.exp(-beta * Ea) * float(a2_g(u_base, alpha))
    # Static top over the binding-energy interval x in [-A_x, A_x] (equal prefactors -> x=0)
    # A0 = nu*exp(-beta*Ea)
    resonance_section = {
        "inputs": {
            "alpha": alpha, "beta": beta, "nu": nu, "Ea": Ea,
            "eta_base_V": eta_base, "u_base": u_base, "A_x": A_x,
        },
        "two_step_closed_form": cf,
        "general_envelope_check": env_gen["envelope_bound"],
        "closed_form_vs_general_abs_diff": float(
            abs(cf["value_general"] - env_gen["envelope_bound"])),
        "static_volcano_at_u_base": static_volcano,
        "amplification_upper_bound_over_static_volcano": cf[
            "max_amplification_over_static_volcano"],
        "envelope_over_static_volcano": (
            cf["value_general"] / static_volcano if static_volcano != 0 else None),
        "interpretation": (
            "Theorem U bound for two-step equal-alpha LSR binding-energy "
            "modulation: Jbar <= (A0/2)[exp(alpha(u+beta*A_x)) - "
            "exp(-(1-alpha)(u+beta*A_x))]. This is a safe upper bound, not a "
            "tight prediction of the periodic orbit."
        ),
    }

    return {
        "tool": "pulsed_design_calculator",
        "model": "v2 dynamic electrocatalysis blueprint",
        "parameters_echo": {
            "f_therm_V^-1": f_th,
            "temperature_K": args.temperature,
            "note": "defaults are the illustrative D2 (JACS 2021 Cu CO2RR) "
                    "example from the v2 blueprint; not fitted experimental values",
        },
        "section_a_pure_potential_no_go": no_go,
        "section_b_a2_gain_loss": a2_section,
        "section_c_d2_cutoff": d2_section,
        "section_d_binding_energy_resonance": resonance_section,
    }


def print_report(rep: dict) -> None:
    a = rep["section_a_pure_potential_no_go"]
    b = rep["section_b_a2_gain_loss"]
    c = rep["section_c_d2_cutoff"]
    d = rep["section_d_binding_energy_resonance"]
    print("=" * 78)
    print("PULSED ELECTROCATALYSIS DESIGN CALCULATOR")
    print("=" * 78)
    print(f"f_therm = {rep['parameters_echo']['f_therm_V^-1']:.4f} V^-1 "
          f"(T = {rep['parameters_echo']['temperature_K']} K)")
    print("\n(a) PURE-POTENTIAL PULSE NO-GO (Corollary 1 / Theorem U)")
    print(f"  eta_max = {a['eta_max_V']:.4f} V (u_max = {a['u_max']:.4f})")
    print(f"  static flux at eta_max       : {_fmt(a['J_static_at_eta_max'])}")
    print(f"  Sabatier ceiling at eta_max  : {_fmt(a['sabatier_ceiling_at_eta_max'])}")
    print(f"  A2 fast-limit max_G0 bound   : {_fmt(a['A2_fast_limit_max_G0_upper_bound'])}")
    print(f"  slow-limit flux              : {_fmt(a['slow_limit_flux'])}")
    print("  Can a pure potential pulse exceed the static ceiling at eta_max? "
          f"{a['can_pure_potential_exceed_static_ceiling_at_eta_max']}")
    print("  " + a["no_go_statement"])
    print("  If an experiment reports an enhancement, check these mechanisms")
    print("  outside the pure-potential fixed-G0 single-site model:")
    for item in a["mechanism_checklist_if_enhancement_observed"]:
        print(f"    - {item}")

    print("\n(b) A2 EQUAL-ALPHA FAST-PULSE GAIN / LOSS (relative to mean potential)")
    print(f"  alpha = {b['alpha']}, u_low = {b['u_low']:.4f}, u_high = {b['u_high']:.4f}, "
          f"duty = {b['delta']} (fraction at eta_low)")
    print(f"  u_bar = {b['u_bar']:.4f}, u_eff = {b['u_eff']:.4f}, Phi = {b['Phi']:.6f}")
    print(f"  convexity threshold u_c = 2 ln((1-alpha)/alpha) = {_fmt(b['u_c'])}")
    print(f"  E[g(u)] = {b['E_g']:.6f}, g(u_bar) = {b['g_u_bar']:.6f}")
    if b["jensen_gain_ratio"] is not None:
        print(f"  Jensen gain ratio = {b['jensen_gain_ratio']:.6f} "
              f"({b['jensen_gain_percent']:+.3f}%), regime: {b['jensen_regime']}")
    else:
        print(f"  Jensen gain ratio = N/A (regime: {b['jensen_regime']})")
    print(f"  regime: {b['regime_text']}")
    print(f"  domain u_eff > 0: {b['domain_ok']}")
    print(f"  max_G0 upper bound coefficient (A_+ - A_-): {b['max_G0_upper_bound_coeff']:.6f}")
    print(f"  equality condition: {b['max_G0_equality_condition']}")

    print("\n(c) D2 ELECTROLYZER EFFICIENCY CUTOFF FREQUENCY")
    inp = c["inputs"]
    print(f"  n_tot={inp['n_tot']}, E_thermo={inp['E_thermo_V']} V, "
          f"E_cell={inp['E_cell_V']} V, DeltaE={inp['delta_E_V']} V, "
          f"J_max={inp['J_max_s-1']} s^-1, C_dl={inp['C_dl_uF_cm2']} uF/cm^2 "
          f"({inp['C_dl_site_F']:.3e} F/site)")
    print(f"  eps_t = {inp['eps_t']}, f_exp = {inp['f_exp_Hz']} Hz")
    print(f"  bracket E_thermo/eps_t - E_cell = {c['f_max']['bracket_V']:.6f} V")
    print(f"  f_max(eps_t) = {_fmt(c['f_max']['f_max_Hz'])} Hz")
    print(f"  C_dl band {c['f_max_Cdl_band']['C_dl_uF_cm2_band']} uF/cm^2 -> "
          f"f_max band {[float(_fmt(x)) for x in c['f_max_Cdl_band']['f_max_Hz_band']]} Hz")
    print(f"  target eps_t achievable with zero cap loss: "
          f"{c['f_max']['target_achievable_with_zero_cap_loss']}")
    print(f"  f_exp feasible at eps_t: {c['feasible_at_f_exp']}")
    op = c["operating_point_at_J_max"]
    print(f"  at J=J_max and f_exp: epsilon = {op['epsilon']:.6f}, "
          f"capacitive share of input = {op['capacitive_share_of_input']:.6f}, "
          f"P_cap = {op['P_cap_W_per_site']:.3e} W/site")
    g = c["galvanic_mode_with_eta_bar_from_E_cell"]
    print(f"  galvanic-mode cutoff (eta_bar = E_cell-E_thermo = {g['bracket_V']:.4f} V): "
          f"{_fmt(g['f_max_Hz'])} Hz")

    print("\n(d) BINDING-ENERGY RESONANCE: THEOREM U SUPER-VOLCANO BOUND")
    print(f"  eta_base = {d['inputs']['eta_base_V']:.4f} V (u_base = "
          f"{d['inputs']['u_base']:.4f}), A_x = {d['inputs']['A_x']} eV, "
          f"beta = {d['inputs']['beta']}")
    cf = d["two_step_closed_form"]
    print(f"  closed-form envelope bound = {cf['value_general']:.6f} "
          f"(x_c=0 form: {cf['value_xc_zero']:.6f})")
    print(f"  general envelope check     = {d['general_envelope_check']:.6f} "
          f"(abs diff {d['closed_form_vs_general_abs_diff']:.2e})")
    print(f"  static volcano at u_base   = {d['static_volcano_at_u_base']:.6f}")
    print(f"  amplification upper bound g(u+beta*A_x)/g(u) = "
          f"{cf['max_amplification_over_static_volcano']:.6f}")
    print("  " + d["interpretation"])
    print("=" * 78)


def run_self_test() -> int:
    # 1) D2 reference values (blueprint / pract1_runs results_d2.json)
    r = d2_f_max(2, 20, 0.199, 0.4, 0.3, 0.8)
    assert abs(r["f_max_Hz"] - 131.84578550625) < 1e-6, r
    r = d2_f_max(2, 20, 0.199, 0.4, 0.5, 0.8)
    assert r["f_max_Hz"] == 0.0 and r["bracket_V"] < 0, r
    r = d2_f_max(12, 1, 1.15, 1.6, 0.5, 1.6)
    assert abs(r["f_max_Hz"] - 26.28571040156248) < 1e-6, r
    r = d2_f_max(12, 1, 1.15, 1.6, 0.7, 1.6)
    assert abs(r["f_max_Hz"] - 1.6093292082589221) < 1e-6, r
    g = d2_f_max_galvanic(2, 1, 1.23, 0.3, 0.5)
    assert abs(g["f_max_Hz"] - 59.6009707848) < 1e-6, g
    # 2) A2 convexity threshold and loss example
    assert abs(a2_u_c(0.5) - 0.0) < 1e-15
    assert abs(a2_u_c(0.2) - 2 * math.log(4)) < 1e-12
    a = a2_fast_limit_analysis(0.2, 0.1, 0.5, 0.5)
    assert abs(a["jensen_gain_ratio"] - 0.9664227434440702) < 1e-9, a
    a = a2_fast_limit_analysis(0.5, 0.5, 1.5, 0.5)
    assert a["jensen_regime"] == "gain" and a["jensen_gain_ratio"] > 1.0
    # 3) Two-step closed form envelope and static top
    cf = two_step_lsr_closed_form_envelope(0.5, 1.0, 0.0, 1.0, 1.0, 1.0)
    assert abs(cf["value_general"] - 1.1752011936438014) < 1e-12, cf
    assert abs(cf["max_amplification_over_static_volcano"] - 2.2552519304127614) < 1e-12
    env = binding_energy_envelope_bound([0.5, 0.5], [1.0, 1.0], [0.0, 0.0],
                                        1.0, 1.0, [-1.0, -1.0])
    assert abs(env["envelope_bound"] - cf["value_general"]) < 1e-12, env
    # 4) Corollary 1 bound sanity
    cor = corollary1_pure_potential_bound(
        np.zeros(2), np.zeros(2), np.array([0.5, 0.5]), np.ones(2), np.ones(2),
        1.0, 1.0, 1.0)
    assert cor["bound"]["flux_eta_max"] <= cor["bound"]["sabatier_ceiling"] + 1e-12
    # 5) Full report with default arguments
    parser = _build_parser()
    args = parser.parse_args([])
    rep = build_report(args)
    assert rep["section_a_pure_potential_no_go"][
        "can_pure_potential_exceed_static_ceiling_at_eta_max"] is False
    assert rep["section_c_d2_cutoff"]["f_max"]["f_max_Hz"] > 0
    assert rep["section_d_binding_energy_resonance"]["closed_form_vs_general_abs_diff"] < 1e-10
    print("SELF-TEST PASS")
    return 0


def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="python3 -m dynamic_electrocatalysis.pulsed_design_calculator",
        description=(
            "Design calculator for pulsed electrocatalysis: pure-potential No-Go "
            "diagnosis, A2 Jensen gain/loss, D2 capacitive cutoff frequency and "
            "Theorem U binding-energy resonance bound."),
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    p.add_argument("--n-tot", type=float, default=12.0,
                   help="electrons transferred per catalytic cycle (e.g. 12 for CO2->C2H4)")
    p.add_argument("--E-thermo", type=float, default=1.15,
                   help="reversible thermodynamic cell voltage per electron [V]")
    p.add_argument("--E-cell", type=float, default=1.6,
                   help="total cell voltage E_thermo + eta_bar [V]")
    p.add_argument("--delta-E", type=float, default=1.6,
                   help="peak-to-peak electrode potential swing [V]")
    p.add_argument("--J-max", type=float, default=1.0,
                   help="upper-bound Faradaic TOF per site [s^-1]")
    p.add_argument("--C-dl", type=float, default=DEFAULT_CDL_SPECIFIC_UF_CM2,
                   help="specific double-layer capacitance [uF/cm^2]")
    p.add_argument("--site-density", type=float, default=DEFAULT_SITE_DENSITY_CM2,
                   help="active site density [cm^-2]")
    p.add_argument("--eps-t", type=float, default=0.5,
                   help="target energy efficiency (0 < eps_t < E_thermo/E_cell)")
    p.add_argument("--alpha", type=float, default=0.5,
                   help="transfer coefficient 0 < alpha < 1 (equal-alpha A2 / LSR)")
    p.add_argument("--eta-low", type=float, default=0.1225,
                   help="lower overpotential of the pulse [V]")
    p.add_argument("--eta-high", type=float, default=0.2708,
                   help="higher overpotential of the pulse [V]")
    p.add_argument("--duty", type=float, default=0.5822,
                   help="fraction of period spent at eta_low")
    p.add_argument("--f", type=float, default=0.5,
                   help="experimental pulse frequency [Hz]")
    p.add_argument("--temperature", type=float, default=298.15,
                   help="temperature [K] for f = F/(RT)")
    p.add_argument("--f-therm", type=float, default=None,
                   help="override inverse thermal voltage F/(RT) [V^-1]")
    p.add_argument("--A-x", type=float, default=0.1,
                   help="binding-energy modulation half-amplitude A_x [eV]")
    p.add_argument("--beta", type=float, default=1.0,
                   help="independent inverse-temperature parameter beta [eV^-1] for LSR/resonance example "
                        "(default 1.0 follows blueprint numerical witnesses; NOT auto-linked to --temperature)")
    p.add_argument("--nu", type=float, default=1.0,
                   help="equal prefactor nu for the two-step LSR example")
    p.add_argument("--Ea", type=float, default=0.0,
                   help="equal activation energy Ea [eV] for the two-step LSR example")
    p.add_argument("--eta-base", type=float, default=None,
                   help="base overpotential for Theorem U amplification (default: mean of eta-low/high)")
    p.add_argument("--cdl-band-low", type=float, default=DEFAULT_CDL_BAND_UF_CM2[0],
                   help="lower C_dl sensitivity bound [uF/cm^2]")
    p.add_argument("--cdl-band-high", type=float, default=DEFAULT_CDL_BAND_UF_CM2[1],
                   help="upper C_dl sensitivity bound [uF/cm^2]")
    p.add_argument("--json", action="store_true",
                   help="print machine-readable JSON instead of the text report")
    p.add_argument("--self-test", action="store_true",
                   help="run internal consistency checks and exit")
    return p


def main(argv=None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    if args.self_test:
        return run_self_test()
    if not (0.0 < args.alpha < 1.0):
        parser.error("--alpha must lie strictly in (0, 1) (endpoints alpha in {0, 1} are outside strict A2/Theorem U bounds)")
    rep = build_report(args)
    if args.json:
        print(json.dumps(rep, indent=2, ensure_ascii=False))
    else:
        print_report(rep)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
