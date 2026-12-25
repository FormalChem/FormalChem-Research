"""Publication-quality figures for the dynamic/pulsed electrocatalysis atlas.

Generates (300 dpi PNG + vector PDF) in the output directory:

* ``fig1_envelope_vs_resonance``: pure-potential No-Go vs Dauenhauer
  binding-energy resonance (2-step and 3-step static top, slow/fast limits,
  actual frequency response, Theorem U envelope).
* ``fig2_d2_capacitive_atlas``: D2 electrolyzer efficiency-cutoff boundaries
  in the (DeltaE, f) plane with D1/D2/D5/D6/D8 working points and the C_dl
  sensitivity band, plus a C_dl sensitivity panel.
* ``fig3_co2rr_her_selectivity_map``: 5D CO2RR/HER periodic shooting
  frequency/duty Faradaic-efficiency and gain maps.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import minimize_scalar

from .bounds import (
    DEFAULT_CDL_BAND_UF_CM2,
    E_CHARGE,
    binding_energy_envelope_bound,
    cdl_site_from_specific,
    d2_f_max,
    periodic_average_flux_square,
    rates_from_G,
    rates_from_dG,
    two_step_lsr_closed_form_envelope,
    two_step_lsr_max_static,
    unicyclic_net_flux,
)
from .co2rr_periodic import (
    DEFAULT_CO2RR_PARAMS,
    DEFAULT_DELTA,
    DEFAULT_ETA1,
    DEFAULT_ETA2,
    fast_limit_fe,
    scan_frequency_duty,
    slow_limit_fe,
)
import sys
from pathlib import Path

from .exp_atlas import build_atlas, p_cap_band

_TEMPLATES_DIR = Path(__file__).resolve().parents[4] / "templates"
if str(_TEMPLATES_DIR) not in sys.path:
    sys.path.insert(0, str(_TEMPLATES_DIR))
from formalchem_figstyle import (  # noqa: E402
    AMBER, CORAL, NAVY, PALETTE, SLATE, TEAL, apply_formalchem_style,
)

apply_formalchem_style()
plt.rcParams.update({
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
    "savefig.bbox": "tight",
})

COL = {
    "blue": NAVY,
    "red": CORAL,
    "green": PALETTE[6],
    "orange": AMBER,
    "purple": PALETTE[5],
    "brown": PALETTE[7],
    "gray": SLATE,
    "teal": TEAL,
}


def _save(fig, out_dir: Path, stem: str) -> None:
    fig.savefig(out_dir / f"{stem}.png", dpi=300)
    fig.savefig(out_dir / f"{stem}.pdf")
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 1
# ---------------------------------------------------------------------------

def _binding_energy_frequency_response(m: int, alpha, nu, Ea, u, A, delta, c=1.0,
                                       beta=1.0, T_grid=None):
    if T_grid is None:
        T_grid = np.logspace(-4, 4, 161)

    def dG_of(x):
        if m == 2:
            return np.array([x, -x])
        return np.array([x, (c - 1.0) * x, -c * x])

    def rates(x):
        return rates_from_dG(dG_of(x), alpha, beta, u, nu=nu, Ea=Ea)

    kp_hi, km_hi = rates(A)
    kp_lo, km_lo = rates(-A)
    J_scan = np.array([periodic_average_flux_square(kp_hi, km_hi, kp_lo, km_lo,
                                                    delta, float(T)) for T in T_grid])
    # static top on [-A, A]
    fstat = lambda x: -unicyclic_net_flux(*rates(x))
    res = minimize_scalar(fstat, bounds=(-A, A), method="bounded",
                          options={"xatol": 1e-11})
    J_static = float(-res.fun)
    x_static = float(res.x)
    J_slow = float(delta * unicyclic_net_flux(kp_hi, km_hi) +
                   (1.0 - delta) * unicyclic_net_flux(kp_lo, km_lo))
    kbp = delta * kp_hi + (1.0 - delta) * kp_lo
    kbm = delta * km_hi + (1.0 - delta) * km_lo
    J_fast = float(unicyclic_net_flux(kbp, kbm))
    # envelope: dG_i^min over x in [-A, A]
    dG_min = np.vstack([dG_of(A), dG_of(-A)]).min(axis=0)
    J_env = float(binding_energy_envelope_bound(alpha, nu, Ea, beta, u, dG_min)["envelope_bound"])
    # refine peak near the expected T
    g = lambda logT: -periodic_average_flux_square(kp_hi, km_hi, kp_lo, km_lo,
                                                   delta, float(np.exp(logT)))
    rr = minimize_scalar(g, bounds=(math.log(0.02), math.log(50.0)), method="bounded",
                         options={"xatol": 1e-10})
    T_peak = float(np.exp(rr.x))
    J_peak = float(-rr.fun)
    return {
        "T_grid": T_grid, "J_scan": J_scan,
        "J_static": J_static, "x_static": x_static,
        "J_slow": J_slow, "J_fast": J_fast, "J_env": J_env,
        "T_peak": T_peak, "J_peak": J_peak,
    }


def _pure_potential_b3_response():
    alpha = np.array([0.130269, 0.930422, 0.122563])
    Ea = np.array([-0.094974, 0.274840, 0.043811])
    nu = np.array([1.325683, 0.896718, 1.200115])
    G0 = np.array([-1.656903, 0.768286, 0.136645])
    m = 3
    beta, f = 1.0, 1.0
    n = np.ones(m)
    u1, u2, delta = 0.276489, 2.280030, 0.583020
    kp1, km1 = rates_from_G(G0, Ea, alpha, nu, n, beta, f, u1)
    kp2, km2 = rates_from_G(G0, Ea, alpha, nu, n, beta, f, u2)
    T_grid = np.logspace(-4, 4, 161)
    J_scan = np.array([periodic_average_flux_square(kp1, km1, kp2, km2, delta, float(T))
                       for T in T_grid])
    J_static_u2 = float(unicyclic_net_flux(kp2, km2))
    J_slow = float(delta * unicyclic_net_flux(kp1, km1) +
                   (1.0 - delta) * unicyclic_net_flux(kp2, km2))
    kbp = delta * kp1 + (1.0 - delta) * kp2
    kbm = delta * km1 + (1.0 - delta) * km2
    J_fast = float(unicyclic_net_flux(kbp, kbm))
    g = lambda logT: -periodic_average_flux_square(kp1, km1, kp2, km2, delta,
                                                   float(np.exp(logT)))
    rr = minimize_scalar(g, bounds=(math.log(0.1), math.log(10.0)), method="bounded",
                         options={"xatol": 1e-10})
    T_peak = float(np.exp(rr.x))
    J_peak = float(-rr.fun)
    return {
        "T_grid": T_grid, "J_scan": J_scan,
        "J_static_eta_max": J_static_u2,
        "J_slow": J_slow, "J_fast": J_fast,
        "T_peak": T_peak, "J_peak": J_peak,
    }


def make_fig1(out_dir: Path) -> dict:
    fig, axes = plt.subplots(1, 3, figsize=(13.2, 4.2))

    # (a) 2-step equal-alpha LSR binding-energy modulation
    r2 = _binding_energy_frequency_response(
        2, [0.5, 0.5], [1.0, 1.0], [0.0, 0.0], u=1.0, A=1.0, delta=0.5)
    cf2 = two_step_lsr_closed_form_envelope(0.5, 1.0, 0.0, 1.0, 1.0, 1.0)
    ax = axes[0]
    f_sw = 1.0 / r2["T_grid"]
    ax.semilogx(f_sw, r2["J_scan"], color=COL["blue"], lw=2.0,
                label=r"periodic orbit $\bar J(T)$")
    ax.axhline(r2["J_static"], color=COL["gray"], ls="--", lw=1.2,
               label=f"static top = {r2['J_static']:.4f}")
    ax.axhline(r2["J_slow"], color=COL["teal"], ls=":", lw=1.2,
               label=f"slow limit = {r2['J_slow']:.4f}")
    ax.axhline(r2["J_fast"], color=COL["green"], ls="-.", lw=1.2,
               label=f"fast limit = {r2['J_fast']:.4f}")
    ax.axhline(r2["J_env"], color=COL["red"], ls="-", lw=1.3,
               label=f"Theorem U envelope = {r2['J_env']:.4f}")
    ax.set_xlabel(r"pulse frequency $f_{\rm sw}=1/T$ (Hz)")
    ax.set_ylabel(r"cycle-averaged flux $\bar J$")
    ax.set_title("(a) 2-step equal-$\\alpha$ LSR: binding-energy modulation")
    ax.set_xlim(1e-4, 1e4)
    ax.set_ylim(0.35, 1.28)
    ax.legend(loc="lower left", frameon=False)
    ax.text(0.03, 0.95,
            f"max amp. bound $g(u+\\beta A_x)/g(u)$ = "
            f"{cf2['max_amplification_over_static_volcano']:.3f}\n"
            f"$u_{{\\rm eff}} = u+\\beta A_x = {cf2['u_eff']:.2f}$",
            transform=ax.transAxes, va="top", fontsize=7.8)
    ax.grid(alpha=0.25)

    # (b) 3-step heterogeneous resonance
    r3 = _binding_energy_frequency_response(
        3, [0.552, 0.546, 0.508], [2.595, 1.002, 0.885],
        [0.030, 0.532, -0.384], u=0.328, A=0.298, delta=0.406, c=3.0)
    ax = axes[1]
    f_sw = 1.0 / r3["T_grid"]
    ax.semilogx(f_sw, r3["J_scan"], color=COL["blue"], lw=2.0,
                label=r"periodic orbit $\bar J(T)$")
    ax.axhline(r3["J_static"], color=COL["gray"], ls="--", lw=1.2,
               label=f"static top = {r3['J_static']:.4f}")
    ax.axhline(r3["J_slow"], color=COL["teal"], ls=":", lw=1.2,
               label=f"slow limit = {r3['J_slow']:.4f}")
    ax.axhline(r3["J_fast"], color=COL["green"], ls="-.", lw=1.2,
               label=f"fast limit = {r3['J_fast']:.4f}")
    ax.axhline(r3["J_env"], color=COL["red"], ls="-", lw=1.3,
               label=f"Theorem U envelope = {r3['J_env']:.4f}")
    ax.plot([1.0 / r3["T_peak"]], [r3["J_peak"]], marker="o", ms=5,
            color=COL["orange"], zorder=5,
            label=f"interior peak {r3['J_peak']:.4f}\n($T$={r3['T_peak']:.3f}, "
                  f"+{100*(r3['J_peak']/r3['J_static']-1):.1f}% vs static)")
    ax.set_xlabel(r"pulse frequency $f_{\rm sw}=1/T$ (Hz)")
    ax.set_ylabel(r"cycle-averaged flux $\bar J$")
    ax.set_title("(b) 3-step heterogeneous: binding-energy resonance")
    ax.set_xlim(1e-4, 1e4)
    ax.set_ylim(0.09, 0.36)
    ax.legend(loc="upper right", frameon=False)
    ax.grid(alpha=0.25)

    # (c) pure-potential No-Go (B3 witness)
    rp = _pure_potential_b3_response()
    ax = axes[2]
    f_sw = 1.0 / rp["T_grid"]
    ax.semilogx(f_sw, rp["J_scan"], color=COL["purple"], lw=2.0,
                label=r"pure potential pulse $\bar J(T)$")
    ax.axhline(rp["J_static_eta_max"], color=COL["red"], ls="-", lw=1.4,
               label=f"No-Go ceiling $J_{{\\rm ss}}(\\eta_{{\\rm max}})$ = "
                     f"{rp['J_static_eta_max']:.4f}")
    ax.axhline(rp["J_slow"], color=COL["teal"], ls=":", lw=1.2,
               label=f"slow limit = {rp['J_slow']:.4f}")
    ax.axhline(rp["J_fast"], color=COL["green"], ls="-.", lw=1.2,
               label=f"fast limit = {rp['J_fast']:.4f}")
    ax.plot([1.0 / rp["T_peak"]], [rp["J_peak"]], marker="o", ms=5,
            color=COL["orange"], zorder=5,
            label=f"peak {rp['J_peak']:.4f} (T={rp['T_peak']:.3f})")
    ax.set_xlabel(r"pulse frequency $f_{\rm sw}=1/T$ (Hz)")
    ax.set_ylabel(r"cycle-averaged flux $\bar J$")
    ax.set_title("(c) pure potential pulse: Corollary 1 No-Go")
    ax.set_xlim(1e-4, 1e4)
    ax.set_ylim(0.25, 0.72)
    ax.legend(loc="lower right", frameon=False)
    ax.grid(alpha=0.25)

    fig.tight_layout()
    _save(fig, out_dir, "fig1_envelope_vs_resonance")
    return {"2step": {k: r2[k] for k in ("J_static", "J_slow", "J_fast", "J_env",
                                         "T_peak", "J_peak")},
            "3step": {k: r3[k] for k in ("J_static", "J_slow", "J_fast", "J_env",
                                         "T_peak", "J_peak")},
            "b3_pure_potential": {k: rp[k] for k in ("J_static_eta_max", "J_slow",
                                                     "J_fast", "T_peak", "J_peak")}}


# ---------------------------------------------------------------------------
# Figure 2
# ---------------------------------------------------------------------------

def _fmax_curve(delta_E, n_tot, E_thermo, E_cell, J_max, eps_t, C_dl):
    bracket = E_thermo / eps_t - E_cell
    if bracket <= 0:
        return np.zeros_like(delta_E)
    return (n_tot * E_CHARGE * J_max * bracket) / (C_dl * delta_E ** 2)


def make_fig2(out_dir: Path) -> dict:
    atlas = build_atlas()
    by_id = {c["id"]: c for c in atlas["cases"]}
    fig, (ax, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.9))

    dE = np.linspace(0.3, 2.6, 400)
    C_nom = cdl_site_from_specific(20.0)
    C_lo = cdl_site_from_specific(DEFAULT_CDL_BAND_UF_CM2[0])   # 10 -> higher f_max
    C_hi = cdl_site_from_specific(DEFAULT_CDL_BAND_UF_CM2[1])   # 40 -> lower f_max

    boundary_specs = [
        # label, n_tot, E_thermo, E_cell, J_max, eps_t, color, ls
        ("D1-type, $\\varepsilon_t$=0.3", 2, 0.199, 0.4, 20.0, 0.3, COL["blue"], "-"),
        ("D2-type, $\\varepsilon_t$=0.5", 12, 1.15, 1.6, 1.0, 0.5, COL["red"], "-"),
        ("D2-type, $\\varepsilon_t$=0.7", 12, 1.15, 1.6, 1.0, 0.7, COL["orange"], "--"),
        ("D7 illustrative, $\\varepsilon_t$=0.5", 4, 1.23, 1.53, 1.0, 0.5, COL["gray"], ":"),
    ]
    for label, n_tot, Eth, Ecell, Jmax, eps_t, color, ls in boundary_specs:
        f_nom = _fmax_curve(dE, n_tot, Eth, Ecell, Jmax, eps_t, C_nom)
        f_lo = _fmax_curve(dE, n_tot, Eth, Ecell, Jmax, eps_t, C_lo)
        f_hi = _fmax_curve(dE, n_tot, Eth, Ecell, Jmax, eps_t, C_hi)
        mask = (f_nom > 0)
        if not np.any(mask):
            continue
        ax.plot(dE[mask], f_nom[mask], color=color, ls=ls, lw=1.6, label=label)
        ax.fill_between(dE[mask], f_hi[mask], f_lo[mask], color=color, alpha=0.10,
                        linewidth=0)

    # Working points (verified frequencies and Delta E)
    points = [
        # id, DeltaE, f, label, color, marker, filled, text position (x, y)
        ("D1", 0.8, 100.0, "D1 Pt HCOOH\n100 Hz, ΔE=0.8 V\n~20× vs static",
         COL["blue"], "o", True, (0.92, 380.0)),
        ("D2", 1.6, 0.5, "D2 Cu CO2RR\n0.5 Hz, ΔE=1.6 V\nFE 43.6% vs 40.9%",
         COL["red"], "s", True, (1.72, 1.8)),
        ("D5", 1.8, 0.05, "D5 Ag/Cu (Ye 2024)\n0.05 Hz, ΔE=1.8/1.7 V",
         COL["green"], "^", True, (1.95, 0.014)),
        ("D5_Cu", 1.7, 0.05, None, COL["green"], "^", True, None),
        ("D6", 0.8, 0.1, "D6 Pd/C non-Faradaic\n0.1 Hz, ΔE=0.8 V",
         COL["purple"], "D", False, (0.92, 0.016)),
        ("D8", 0.7, 1.0 / 4.5, "D8 Huang 2023 RuIn$_3$/C\n0.222 Hz, ΔE=0.7 V",
         COL["brown"], "v", True, (0.40, 0.42)),
    ]
    for pid, x, y, label, color, marker, filled, textpos in points:
        if filled:
            ax.plot([x], [y], marker=marker, ms=7.5, color=color,
                    markeredgecolor="black", markeredgewidth=0.5, zorder=6)
        else:
            ax.plot([x], [y], marker=marker, ms=7.5, markerfacecolor="none",
                    markeredgecolor=color, markeredgewidth=1.3, zorder=6)
        if label:
            ax.annotate(label, (x, y), xytext=textpos, textcoords="data",
                        fontsize=7.2, color=color, ha="left",
                        arrowprops=dict(arrowstyle="-", color=color, lw=0.6, alpha=0.7))
    # Wu 2026: frequency verified (1/6 Hz), DeltaE not public -> horizontal guide
    ax.axhline(1.0 / 6.0, xmin=0.12, xmax=0.42, color=COL["brown"], ls="-.", lw=1.0)
    ax.text(1.30, 1.0 / 6.0 * 1.12,
            "D8 Wu 2026: $f$=1/6 Hz (ΔE not reported)", fontsize=7.0,
            color=COL["brown"], ha="left")

    ax.set_xscale("linear")
    ax.set_yscale("log")
    ax.set_xlim(0.3, 2.6)
    ax.set_ylim(1e-3, 1e4)
    ax.set_xlabel(r"peak-to-peak potential swing $\Delta E$ (V)")
    ax.set_ylabel(r"pulse frequency $f$ (Hz)")
    ax.set_title("(a) D2 electrolyzer cutoff boundaries and D1/D2/D5/D6/D8 points")
    ax.legend(loc="upper right", frameon=False, fontsize=7.2)
    ax.grid(alpha=0.25, which="both")
    ax.text(0.02, 0.02,
            "Shaded bands: $C_{\\rm dl}$ = 10-40 $\\mu$F/cm$^2$ (nominal 20).\n"
            "Boundary lines are model outputs; points are reported/verified\n"
            "experimental conditions (see atlas_results.json for provenance).",
            transform=ax.transAxes, fontsize=6.9, va="bottom")

    # Panel (b): C_dl sensitivity at fixed experimental Delta E
    C_grid_uF = np.logspace(math.log10(10.0), math.log10(40.0), 100)
    C_grid = np.array([cdl_site_from_specific(c) for c in C_grid_uF])
    sens_specs = [
        ("D1 ($\\varepsilon_t$=0.3, ΔE=0.8 V)", 2, 0.199, 0.4, 20.0, 0.3, 0.8,
         COL["blue"], "-", 100.0),
        ("D2 ($\\varepsilon_t$=0.5, ΔE=1.6 V)", 12, 1.15, 1.6, 1.0, 0.5, 1.6,
         COL["red"], "-", 0.5),
        ("D2 ($\\varepsilon_t$=0.7, ΔE=1.6 V)", 12, 1.15, 1.6, 1.0, 0.7, 1.6,
         COL["orange"], "--", None),
        ("D7 illustrative ($\\varepsilon_t$=0.5, ΔE=0.5 V)", 4, 1.23, 1.53, 1.0,
         0.5, 0.5, COL["gray"], ":", None),
    ]
    for label, n_tot, Eth, Ecell, Jmax, eps_t, dE_fix, color, ls, f_exp in sens_specs:
        vals = _fmax_curve(np.full_like(C_grid, dE_fix), n_tot, Eth, Ecell,
                           Jmax, eps_t, C_grid)
        mask = vals > 0
        if not np.any(mask):
            continue
        ax2.plot(C_grid_uF[mask], vals[mask], color=color, ls=ls, lw=1.7, label=label)
        if f_exp is not None:
            ax2.axhline(f_exp, color=color, ls=":", lw=1.0)
            ax2.text(39.5, f_exp * 1.15, f"exp. $f$={f_exp} Hz", color=color,
                     ha="right", fontsize=7.0)
    ax2.axvline(20.0, color="black", lw=0.8, ls="--", alpha=0.6)
    ax2.text(20.6, 260.0, "nominal\n20 μF/cm$^2$", fontsize=7.0)
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(10, 40)
    ax2.set_ylim(1e-2, 1e4)
    ax2.set_xlabel(r"$C_{\rm dl}$ ($\mu$F/cm$^2$)")
    ax2.set_ylabel(r"cutoff frequency $f_{\max}(\varepsilon_t)$ (Hz)")
    ax2.set_title("(b) $C_{\\rm dl}$ sensitivity at the experimental $\\Delta E$")
    ax2.legend(loc="lower left", frameon=False, fontsize=7.0)
    ax2.grid(alpha=0.25, which="both")
    p5 = p_cap_band(1.8, 0.05)
    p8 = p_cap_band(0.7, 1.0 / 4.5)
    p6 = p_cap_band(0.8, 0.1)
    ax2.text(0.02, 0.97,
             "Capacitive power per site (C_dl 10-40):\n"
             f"D5 (0.05 Hz, ΔE=1.8 V): {p5['band_W_per_site'][0]:.2e}-"
             f"{p5['band_W_per_site'][1]:.2e} W\n"
             f"D8 Huang (0.222 Hz, 0.7 V): {p8['band_W_per_site'][0]:.2e}-"
             f"{p8['band_W_per_site'][1]:.2e} W\n"
             f"D6 (0.1 Hz, 0.8 V): {p6['band_W_per_site'][0]:.2e}-"
             f"{p6['band_W_per_site'][1]:.2e} W",
             transform=ax2.transAxes, va="top", fontsize=6.6)

    fig.tight_layout()
    _save(fig, out_dir, "fig2_d2_capacitive_atlas")
    return {"panel_a_cases": list(by_id.keys())}


# ---------------------------------------------------------------------------
# Figure 3
# ---------------------------------------------------------------------------

def make_fig3(out_dir: Path, scan_json: Path | None = None) -> dict:
    if scan_json is None:
        scan_json = out_dir / "co2rr_periodic_scan.json"
    if Path(scan_json).is_file():
        with open(scan_json, encoding="utf-8") as fh:
            scan = json.load(fh)
    else:
        p = DEFAULT_CO2RR_PARAMS
        freqs = np.logspace(-3, 3, 25)
        deltas = np.linspace(0.1, 0.9, 17)
        scan = scan_frequency_duty(p, DEFAULT_ETA1, DEFAULT_ETA2, freqs, deltas)
        scan["params"] = p

    freqs = np.array(scan["freqs_Hz"])
    deltas = np.array(scan["deltas"])
    FE = np.array(scan["FE_grid"])
    gain = np.array(scan["gain_grid"])
    best = scan["best_point"]

    fig, axes = plt.subplots(1, 2, figsize=(12.2, 4.8))
    for ax, data, cbar_label, title, cmap in [
        (axes[0], FE, r"$\mathrm{FE}_{\mathrm{CO_2RR}}$",
         "(a) 5D CO2RR/HER periodic shooting: absolute Faradaic efficiency",
         "viridis"),
        (axes[1], gain,
         r"$\mathrm{FE} / \mathrm{FE}_{\mathrm{static,max\ window}}$",
         "(b) dynamic Faradaic-efficiency gain over the static-window optimum",
         "magma"),
    ]:
        mesh = ax.pcolormesh(freqs, deltas, data, shading="auto", cmap=cmap)
        ax.set_xscale("log")
        ax.set_xlabel(r"pulse frequency $f_{\rm sw}$ (Hz)")
        ax.set_ylabel(r"duty $\delta$ (fraction at $\eta_1$)")
        ax.set_title(title, fontsize=9.6)
        cb = fig.colorbar(mesh, ax=ax)
        cb.set_label(cbar_label)
        ax.plot([best["f_sw_Hz"]], [best["delta"]], marker="*", ms=12,
                color="white", markeredgecolor="black", markeredgewidth=0.6)
        ax.set_xlim(freqs.min(), freqs.max())
        ax.set_ylim(deltas.min(), deltas.max())

    axes[0].text(0.02, 0.97,
                 f"static-window max FE = {scan['FE_static_max_window']:.4f}\n"
                 f"fast limit (δ=0.5) = {scan['FE_fast_at_delta_0p5']:.4f}\n"
                 f"slow limit (δ=0.5) = {scan['FE_slow_at_delta_0p5']:.4f}",
                 transform=axes[0].transAxes, va="top", fontsize=7.4,
                 color="white",
                 bbox=dict(boxstyle="round", facecolor="black", alpha=0.35, lw=0))
    ff = scan.get("finite_frequency_check", {})
    axes[1].text(0.02, 0.97,
                 f"best: FE={best['FE_CO2RR']:.4f} at δ={best['delta']:.2f}, "
                 f"f={best['f_sw_Hz']:.3g} Hz\n"
                 f"gain = {best['gain_over_static_window_max']:.3f}× static max\n"
                 f"FE_best / FE_fast = {ff.get('ratio_best_over_fast', float('nan')):.5f}\n"
                 f"exceeds fast limit: {ff.get('exceeds_fast_limit_at_best_duty')}",
                 transform=axes[1].transAxes, va="top", fontsize=7.4,
                 color="white",
                 bbox=dict(boxstyle="round", facecolor="black", alpha=0.35, lw=0))
    # gain = 1 contour where the grid crosses it
    try:
        if gain.min() < 1.0 < gain.max():
            X, Y = np.meshgrid(freqs, deltas)
            axes[1].contour(X, Y, gain, levels=[1.0], colors=["cyan"], linewidths=1.2,
                            linestyles=["--"])
    except Exception:
        pass
    fig.tight_layout()
    _save(fig, out_dir, "fig3_co2rr_her_selectivity_map")
    return {"best_point": best,
            "FE_static_max_window": scan["FE_static_max_window"],
            "finite_frequency_check": ff}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description="Generate publication figures.")
    parser.add_argument("--output-dir", type=str, default=str(Path.cwd() / "exp_benchmark"))
    parser.add_argument("--scan-json", type=str, default=None)
    parser.add_argument("--skip-fig1", action="store_true")
    parser.add_argument("--skip-fig2", action="store_true")
    parser.add_argument("--skip-fig3", action="store_true")
    args = parser.parse_args(argv)
    out = Path(args.output_dir)
    out.mkdir(parents=True, exist_ok=True)
    summary = {}
    if not args.skip_fig1:
        summary["fig1"] = make_fig1(out)
        print("wrote", out / "fig1_envelope_vs_resonance.png/.pdf")
    if not args.skip_fig2:
        summary["fig2"] = make_fig2(out)
        print("wrote", out / "fig2_d2_capacitive_atlas.png/.pdf")
    if not args.skip_fig3:
        summary["fig3"] = make_fig3(out, Path(args.scan_json) if args.scan_json else None)
        print("wrote", out / "fig3_co2rr_her_selectivity_map.png/.pdf")
    with open(out / "figures_summary.json", "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
