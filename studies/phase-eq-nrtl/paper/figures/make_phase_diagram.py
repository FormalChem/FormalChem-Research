#!/usr/bin/env python3
"""Generate Figure 2 (nrtl_convexity_phase_diagram.pdf) for studies/phase-eq-nrtl.

Exact evaluations of the symmetric NRTL formulas in the manuscript:
  * G_ii = 1, G_ij = q = exp(-alpha * t), tau_ij = t (i != j);
  * binary Hessian g''(x) from Definition 2.7 & Theorem 2.11:
      g^E(x) = t q x (1 - x) [1 / (x + (1 - x) q) + 1 / ((1 - x) + x q)],
      g''(x) = 1/x + 1/(1 - x) + d^2 g^E / dx^2;
  * sufficient criterion (Theorem 3.4 / eq. symcrit): m(t) = t (1 + q) / (2 q^2) = 1;
  * binary-midpoint spinodal (eq. bincurv): 4 - 32 t q^2 / (1 + q)^3 = 0;
  * ternary-centre spinodal (Section 4): 3 - 54 t q^2 / (1 + 2 q)^3 = 0.
"""
from __future__ import annotations

import math
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    AMBER, CORAL, NAVY, RULE, SLATE, TEAL, TINT,
    apply_formalchem_style, savefig_clean,
)


def binary_g_dd(x: np.ndarray, t: float, alpha: float) -> np.ndarray:
    """Exact second derivative g''(x) of the symmetric binary NRTL Gibbs energy."""
    q = math.exp(-alpha * t)
    y = 1.0 - x
    d1 = x + y * q
    d2 = y + x * q
    # For f(x) = x(1-x) / (x + (1-x)q), exact d^2 f / dx^2 = -2 q / (x + (1-x)q)^3.
    gE_dd = -2.0 * t * (q ** 2) * (1.0 / (d1 ** 3) + 1.0 / (d2 ** 3))
    return 1.0 / x + 1.0 / y + gE_dd


def _first_root(fn, t_max: float = 20.0, n_grid: int = 2000) -> float:
    ts = np.linspace(1e-6, t_max, n_grid)
    vals = [fn(float(t)) for t in ts]
    for i in range(len(ts) - 1):
        if vals[i] > 0.0 and vals[i + 1] <= 0.0:
            return float(brentq(fn, float(ts[i]), float(ts[i + 1])))
    return float("nan")


def solve_t_suff(alpha: float) -> float:
    return brentq(lambda t: t * (1.0 + math.exp(-alpha * t)) / (2.0 * math.exp(-2.0 * alpha * t)) - 1.0, 1e-6, 10.0)


def solve_t_bin(alpha: float) -> float:
    return _first_root(lambda t: 4.0 - 32.0 * t * math.exp(-2.0 * alpha * t) / ((1.0 + math.exp(-alpha * t)) ** 3))


def solve_t_tern(alpha: float) -> float:
    return _first_root(lambda t: 3.0 - 54.0 * t * math.exp(-2.0 * alpha * t) / ((1.0 + 2.0 * math.exp(-alpha * t)) ** 3))


def main() -> None:
    apply_formalchem_style()
    t_suff_02 = solve_t_suff(0.2)
    t_bin_02 = solve_t_bin(0.2)
    t_tern_02 = solve_t_tern(0.2)
    assert abs(t_suff_02 - 0.78721122) < 1e-6
    assert abs(t_bin_02 - 1.14326710) < 1e-6
    assert abs(t_tern_02 - 1.55042006) < 1e-6

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.9, 2.85))

    # ---------------- Panel (a): exact binary curvature g''(x) at alpha=1/5 ----------------
    x = np.linspace(0.07, 0.93, 600)
    ax1.axhline(0.0, color=SLATE, lw=0.8, ls=":", zorder=1)
    ax1.plot(x, binary_g_dd(x, 0.6, 0.2), color=NAVY, lw=1.4,
             label=r"$t=0.6 < t_{\mathrm{suff}}$ (certified)")
    ax1.plot(x, binary_g_dd(x, 1.0, 0.2), color=TEAL, lw=1.3, ls="--",
             label=r"$t=1.0 \in (t_{\mathrm{suff}}, t_{\mathrm{bin}})$")
    ax1.plot(x, binary_g_dd(x, 1.3, 0.2), color=CORAL, lw=1.3, ls="-.",
             label=r"$t=1.3 > t_{\mathrm{bin}}$ (nonconvex)")
    ax1.fill_between(x, binary_g_dd(x, 1.3, 0.2), 0.0,
                     where=(binary_g_dd(x, 1.3, 0.2) < 0.0),
                     color=CORAL, alpha=0.14, zorder=0)
    ax1.set_xlim(0.05, 0.95)
    ax1.set_ylim(-1.1, 8.2)
    ax1.set_xlabel(r"mole fraction $x$")
    ax1.set_ylabel(r"binary curvature $g''(x)$")
    ax1.set_title(r"(a) Exact binary curvature ($\alpha=1/5$)", loc="left", fontsize=9.2)
    ax1.legend(loc="upper center", fontsize=7.0, frameon=True, facecolor="white",
               framealpha=0.9, edgecolor="none")

    # ---------------- Panel (b): criterion vs spinodals over alpha ----------------
    alphas = np.linspace(0.0, 0.45, 200)
    ts_suff = np.array([solve_t_suff(a) for a in alphas])
    ts_bin = np.array([solve_t_bin(a) for a in alphas])
    ts_tern = np.array([solve_t_tern(a) for a in alphas])

    ax2.fill_between(alphas, 0.0, ts_suff, color=NAVY, alpha=0.10, zorder=0)
    ax2.plot(alphas, ts_suff, color=NAVY, lw=1.5, label=r"$t_{\mathrm{suff}}(\alpha)$ (criterion $\star$)")
    ax2.plot(alphas, ts_bin, color=TEAL, lw=1.3, ls="--", label=r"$t_{\mathrm{bin}}(\alpha)$ (binary spinodal)")
    ax2.plot(alphas, ts_tern, color=AMBER, lw=1.3, ls="-.", label=r"$t_{\mathrm{tern}}(\alpha)$ (ternary spinodal)")

    ax2.axvline(0.2, color=RULE, lw=0.9, ls=":", zorder=1)
    for yv, col in [(t_suff_02, NAVY), (t_bin_02, TEAL), (t_tern_02, AMBER)]:
        ax2.plot([0.2], [yv], "o", ms=4.2, color=col, mec="white", mew=0.5, zorder=5)

    ax2.text(0.22, 0.28, "certified by\nTheorem 3.4", fontsize=7.6, color=NAVY,
             ha="center", va="center", fontweight="bold")
    ax2.annotate(r"$0.787$", (0.2, t_suff_02), textcoords="offset points",
                 xytext=(6, -10), fontsize=7.0, color=NAVY)
    ax2.annotate(r"$1.143$", (0.2, t_bin_02), textcoords="offset points",
                 xytext=(6, -4), fontsize=7.0, color=TEAL)
    ax2.annotate(r"$1.550$", (0.2, t_tern_02), textcoords="offset points",
                 xytext=(6, 2), fontsize=7.0, color=AMBER)

    ax2.set_xlim(0.0, 0.45)
    ax2.set_ylim(0.0, 2.35)
    ax2.set_xlabel(r"nonrandomness parameter $\alpha$")
    ax2.set_ylabel(r"interaction parameter $t$")
    ax2.set_title(r"(b) Criterion vs.\ exact spinodals", loc="left", fontsize=9.2)
    ax2.legend(loc="upper left", fontsize=6.9, frameon=True, facecolor="white",
               framealpha=0.9, edgecolor="none")

    fig.subplots_adjust(wspace=0.30)
    out = Path(__file__).resolve().parent / "nrtl_convexity_phase_diagram.pdf"
    savefig_clean(fig, out)
    plt.close(fig)
    print(f"wrote {out} ({out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
