"""Quantitative parameter curves for muller-q2-atomic.

Panel (a) plots the certified lower bound
    E_M(10,Z) - E_ex(10,Z) >= (l0 - u0) - (c_M + c_exact)/Z,
with l0, u0, c_M, c_exact and Z0 from Theorem 4.1 and Section 4.4.
Panel (b) plots the power-functional threshold Z0(alpha) from Eq. (6.12),
Table 3 and Theorem 6.1.
"""
from pathlib import Path
import math
import sys
from decimal import Decimal, getcontext

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import LogLocator
import numpy as np

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    apply_formalchem_style, savefig_clean,
    NAVY, TEAL, AMBER, CORAL, SLATE, TINT, RULE,
)

OUT = Path(__file__).resolve().parent

l0 = -15.893017416442783
u0 = -15.905985924280719
gap = 0.01296850783793617
c_M = 6_050_000_000.0
c_exact = 37_002.0
gap_cert = gap / 2.0
Z0 = 933_035_176_847
d = 112.0 / 6561.0
g = 1568.0 / 129140163.0
Z_min_floor = max(256.0, 16.0 / d, 200.0 / math.sqrt(g))


def power_threshold(alpha):
    """Exact-ish threshold Z0(alpha) from Eq. (6.12), using high-precision Decimal."""
    getcontext().prec = 70
    if isinstance(alpha, tuple):
        a = Decimal(alpha[0]) / Decimal(alpha[1])
    else:
        a = Decimal(str(alpha))
    if a >= 1:
        return 57397
    p = (2 * a - 1) / (1 - a)
    C = 5 * (1 - a) * (80 * a) ** (a / (1 - a))
    term = (4 * C * Decimal(129140163) / Decimal(1568)) ** (Decimal(1) / p)
    floor = Decimal(57397)  # max(256, 16/d, 200/sqrt(g)) at the displayed precision
    val = max(floor, term)
    return int(val.to_integral_value(rounding="ROUND_CEILING"))


def main():
    apply_formalchem_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.5, 3.05), layout="constrained")

    # (a) certified gap envelope vs Z
    Z = np.logspace(10, 13, 600)
    delta = gap - (c_M + c_exact) / Z
    ax1.semilogx(Z, delta, color=NAVY, lw=1.5)
    ax1.axhline(0.0, color=SLATE, lw=0.6)
    ax1.axhline(gap_cert, color=AMBER, lw=0.9, ls="--")
    Z_cross = (c_M + c_exact) / gap
    ax1.axvline(Z_cross, color=SLATE, lw=0.8, ls=":")
    ax1.axvline(Z0, color=CORAL, lw=1.0, ls="--")
    ax1.axvspan(Z0, 1e13, color=TINT, zorder=0)
    ax1.plot([Z0], [gap - (c_M + c_exact) / Z0], marker="o", ms=5.0, color=CORAL, zorder=5)
    ax1.annotate(r"$Z_0=933{,}035{,}176{,}847$", xy=(Z0, gap_cert),
                 xytext=(0.50, 0.58), textcoords="axes fraction", fontsize=8.5,
                 color=CORAL, arrowprops=dict(arrowstyle="-", color=CORAL, lw=0.6))
    ax1.annotate(r"zero at $Z=(c_{\rm M}+c_{\rm exact})/\Delta_0$",
                 xy=(Z_cross, 0.0), xytext=(0.06, 0.20), textcoords="axes fraction",
                 fontsize=8.5, color=SLATE,
                 arrowprops=dict(arrowstyle="-", color=SLATE, lw=0.6))
    ax1.text(0.04, 0.96,
             r"$\ell_0=-15.893017416442783$" + "\n"
             r"$u_0=-15.905985924280719$" + "\n"
             r"$\ell_0-u_0=0.01296850783793617$" + "\n"
             r"$c_{\rm M}=6{,}050{,}000{,}000,\ c_{\rm exact}=37{,}002$",
             transform=ax1.transAxes, ha="left", va="top", fontsize=8.3, color=SLATE,
             bbox=dict(boxstyle="round,pad=0.25", fc=TINT, ec=RULE, lw=0.5))
    ax1.set_xlim(1e10, 1e13)
    ax1.set_ylim(-0.012, 0.014)
    ax1.set_xlabel(r"nuclear charge $Z$")
    ax1.set_ylabel(r"certified lower bound on $E_{\rm M}-E_{\rm ex}$ (Ha)")
    ax1.set_title("(a) Certified Neon gap envelope", loc="left", fontsize=10)
    ax1.grid(visible=True, which="major")

    # (b) power-functional threshold Z0(alpha)
    alphas = np.linspace(0.535, 0.995, 260)
    zvals = np.array([power_threshold(a) for a in alphas], dtype=float)
    ax2.semilogy(alphas, zvals, color=NAVY, lw=1.5)
    ax2.axvline(0.5, color=CORAL, lw=0.9, ls="--")
    ax2.text(0.505, 2e15, r"$\alpha_c=1/2$" + "\n(FLSS endpoint)", fontsize=8.5, color=CORAL,
             ha="left", va="top")
    markers = [(3.0 / 5.0, 48010279012118003, "3/5", "p=1/2"),
               (2.0 / 3.0, 1561785796, "2/3", "p=1"),
               (3.0 / 4.0, 298243, "3/4", "p=2")]
    for a, z, lab, plab in markers:
        ax2.plot([a], [z], marker="o", ms=4.8, color=AMBER, zorder=5)
        dy = -34 if lab == "3/5" else 8
        ax2.annotate(f"$\\alpha={lab}$\n$Z_0={z:,.0f}$\n${plab}$",
                     xy=(a, z), xytext=(8, dy), textcoords="offset points",
                     fontsize=8.3, color=SLATE)
    ax2.plot([1.0], [57397], marker="s", ms=4.8, color=TEAL, zorder=5)
    ax2.annotate("$\\alpha=1$: $Z_0=57{,}397$", xy=(1.0, 57397), xytext=(-12, 12),
                 textcoords="offset points", fontsize=8.3, color=TEAL, ha="right")
    ax2.axhline(57397, color=TEAL, lw=0.7, ls=":")
    ax2.set_xlim(0.49, 1.02)
    ax2.set_ylim(3e4, 1e18)
    ax2.set_xlabel(r"power $\alpha$")
    ax2.set_ylabel(r"explicit threshold $Z_0(\alpha)$")
    ax2.set_title(r"(b) Power-functional threshold $Z_0(\alpha)$", loc="left", fontsize=10)
    ax2.set_xticks([0.5, 0.6, 0.7, 0.8, 0.9, 1.0])
    ax2.grid(visible=True, which="major")

    fig.savefig(OUT / "fig1_muller_q2_bounds.pdf")
    plt.close(fig)


if __name__ == "__main__":
    print("marker thresholds:",
          power_threshold((3, 4)), power_threshold((2, 3)), power_threshold((3, 5)),
          power_threshold(0.999))
    main()
