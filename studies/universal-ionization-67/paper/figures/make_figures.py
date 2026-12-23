"""Quantitative comparison of universal ionization bounds.

All formulas and constants are taken verbatim from the manuscript
(Theorem 1.1 / Eq. (3), Table 1, Eqs. (27) and (30), and Section 6.1).  The
Fefferman-Seco bound Z + C Z^(5/7) is not plotted because its constant C
is not explicit.
"""
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    apply_formalchem_style,
    NAVY, TEAL, AMBER, CORAL, SLATE, TINT, RULE,
)

OUT = Path(__file__).resolve().parent


def curves(Z):
    return {
        "ours": 160.0 * Z ** (6.0 / 7.0),
        "uniform": 180.0 * Z ** (8.0 / 9.0),
        "interface": (16077.0 / 100.0) * Z ** (6.0 / 7.0),
        "nam": 0.22 * Z + 3.0 * Z ** (1.0 / 3.0),
        "lieb": Z + 1.0,
        "kinetic": (100000.0 / 94807.0 - 1.0) * Z + (34.0 / 5.0) * Z ** (1.0 / 3.0),
    }


def main():
    apply_formalchem_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.5, 3.35), layout="constrained")

    style = {
        "ours": dict(color=NAVY, lw=1.7, zorder=5),
        "uniform": dict(color=TEAL, lw=1.2, ls="-", zorder=4),
        "interface": dict(color=TEAL, lw=1.0, ls=":", zorder=4),
        "nam": dict(color=AMBER, lw=1.0, ls="-", zorder=3),
        "lieb": dict(color=CORAL, lw=1.0, ls="--", zorder=3),
        "kinetic": dict(color=SLATE, lw=1.0, ls="-.", zorder=3),
    }
    labels = {
        "ours": r"$Z+160Z^{6/7}$ (this paper)",
        "uniform": r"$Z+180Z^{8/9}$ (Stage 7)",
        "interface": r"$Z+\frac{16077}{100}Z^{6/7}$ (interface)",
        "nam": r"$1.22Z+3Z^{1/3}$ (Nam 2012)",
        "lieb": r"$2Z+1$ (Lieb 1984)",
        "kinetic": r"$\frac{100000}{94807}Z+\frac{34}{5}Z^{1/3}$ (kinetic)",
    }

    # (a) log-log excess over Z
    Z = np.logspace(0, 26, 600)
    ex = curves(Z)
    for key in ["lieb", "nam", "kinetic", "uniform", "interface", "ours"]:
        ax1.loglog(Z, ex[key], **style[key])
    ax1.set_xlim(1, 1e26)
    ax1.set_ylim(1, 1e27)
    ax1.set_xlabel(r"nuclear charge $Z$")
    ax1.set_ylabel(r"excess bound $N_{\max}(Z)-Z$")
    ax1.set_title("(a) Log-log excess above $Z$", loc="left", fontsize=10)
    ax1.grid(which="major", visible=True)
    ax1.grid(which="minor", visible=False)
    # exact proof split and numerical crossover (computed from the displayed formulas)
    z_split = 50.0 ** 14
    ax1.axvline(z_split, color=AMBER, lw=0.8, ls="--", alpha=0.8)

    # (b) linear-scale small-Z comparison
    Zs = np.linspace(1, 12, 400)
    exs = curves(Zs)
    for key in ["lieb", "nam", "kinetic", "uniform", "interface", "ours"]:
        ax2.plot(Zs, Zs + exs[key], **style[key])
    ax2.set_xlim(1, 12)
    ax2.set_ylim(0, 1950)
    ax2.set_xlabel(r"nuclear charge $Z$")
    ax2.set_ylabel(r"upper bound on $N_c(Z)$")
    ax2.set_title("(b) Linear-scale small-$Z$ window", loc="left", fontsize=10)
    ax2.set_xticks(range(1, 13))
    ax2.grid(visible=True)
    ax2.text(0.03, 0.96,
             "Valid for every integer $Z\\geq 1$;\n"
             "the kinetic and Lieb bounds are\n"
             "numerically tighter at small $Z$.",
             transform=ax2.transAxes, ha="left", va="top", fontsize=7.8, color=SLATE,
             bbox=dict(boxstyle="round,pad=0.22", fc=TINT, ec=RULE, lw=0.5))

    # Shared legend below both panels, clear of every curve.
    fig.legend(
        handles=[Line2D([], [], **style[k], label=labels[k])
                 for k in ["ours", "uniform", "interface", "kinetic", "nam", "lieb"]],
        loc="outside lower center", ncol=3, fontsize=8.0,
        handlelength=1.6, labelspacing=0.25, columnspacing=1.2,
    )

    fig.savefig(OUT / "fig1_ionization_bounds.pdf")
    plt.close(fig)


if __name__ == "__main__":
    main()
