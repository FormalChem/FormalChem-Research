"""Quantitative structure figure for be-ionization (zero-box proof).

The Riccati knot/cut data are read from evidence/cert/riccati_certs.json;
the energy and occupation parameters are printed verbatim in the manuscript
(Section 1.2, Proposition 4.1, Theorem 5.3, Theorem 6.5, and Eq. (1.3)).
"""
from pathlib import Path
import json
import sys
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from matplotlib.lines import Line2D
import numpy as np

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    apply_formalchem_style, savefig_clean,
    NAVY, TEAL, AMBER, CORAL, SLATE, TINT, RULE,
)

HERE = Path(__file__).resolve().parent
CERT_JSON = HERE.parents[1] / "evidence" / "cert" / "riccati_certs.json"


def frac(pair):
    return pair[0] / pair[1]


def main():
    apply_formalchem_style()
    certs = json.loads(CERT_JSON.read_text())
    fig = plt.figure(figsize=(6.5, 3.15), layout="constrained")
    gs = GridSpec(2, 2, figure=fig, width_ratios=[1.62, 1.0], height_ratios=[1.0, 1.0],
                  hspace=0.10, wspace=0.10)

    # (a) Riccati certificate spans, exact knot data from JSON
    ax = fig.add_subplot(gs[:, 0])
    labels = []
    for idx, cert in enumerate(certs):
        y = len(certs) - 1 - idx
        rknots = [frac(k[0]) for k in cert["knots"]]
        rpos = [r for r in rknots if r > 0]
        r_end = rknots[-1]
        cuts = [frac(c) for c in cert["cuts"]]
        alpha = frac(cert["tailAlpha"])
        nseg = cert["summary"]["segments"]
        ell = cert["ell"]
        tau = frac(cert["tau"])
        ax.hlines(y, min(rpos), r_end, color=RULE, lw=4.0, alpha=0.85, zorder=1)
        ax.vlines(rpos, y - 0.16, y + 0.16, color=SLATE, lw=0.55, alpha=0.75, zorder=2)
        for c in cuts:
            ax.vlines(c, y - 0.36, y + 0.36, color=CORAL, lw=1.2, zorder=4)
        ax.plot([r_end], [y], marker="D", ms=4.5, color=NAVY, zorder=5)
        ax.hlines(y, r_end, 160.0, color=TEAL, lw=0.9, linestyle=(0, (3, 2)), zorder=2)
        labels.append(
            f"{cert['name']}: $\\ell={ell}$, $\\tau={cert['tau'][0]}/{cert['tau'][1]}$\n"
            f"{nseg} seg, $R_{{\\rm end}}={cert['knots'][-1][0][0]}/{cert['knots'][-1][0][1]}$, "
            f"$\\alpha_{{\\rm tail}}={cert['tailAlpha'][0]}/{cert['tailAlpha'][1]}$"
        )
    ax.set_xscale("log")
    ax.set_xlim(0.004, 150.0)
    ax.set_ylim(-1.7, len(certs) - 0.4)
    ax.set_yticks(range(len(certs)))
    ax.set_yticklabels(labels[::-1], fontsize=8.5)
    ax.set_xlabel(r"radial coordinate $r$ (log scale)")
    ax.set_title("(a) Riccati certificate spans",
                 loc="left", fontsize=10)
    ax.set_xticks([0.01, 0.1, 1, 10, 100])
    ax.set_xticklabels(["0.01", "0.1", "1", "10", "100"])
    ax.grid(axis="x", visible=True)
    ax.grid(axis="y", visible=False)
    ax.legend(handles=[
        Line2D([], [], color=SLATE, lw=0.8, label="rational knot"),
        Line2D([], [], color=CORAL, lw=1.2, label="cut $c_m$ (residue 1)"),
        Line2D([], [], marker="D", color="none", markerfacecolor=NAVY,
               markeredgecolor=NAVY, ms=4.5, label=r"$R_{\rm end}$"),
        Line2D([], [], color=TEAL, lw=0.9, ls=(0, (3, 2)), label=r"tail $y=\alpha_{\rm tail}/r$"),
    ], loc="lower right", fontsize=8.5, ncol=2, handlelength=1.4, columnspacing=0.9)

    # (b) Occupation margin
    axb = fig.add_subplot(gs[0, 1])
    N = np.arange(7, 26)
    margin = -191.0 / 200.0 + (6.0 / 35.0) * N
    axb.plot(N, margin, color=NAVY, lw=1.3)
    axb.axhline(0.0, color=SLATE, lw=0.6)
    axb.plot([7], [-191.0 / 200.0 + (6.0 / 35.0) * 7], marker="o", ms=5.0,
             color=TEAL, zorder=4)
    axb.annotate(r"$N=7$: $+49/200=0.245$ Ha",
                 xy=(7, 0.245), xytext=(10, 0.25), fontsize=8.5, color=TEAL,
                 arrowprops=dict(arrowstyle="-", color=TEAL, lw=0.6))
    axb.set_xlim(7, 25)
    axb.set_ylim(0, 3.0)
    axb.set_xlabel(r"electron number $N$")
    axb.set_ylabel("margin (Ha)")
    axb.set_title("(b) Pauli/Ky Fan occupation margin", loc="left", fontsize=10)
    axb.text(0.03, 0.97,
             r"$E_{\rm trial}=-14.4577397981$ Ha" + "\n"
             r"$U_0=-289/20=-14.45$ Ha" + "\n"
             r"trial margin $\approx 0.00774$ Ha",
             transform=axb.transAxes, ha="left", va="top", fontsize=8.5,
             color=SLATE, bbox=dict(boxstyle="round,pad=0.28", fc=TINT, ec=RULE, lw=0.5))

    # (c) Screen constant delta_N
    axc = fig.add_subplot(gs[1, 1])
    NN = np.arange(5, 13)
    delta = (791.0 * NN - 5427.0) / 1000.0
    axc.axhline(0.0, color=SLATE, lw=0.6)
    axc.plot(NN, delta, color=NAVY, lw=1.2)
    axc.plot([6], [(791.0 * 6 - 5427.0) / 1000.0], marker="X", ms=6.5, color=CORAL, zorder=5)
    axc.plot([7], [(791.0 * 7 - 5427.0) / 1000.0], marker="o", ms=5.0, color=TEAL, zorder=5)
    axc.annotate(r"$\delta_6=-681/1000<0$", xy=(6, -0.681), xytext=(5.08, 2.85),
                 fontsize=8.5, color=CORAL,
                 arrowprops=dict(arrowstyle="-", color=CORAL, lw=0.6))
    axc.annotate(r"$\delta_7=11/100>0$", xy=(7, 0.11), xytext=(5.08, 1.95),
                 fontsize=8.5, color=TEAL,
                 arrowprops=dict(arrowstyle="-", color=TEAL, lw=0.6))
    axc.set_xlim(5, 12)
    axc.set_ylim(-0.9, 4.8)
    axc.set_xlabel(r"electron number $N$")
    axc.set_ylabel(r"$\delta_N$")
    axc.set_title("(c) Homogeneous screen constant", loc="left", fontsize=10)
    axc.set_xticks([5, 6, 7, 8, 9, 10, 11, 12])

    fig.savefig(HERE / "fig1_riccati_structure.pdf")
    plt.close(fig)


if __name__ == "__main__":
    main()
