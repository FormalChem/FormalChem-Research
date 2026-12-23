"""Generate the vector figure for the Morse8 manuscript.

All numerical inputs are taken verbatim from the manuscript:
  * the D2d orbit model M(x) (eq. d2d-model) and its 27-digit rational centre
    c0..c3 (Section 2.2),
  * the seven distance orbits and pair energies of Table 2,
  * the certified energy levels E_8(Y*) = -22.042900790869, U_8 = -2204290079/10^8,
    and the seven-point retained floor L_7 = -4388240251/250000000.
No value is fitted or invented.
"""
from __future__ import annotations

import itertools
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    apply_formalchem_style, savefig_clean,
    NAVY, TEAL, AMBER, CORAL, SLATE, RULE, TINT,
)

# ---------------------------------------------------------------------------
# Exact inputs from the manuscript
# ---------------------------------------------------------------------------
X0 = 0.486132545644779941741205282
X1 = 0.619885927847640138462401746
X2 = 0.743995832278817498323181252
X3 = 0.197597133961206031990259595
M = np.array([
    [-X0, 0.0, -X2],
    [X0, 0.0, -X2],
    [0.0, X0, X2],
    [0.0, -X0, X2],
    [0.0, X1, -X3],
    [X1, 0.0, X3],
    [-X1, 0.0, X3],
    [0.0, -X1, -X3],
])

U8 = -2204290079 / 10**8
E8 = -22.0429007908689
L7 = -4388240251 / 250000000
WEAK_THRESHOLD = -0.3

# Table 2: (multiplicity, distance r_k, pair energy V_3(r_k))
ORBITS = [
    (4, 0.951045362390, -0.974973919073),
    (8, 0.958715261692, -0.982615352825),
    (4, 0.961610959009, -0.985101125934),
    (2, 0.972265091290, -0.992471960615),
    (2, 1.239771855695, -0.736918735447),
    (4, 1.452540594193, -0.448354967222),
    (4, 1.639136631786, -0.272369131808),
]


def morse(r, rho=3.0):
    return np.exp(-2.0 * rho * (r - 1.0)) - 2.0 * np.exp(-rho * (r - 1.0))


def main() -> None:
    apply_formalchem_style()
    plt.rcParams["axes.grid"] = True
    fig = plt.figure(figsize=(6.9, 2.55))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.05, 1.20, 1.05], wspace=0.42,
                          left=0.055, right=0.985, bottom=0.19, top=0.89)

    # ---------------- (a) Morse pair potential ----------------
    ax = fig.add_subplot(gs[0, 0])
    r = np.linspace(0.0, 2.65, 700)
    ax.plot(r, morse(r), color=NAVY, lw=1.4, zorder=3)
    ax.axhline(WEAK_THRESHOLD, color=AMBER, ls="--", lw=0.9, zorder=2)
    ax.axhline(-1.0, color=RULE, ls=":", lw=0.8, zorder=1)
    ax.text(2.62, WEAK_THRESHOLD - 0.08, r"$V_3=-0.3$", color=AMBER,
            ha="right", va="top", fontsize=7.6)
    ax.plot([1.0], [-1.0], marker="o", ms=4.0, color=NAVY, zorder=5)
    ax.annotate(r"$(1,-1)$", xy=(1.0, -1.0), xytext=(1.22, -1.06),
                fontsize=7.6, color=NAVY, va="center",
                arrowprops=dict(arrowstyle="-", color=NAVY, lw=0.5))
    orbit_colors = [NAVY, TEAL, AMBER, CORAL, SLATE, "#5B21B6", "#0F766E"]
    for (mult, rk, vk), col in zip(ORBITS, orbit_colors):
        ax.plot([rk], [vk], marker="o", ms=4.0, color=col, mec="white",
                mew=0.5, zorder=6)
    ax.annotate("7 orbit distances", xy=(1.64, -0.272), xytext=(1.42, 0.42),
                fontsize=7.4, color=SLATE,
                arrowprops=dict(arrowstyle="-", color=SLATE, lw=0.5))
    ax.text(0.95, 1.66, r"$V_3(0)\approx 363.26$",
            fontsize=7.4, color=SLATE)
    ax.set_xlim(0.0, 2.65)
    ax.set_ylim(-1.18, 1.98)
    ax.set_xlabel(r"pair distance $r$")
    ax.set_ylabel(r"$V_3(r)$")
    ax.set_title(r"(a) Morse potential ($\rho=3$)", loc="left", pad=5)

    # ---------------- (b) D2d snub disphenoid ----------------
    ax3 = fig.add_subplot(gs[0, 1], projection="3d")
    ax3.set_proj_type("ortho")
    pairs = list(itertools.combinations(range(8), 2))
    for i, j in pairs:
        rk = float(np.linalg.norm(M[i] - M[j]))
        if rk >= 1.5:
            col, lw, ls = CORAL, 1.1, (0, (3, 2))
        elif rk >= 1.0:
            col, lw, ls = TEAL, 0.9, "-"
        else:
            col, lw, ls = NAVY, 0.85, "-"
        ax3.plot([M[i, 0], M[j, 0]], [M[i, 1], M[j, 1]], [M[i, 2], M[j, 2]],
                 color=col, lw=lw, ls=ls, alpha=0.9)
    ax3.scatter(M[:, 0], M[:, 1], M[:, 2], s=26, color="white",
                edgecolor=NAVY, linewidth=0.9, depthshade=False, zorder=10)
    for i in range(8):
        ax3.text(M[i, 0] * 1.34, M[i, 1] * 1.34, M[i, 2] * 1.34, str(i),
                 fontsize=7.0, color=NAVY, ha="center", va="center",
                 bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.88),
                 zorder=20)
    lim = 0.96
    ax3.set_xlim(-lim, lim)
    ax3.set_ylim(-lim, lim)
    ax3.set_zlim(-lim, lim)
    ax3.set_box_aspect((1, 1, 1))
    ax3.view_init(elev=18, azim=28)
    ax3.set_axis_off()
    ax3.set_title(r"(b) $D_{2d}$ rational centre $M(c)$", loc="left", pad=0)
    ax3.text2D(0.02, 0.01,
               r"$28$ pairs $=7$ orbits; $E_8(M(c))\approx-22.04290079$",
               transform=ax3.transAxes, fontsize=7.0, color=SLATE)

    # ---------------- (c) upper witness vs numerical energy ----------------
    axc = fig.add_subplot(gs[0, 2])
    gap = (U8 - E8) * 1e9          # 0.8689 in units of 1e-9
    axc.set_xlim(-3.55, 2.75)
    axc.set_ylim(-0.62, 0.78)
    axc.axvline(0.0, color=NAVY, lw=1.0)
    axc.plot([0.0], [0.0], marker="o", ms=5.0, color=NAVY, zorder=4)
    axc.plot([-gap], [0.0], marker="o", ms=5.0, color=TEAL, zorder=4)
    axc.annotate("", xy=(-gap, -0.20), xytext=(0.0, -0.20),
                 arrowprops=dict(arrowstyle="<->", color=SLATE, lw=0.8))
    axc.text(-gap / 2, -0.32, r"$\approx 8.69\times10^{-10}$", fontsize=7.0,
             color=SLATE, ha="center", va="top",
             bbox=dict(boxstyle="round,pad=0.12", fc=TINT, ec="none", alpha=0.92))
    axc.text(0.14, 0.42, r"$U_8$ (certified)", fontsize=6.8, color=NAVY, ha="left")
    axc.text(0.14, 0.22, r"$-22.04290079$", fontsize=6.4, color=NAVY, ha="left")
    axc.text(-gap - 0.14, 0.42, r"$E_8(Y^\star)$ (est.)", fontsize=6.8, color=TEAL,
             ha="right")
    axc.text(-gap - 0.14, 0.22, r"$-22.042900790869$", fontsize=6.1, color=TEAL,
             ha="right")
    axc.text(-3.35, -0.54, r"$L_7=-17.552961004$ (off scale)", fontsize=6.3,
             color=SLATE, bbox=dict(boxstyle="round,pad=0.08", fc=TINT, ec="none", alpha=0.9))
    axc.set_yticks([])
    axc.set_xlabel(r"energy $-\,U_8$ ($10^{-9}$)")
    axc.set_title("(c) witness margin (est.)", loc="left", pad=5)
    axc.grid(axis="y", visible=False)
    axc.set_facecolor(TINT)

    out = Path(__file__).resolve().parent / "figures" / "fig_morse_landscape.pdf"
    savefig_clean(fig, out)
    plt.close(fig)
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
