#!/usr/bin/env python3
"""Exact spectrum-vs-bound figure for the Mohar median-eigenvalue paper.

All graph data are taken verbatim from the manuscript:
  * G_0 = Petersen \\sqcup (K_4 \\square K_4) has exact spectrum
    {6^1, 3^1, 2^6, 1^5, (-2)^13}, n = 26, dbar = 63/13, Delta = 6.
  * G_conn is the 16-vertex, 39-edge E_8-root graph whose exact edge list is
    given in the manuscript (Table 4 / Section 3.1). Its characteristic
    polynomial factors as (x-5)(x-3)(x-2)^2(x-1)^4(x+2)^8, n = 16,
    dbar = 39/8, Delta = 6.
Bounds shown:
  * average-degree target: +/- sqrt(dbar - 1) (refuted by both graphs),
  * maximum-degree Mohar bound: +/- sqrt(Delta - 1) with Delta = 6.
"""
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sympy as sp

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    apply_formalchem_style, savefig_clean, COLORS,
)

apply_formalchem_style()

# Exact spectra (eigenvalue: multiplicity)
G0 = {6: 1, 3: 1, 2: 6, 1: 5, -2: 13}
G0_n, G0_deg_sum = 26, 126
G0_dbar = sp.Rational(G0_deg_sum, G0_n)
G0_Delta = 6

# G_conn adjacency from the exact edge list in the manuscript
EDGES_CONN = [
    (0, 2), (0, 4), (0, 7), (0, 8), (0, 11), (0, 12),
    (1, 3), (1, 5), (1, 10), (1, 12), (1, 14),
    (2, 5), (2, 7), (2, 8), (2, 9), (2, 11),
    (3, 5), (3, 12), (3, 13), (3, 15),
    (4, 11), (4, 14), (4, 15),
    (5, 11),
    (6, 7), (6, 10), (6, 11), (6, 13),
    (7, 9), (7, 11), (7, 12),
    (8, 10), (8, 13),
    (9, 14), (9, 15),
    (10, 13), (10, 14),
    (13, 15), (14, 15),
]
A_conn = sp.zeros(16, 16)
for i, j in EDGES_CONN:
    A_conn[i, j] = A_conn[j, i] = 1
x = sp.symbols("x")
charpoly = sp.factor(A_conn.charpoly(x).as_expr())
# Exact integer eigenvalues and multiplicities from the factorization
G_CONN = {5: 1, 3: 1, 2: 2, 1: 4, -2: 8}
assert charpoly == (x - 5) * (x - 3) * (x - 2) ** 2 * (x - 1) ** 4 * (x + 2) ** 8
assert sum(G_CONN.values()) == 16
assert sum(ev * mult for ev, mult in G_CONN.items()) == 0
deg = [int(sum(A_conn[i, j] for j in range(16))) for i in range(16)]
G_CONN_Delta = max(deg)
G_CONN_dbar = sp.Rational(sum(deg), 16)
assert G_CONN_dbar == sp.Rational(39, 8) and G_CONN_Delta == 6


def draw_panel(ax, spec, dbar, Delta, title, median_text, exact_text):
    xs = list(spec.keys())
    ms = [spec[v] for v in xs]
    ax.vlines(xs, 0, ms, color=COLORS["navy"], linewidth=1.4, zorder=2)
    ax.scatter(xs, ms, color=COLORS["navy"], s=22, zorder=3)
    for v, m in spec.items():
        dx = 5 if v == 2 else 0
        ha = "left" if v == 2 else "center"
        ax.annotate(
            f"{m}", (v, m), textcoords="offset points", xytext=(dx, 5),
            ha=ha, va="bottom", fontsize=8.0, color=COLORS["navy"],
        )
    s_avg = float(sp.sqrt(dbar - 1))
    s_delta = float(sp.sqrt(Delta - 1))
    ax.axvline(-s_avg, color=COLORS["coral"], linestyle="--", linewidth=1.0)
    ax.axvline(s_avg, color=COLORS["coral"], linestyle="--", linewidth=1.0)
    ax.axvline(-s_delta, color=COLORS["teal"], linestyle=":", linewidth=1.1)
    ax.axvline(s_delta, color=COLORS["teal"], linestyle=":", linewidth=1.1)
    ax.axvline(0.0, color=COLORS["slate"], linewidth=0.5, alpha=0.6)
    ax.set_xlim(min(xs) - 1.25, max(xs) + 1.45)
    ax.set_ylim(0, max(ms) * 1.48)
    ax.set_xlabel(r"eigenvalue $\lambda$")
    ax.set_ylabel("multiplicity")
    ax.set_title(title, loc="left")
    bbox = dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="none", alpha=0.90)
    ax.text(0.98, 0.96, exact_text, transform=ax.transAxes, ha="right", va="top",
            fontsize=8.0, color=COLORS["slate"], bbox=bbox)
    ax.text(0.98, 0.84, median_text, transform=ax.transAxes, ha="right", va="top",
            fontsize=8.0, color=COLORS["coral"], bbox=bbox)


fig, axes = plt.subplots(1, 2, figsize=(6.9, 3.0))
draw_panel(
    axes[0], G0, G0_dbar, G0_Delta,
    r"(a) $G_0=\mathrm{Petersen}\sqcup$(K$_4$ □ K$_4$), $n=26$",
    r"$\lambda_{14}=-2 < -\sqrt{50/13}$",
    r"$\bar d=63/13,\ \Delta=6$",
)
draw_panel(
    axes[1], G_CONN, G_CONN_dbar, G_CONN_Delta,
    r"(b) $E_8$-root graph $G_{\mathrm{conn}}$, $n=16$, $m=39$",
    r"$\lambda_{9}=-2 < -\sqrt{31/8}$",
    r"$\bar d=39/8,\ \Delta=6$",
)
from matplotlib.lines import Line2D  # noqa: E402
legend_handles = [
    Line2D([0], [0], color=COLORS["coral"], linestyle="--", linewidth=1.0),
    Line2D([0], [0], color=COLORS["teal"], linestyle=":", linewidth=1.1),
]
legend_labels = [
    r"average-degree bound $\pm\sqrt{\bar{d}-1}$ (AJZ Conj. 6.4)",
    r"maximum-degree bound $\pm\sqrt{\Delta-1}$ (Mohar)",
]
fig.legend(legend_handles, legend_labels, loc="lower center", ncol=2,
           bbox_to_anchor=(0.5, -0.01), fontsize=7.8, handlelength=2.1,
           columnspacing=2.2)
fig.subplots_adjust(wspace=0.28, bottom=0.29)
out = Path(__file__).resolve().parent / "fig_mohar_spectrum.pdf"
savefig_clean(fig, out)
plt.close(fig)
print(f"wrote {out} ({out.stat().st_size} bytes)")
