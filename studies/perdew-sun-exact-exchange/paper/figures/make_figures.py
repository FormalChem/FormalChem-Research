"""Generate quantitative figures for perdew-sun-exact-exchange.

All numbers are taken verbatim from the manuscript (Section 1.2, Table 1,
Section 7, and the abstract), except the two converted thresholds computed
from the exact formulas printed in the paper:
  C_PS    = 1.174 * C_Dirac,      C_Dirac = 3/4 (6/pi)^{1/3}
  C_0.867 = 0.867 * 2^{1/3}.
"""
from pathlib import Path
import math
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    apply_formalchem_style,
    NAVY, TEAL, AMBER, CORAL, SLATE, TINT, RULE,
)

OUT = Path(__file__).resolve().parent

C_Dirac = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_Dirac
C_0867 = 0.867 * 2.0 ** (1.0 / 3.0)
C1 = 1.0918171857861821
C1_unpol = C1 / 2.0 ** (1.0 / 3.0)
Fx_C1 = C1 / C_Dirac

# (axis label, plotted value, colour, printed bound with manuscript precision)
GLOBAL = [
    ("Lewin-Lieb-Seiringer (2022)", 1.2490, SLATE, r"$\leq 1.2490$"),
    ("Ye Li (PRA 2026)", 1.2097, SLATE, r"$\leq 1.2097$"),
    ("Additive-envelope barrier", 1.2089939655, AMBER, r"$1.2089939655\ldots$"),
    ("M1MellinCertified (Lean)", 1.1410331, TEAL, r"$\leq 1.1410331$"),
    ("Sub120 (Lean)", 1.1158556, TEAL, r"$\leq 1.1158556$"),
    ("Stage 7C (Lean)", 1.09235112, TEAL, r"$< 1.09235112$"),
    ("C++17/Arb (non-Lean)", 1.0922910773, CORAL, r"$\leq 1.0922910773$"),
    ("Stage 8 D=128 (Lean)", 1.091996806736, NAVY, r"$< 1.091996806736$"),
    ("Ye Li preprint, eq. S41", 1.091839180624, SLATE, r"$1.091839180624$"),
    ("Stage 8 D=512 (Lean)", 1.091839549855, NAVY, r"$< 1.091839549855$"),
]

NEAR = [
    (r"$C_1=C_2$ (conj. optimum)", C1, CORAL, r"$C_1=1.091817185786\ldots$"),
    ("Stage 8 D=512 (Lean)", 1.091839549855, NAVY, r"$< 1.091839549855$"),
    ("Ye Li preprint, eq. S41", 1.091839180624, SLATE, r"$1.091839180624$"),
    ("C++17/Arb (non-Lean)", 1.0922910773, CORAL, r"$\leq 1.0922910773$"),
    ("Stage 8 D=128 (Lean)", 1.091996806736, NAVY, r"$< 1.091996806736$"),
    ("Stage 7C (Lean)", 1.09235112, TEAL, r"$< 1.09235112$"),
]


def draw_ladder(ax, rows, xlim):
    ypos = list(range(len(rows)))
    ax.set_xlim(*xlim)
    ax.set_ylim(-0.7, len(rows) - 0.3)
    ax.invert_yaxis()
    ax.set_yticks(ypos)
    ax.set_yticklabels([r[0] for r in rows])
    for y, (name, value, color, _) in zip(ypos, rows):
        ax.plot([C1, value], [y, y], color=color, lw=1.4, solid_capstyle="round", alpha=0.85)
        ax.plot([value], [y], marker="o", ms=4.8, color=color, zorder=4)
    ax.axvline(C1, color=CORAL, lw=0.9, ls="--", zorder=1)
    ax.axvline(C_0867, color=AMBER, lw=0.9, ls=":", zorder=1)
    ax.axvline(C_PS, color=AMBER, lw=0.9, ls=":", zorder=1)


def main():
    apply_formalchem_style()
    fig = plt.figure(figsize=(6.5, 4.55), layout="constrained")
    gs = GridSpec(2, 2, figure=fig, height_ratios=[1.12, 1.0], width_ratios=[0.98, 1.02],
                  hspace=0.06, wspace=0.06)

    # (a) global ladder
    ax_a = fig.add_subplot(gs[0, :])
    draw_ladder(ax_a, GLOBAL, (1.0915, 1.275))
    # Reserve a blank band below the last row for the Lieb-Oxford note.
    ax_a.set_ylim(len(GLOBAL) + 1.8, -0.7)
    ax_a.set_xlabel(r"single-spin exact-exchange constant $C_{\mathrm{pol}}$")
    ax_a.set_title(r"(a) Certified upper bounds on $C_{\mathrm{pol}}$",
                   loc="left", fontsize=10)
    ax_a.grid(axis="x", visible=True)
    ax_a.grid(axis="y", visible=False)
    for y, (name, value, color, label) in enumerate(GLOBAL):
        ax_a.annotate(label, xy=(value, y), xytext=(4, 0), textcoords="offset points",
                      va="center", ha="left", fontsize=8.0, color=SLATE)
    ax_a.text(0.985, 0.02,
              "Many-body Lieb--Oxford constant $C_{\\mathrm{LO}}$ (Lieb--Oxford 1981)\n"
              "is a distinct functional and is not bounded on this $C_{\\mathrm{pol}}$ axis.",
              transform=ax_a.transAxes, ha="right", va="bottom", fontsize=8.5,
              color=SLATE, bbox=dict(boxstyle="round,pad=0.3", fc=TINT, ec=RULE, lw=0.5))

    # (b) tight window, extended past C_PS so both thresholds are visible
    ax_b = fig.add_subplot(gs[1, 0])
    draw_ladder(ax_b, NEAR, (1.091790, 1.092790))
    ax_b.set_ylim(len(NEAR) + 1.6, -0.7)
    ax_b.axvline(C_0867, color=AMBER, lw=1.0, ls="--", zorder=1)
    ax_b.axvline(C_PS, color=AMBER, lw=1.0, ls=":", zorder=1)
    ax_b.ticklabel_format(useOffset=False, style="plain", axis="x")
    ax_b.set_xticks([1.0918, 1.0921, 1.0924])
    ax_b.set_xticklabels(["1.0918", "1.0921", "1.0924"])
    ax_b.set_xlabel(r"$C_{\mathrm{pol}}$ (tight window)")
    ax_b.set_title(r"(b) Tight window near $C_1$", loc="left", fontsize=10)
    ax_b.grid(axis="x", visible=True)
    ax_b.grid(axis="y", visible=False)
    # All printed values sit in a dedicated column to the right of C_PS.
    x_col = 1.092460
    for y, (name, value, color, label) in enumerate(NEAR):
        if name.startswith(r"$C_1"):
            x_text, ha, dx = C1, "left", 4
        else:
            x_text, ha, dx = x_col, "left", 0
        ax_b.annotate(label, xy=(x_text, y), xytext=(dx, 0), textcoords="offset points",
                      va="center", ha=ha, fontsize=7.6, color=SLATE)
    # Threshold labels in the blank band below the rows, pointing away from each line.
    ax_b.text(C_0867 - 6e-6, 5.78, r"$C_{0.867}$", ha="right", va="center",
              fontsize=8.0, color=AMBER)
    ax_b.text(C_PS + 6e-6, 5.78, r"$C_{\mathrm{PS}}$", ha="left", va="center",
              fontsize=8.0, color=AMBER)

    # (c) three normalisations
    ax_c = fig.add_subplot(gs[1, 1])
    norms = [
        (r"$C_{\mathrm{pol}}$", C1, 1.091839549855, C_0867,
         "1.091839549855", "1.092351550"),
        (r"$C/2^{1/3}$", C1_unpol, 0.866593625011, 0.867,
         "0.866593625011", "0.867000000"),
        (r"$F_x$", Fx_C1, 1.173357712963, 1.174,
         "1.173357712963", "1.174000000"),
    ]
    ax_c.set_xlim(-0.02, 1.42)
    ax_c.set_ylim(-0.7, len(norms) - 0.3)
    ax_c.invert_yaxis()
    ax_c.set_yticks(range(len(norms)))
    ax_c.set_yticklabels([n[0] for n in norms])
    for y, (name, base, bound, thr, btxt, ttxt) in enumerate(norms):
        u = (bound - base) / (thr - base)
        ax_c.hlines(y, 0, 1, color=RULE, lw=2.0, alpha=0.9)
        ax_c.plot([0], [y], marker="*", ms=7.5, color=CORAL, zorder=4)
        ax_c.plot([u], [y], marker="o", ms=5.0, color=NAVY, zorder=5)
        ax_c.axvline(1.0, color=AMBER, lw=0.9, ls="--")
        ax_c.annotate(f"$<{btxt}$", xy=(u, y), xytext=(5, -8), textcoords="offset points",
                      ha="left", va="top", fontsize=8.0, color=NAVY)
        ax_c.annotate(f"thr ${ttxt}$", xy=(1.0, y), xytext=(4, 0), textcoords="offset points",
                      ha="left", va="center", fontsize=8.0, color=AMBER)
    ax_c.set_xlabel(r"$(x-C_1)/(\mathrm{threshold}-C_1)$")
    ax_c.set_title(r"(c) Stage 8 D=512 normalisations", loc="left", fontsize=10)
    ax_c.grid(axis="x", visible=True)
    ax_c.grid(axis="y", visible=False)
    ax_c.set_xticks([0.0, 0.5, 1.0])
    ax_c.set_xticklabels(["0", "0.5", "1"])

    fig.savefig(OUT / "fig1_certified_bounds.pdf")
    plt.close(fig)


if __name__ == "__main__":
    main()
