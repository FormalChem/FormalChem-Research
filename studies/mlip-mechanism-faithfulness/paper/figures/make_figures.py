#!/usr/bin/env python3
"""Generate the three vector figures for the M1 faithfulness paper.

All numerical series in Figures 2 and 3(c) are read directly from
``studies/mlip-mechanism-faithfulness/evidence/benchmark_results.json``.
The schematic architecture (Figure 1) and the analytic counterexample panels
in Figure 3 use only the closed-form expressions proved in the paper.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Rectangle
from matplotlib.gridspec import GridSpec

HERE = Path(__file__).resolve().parent
STUDY = HERE.parents[1]
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO / "templates"))

from formalchem_figstyle import (  # noqa: E402
    apply_formalchem_style,
    savefig_clean,
    COLORS,
    PALETTE,
)

NAVY = COLORS["navy"]
TEAL = COLORS["teal"]
AMBER = COLORS["amber"]
CORAL = COLORS["coral"]
SLATE = COLORS["slate"]
TINT = COLORS["tint"]
RULE = COLORS["rule"]

DATA = json.loads((STUDY / "evidence" / "benchmark_results.json").read_text())


# ---------------------------------------------------------------------------
# Figure 1: end-to-end error-transfer architecture
# ---------------------------------------------------------------------------
def fig_architecture():
    apply_formalchem_style()
    fig, ax = plt.subplots(figsize=(7.2, 4.9))
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 70)
    ax.axis("off")

    def box(x, y, w, h, text, fc=COLORS["tint"], ec=NAVY, lw=0.7, fs=6.8, bold=False):
        patch = FancyBboxPatch(
            (x, y), w, h,
            boxstyle="round,pad=0.25,rounding_size=0.9",
            linewidth=lw, edgecolor=ec, facecolor=fc, zorder=2,
        )
        ax.add_patch(patch)
        ax.text(
            x + w / 2, y + h / 2, text,
            ha="center", va="center", fontsize=fs,
            color=NAVY, zorder=3,
            fontweight="bold" if bold else "normal",
            linespacing=1.28,
        )
        return patch

    def arrow(x0, y0, x1, y1, color=SLATE, style="-|>", lw=0.9, ls="-"):
        ax.add_patch(FancyArrowPatch(
            (x0, y0), (x1, y1), arrowstyle=style,
            mutation_scale=8, linewidth=lw, color=color,
            linestyle=ls, zorder=1, shrinkA=1, shrinkB=1,
        ))

    # Column headers
    ax.text(12.0, 66.0, "Local potential-surface\nbudgets", ha="center", va="center",
            fontsize=7.6, fontweight="bold", color=NAVY, linespacing=1.2)
    ax.text(38.0, 66.0, "A: local persistence\n(A1--A3)", ha="center", va="center",
            fontsize=7.6, fontweight="bold", color=NAVY, linespacing=1.2)
    ax.text(64.5, 66.0, "Observable map", ha="center", va="center",
            fontsize=7.6, fontweight="bold", color=NAVY)
    ax.text(89.0, 66.0, "B: correlated\ncertification", ha="center", va="center",
            fontsize=7.6, fontweight="bold", color=NAVY, linespacing=1.2)

    # Pillar A inputs
    box(1.0, 40.0, 22.0, 19.0,
        "Euclidean slice $E$; $V,\\tilde V\\in C^2$\n"
        "on $\\bar B(x,R)$; gap $\\gamma>0$\n"
        "$\\|\\tilde V-V\\|\\leq\\varepsilon_E$\n"
        "$\\|\\nabla(\\tilde V-V)\\|\\leq\\varepsilon_F$\n"
        "$\\|\\nabla^2(\\tilde V-V)\\|_{\\mathrm{op}}\\leq\\varepsilon_H$\n"
        "Hessian Lipschitz $L$",
        fs=6.3)

    # Pillar A theorem boxes
    box(26.5, 52.5, 23.5, 7.0,
        "A1  unique continuation\n"
        "$\\|\\tilde x-x\\|\\leq 2\\varepsilon_F/\\gamma$",
        fc="white", ec=TEAL, lw=0.9, fs=6.7)
    box(26.5, 43.3, 23.5, 7.0,
        "A2  Morse inertia kept\n"
        "$(1,\\,d-1)$ stays definite",
        fc="white", ec=TEAL, lw=0.9, fs=6.7)
    box(26.5, 32.8, 23.5, 8.6,
        "A3  value and barrier error\n"
        "$|\\Delta\\tilde G-\\Delta G|$\n"
        "$\\leq 2D+2GF^2(\\gamma^{-2}+\\gamma'^{-2})$",
        fc="white", ec=TEAL, lw=0.9, fs=6.4)

    # Observable map
    box(52.5, 43.0, 24.0, 16.5,
        "free-energy composition\n"
        "$G_i=V(x_i)+G_i^{\\mathrm{vib}}+G_i^{\\mathrm{solv}}+G_i^{\\mathrm{ref}}$\n"
        "$\\tilde G_i=W(\\tilde x_i)+\\tilde G_i^{\\mathrm{vib}}+\\tilde G_i^{\\mathrm{solv}}+\\tilde G_i^{\\mathrm{ref}}$\n"
        "$\\varepsilon_{\\mathrm{eff}}=\\varepsilon_{\\mathrm{el}}+\\varepsilon_{\\mathrm{corr}}$\n"
        "$Z_i=\\Delta G^{\\ddagger}_{\\mathrm{fwd},i}+G_i$",
        fs=6.2)
    box(52.5, 32.8, 24.0, 8.0,
        "admissible error box\n"
        "$|\\tilde G_i-G_i|\\leq\\varepsilon_{\\mathrm{eff},i}$",
        fc="white", ec=AMBER, lw=0.9, fs=6.6)

    # Pillar B boxes
    box(79.5, 52.0, 19.5, 7.6, "B1--B2  exact robust\nrankings (OER, DRC, HER)", fc="white", ec=TEAL, lw=0.9, fs=6.4)
    box(79.5, 43.2, 19.5, 7.4, "B3  isolated-peak window\n$2\\sqrt{\\varepsilon/\\kappa}$", fc="white", ec=TEAL, lw=0.9, fs=6.4)
    box(79.5, 32.8, 19.5, 9.0, "B4  shared-error DRC\nand kinetic transfer", fc="white", ec=TEAL, lw=0.9, fs=6.4)

    # Arrows
    arrow(23.3, 51.0, 26.2, 55.5)
    arrow(23.3, 49.5, 26.2, 46.8)
    arrow(23.3, 48.0, 26.2, 37.2)
    arrow(50.3, 55.5, 52.2, 52.0)
    arrow(50.3, 46.8, 52.2, 50.0)
    arrow(50.3, 36.5, 52.2, 37.0)
    arrow(76.8, 52.0, 79.2, 55.0)
    arrow(76.8, 48.0, 79.2, 46.8)
    arrow(76.8, 35.8, 79.2, 37.2)

    # Counterexample boundary strip
    box(1.0, 16.5, 98.0, 11.5,
        "Sharp boundaries and counterexamples.  "
        "A4: arbitrarily small $(\\varepsilon_E,\\varepsilon_F)$ flip the Morse index;\n"
        "cubic critical points vanish at $\\varepsilon_F=\\gamma^2/(2L)$;  "
        "$\\Delta\\tilde V$ keeps the relative barrier error at $1$.\n"
        "B5: equal or smaller post-hoc MAE reverses the OER ranking.",
        fc="white", ec=CORAL, lw=0.9, fs=6.7)

    # Future work note
    box(1.0, 7.5, 98.0, 5.5,
        "Out of scope: collision-free and collapse-free molecular dynamics (separate follow-up study).",
        fc=COLORS["tint"], ec=RULE, lw=0.6, fs=6.7)

    # Arrow from map to counterexample strip
    arrow(64.5, 32.2, 64.5, 28.4, color=CORAL, ls="--", lw=0.8)

    savefig_clean(fig, HERE / "fig1_architecture.pdf")
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 2: coverage and safety benchmark
# ---------------------------------------------------------------------------
def _task(eps_index: float, name: str):
    for res in DATA["results"]:
        if abs(res["epsilon_eV"] - eps_index) < 1e-9:
            return res["tasks"][name]
    raise KeyError((eps_index, name))


def fig_benchmark():
    apply_formalchem_style()
    eps_list = [r["epsilon_eV"] for r in DATA["results"]]

    fig = plt.figure(figsize=(7.2, 5.55))
    gs = GridSpec(2, 3, figure=fig, hspace=0.62, wspace=0.42,
                  left=0.065, right=0.985, top=0.93, bottom=0.085)

    panels = [
        ("oer_dominant_term", "(a) OER dominant-step term", TEAL),
        ("drc_independent", "(b) OER physical DRC", AMBER),
        ("oer_shared", "(c) OER shared-offset ranking", PALETTE[5]),
        ("her_a2_shared", "(d) HER $a=2$ shared ranking", PALETTE[6]),
    ]
    for idx, (task, title, color) in enumerate(panels):
        ax = fig.add_subplot(gs[0, idx]) if idx < 3 else fig.add_subplot(gs[1, 0])
        lip = [100 * _task(e, task)["lipschitz"]["coverage"] for e in eps_list]
        ex = [100 * _task(e, task)["exact"]["coverage"] for e in eps_list]
        ax.plot(eps_list, lip, marker="o", ms=3.2, ls="--", color=SLATE,
                label="uniform Lipschitz")
        ax.plot(eps_list, ex, marker="s", ms=3.2, ls="-", color=color,
                label="exact correlated")
        ax.set_xlim(0.015, 0.155)
        ax.set_ylim(-5, 108)
        ax.set_xticks([0.02, 0.05, 0.10, 0.15])
        ax.set_xticklabels(["0.02", "0.05", "0.10", "0.15"])
        ax.set_title(title, fontsize=8.6, pad=4)
        ax.set_xlabel(r"$\varepsilon$ (eV)", fontsize=8.3)
        ax.set_ylabel("certified coverage (%)", fontsize=8.3)
        ax.tick_params(labelsize=7.4)
        if idx == 0:
            ax.legend(loc="lower left", fontsize=6.8, handlelength=1.4)
        # annotate epsilon = 0.10
        i10 = 2
        ax.annotate(f"{ex[i10]:.1f}%", (0.10, ex[i10]),
                    xytext=(0.088, min(ex[i10] + 22, 95)),
                    fontsize=7.0, color=color, ha="right",
                    arrowprops=dict(arrowstyle="-", lw=0.5, color=color))
        ax.annotate(f"{lip[i10]:.1f}%", (0.10, lip[i10]),
                    xytext=(0.112, max(lip[i10] - 20, 3)),
                    fontsize=7.0, color=SLATE, ha="left",
                    arrowprops=dict(arrowstyle="-", lw=0.5, color=SLATE))

    # Panel (e): grouped bars at epsilon = 0.10
    ax = fig.add_subplot(gs[1, 1])
    bar_tasks = [
        ("oer_dominant_term", "B1term"),
        ("drc_independent", "B1drc"),
        ("oer_shared", "OER sh."),
        ("oer_product", "OER prod."),
        ("her_a2_product", "HER $a$=2 p."),
        ("her_a2_shared", "HER $a$=2 s."),
    ]
    y = np.arange(len(bar_tasks))
    lip = [100 * _task(0.10, t)["lipschitz"]["coverage"] for t, _ in bar_tasks]
    ex = [100 * _task(0.10, t)["exact"]["coverage"] for t, _ in bar_tasks]
    h = 0.36
    ax.barh(y + h / 2, lip, height=h, color=SLATE, alpha=0.65, label="Lipschitz")
    ax.barh(y - h / 2, ex, height=h, color=TEAL, alpha=0.95, label="exact")
    ax.set_yticks(y)
    ax.set_yticklabels([lab for _, lab in bar_tasks], fontsize=7.2)
    ax.invert_yaxis()
    ax.set_xlim(0, 132)
    ax.set_xlabel("coverage at $\\varepsilon=0.10$ eV (%)", fontsize=8.1)
    ax.set_title("(e) Coverage at $\\varepsilon=0.10$ eV", fontsize=8.6, pad=4)
    ax.tick_params(axis="x", labelsize=7.4)
    ax.legend(loc="upper right", fontsize=6.8, handlelength=1.2)
    for yi, v in zip(y, ex):
        ax.text(min(v + 2, 106), yi - h / 2, f"{v:.1f}", va="center",
                fontsize=6.5, color=TEAL)
    for yi, v in zip(y, lip):
        ax.text(min(v + 2, 106), yi + h / 2, f"{v:.1f}", va="center",
                fontsize=6.5, color=SLATE)

    # Panel (f): silent error in accepted set at epsilon = 0.10
    ax = fig.add_subplot(gs[1, 2])
    mae_tasks = [
        ("oer_dominant_term", "B1term"),
        ("drc_independent", "B1drc"),
        ("oer_shared", "OER sh."),
        ("oer_product", "OER prod."),
        ("her_a2_product", "HER $a$=2 p."),
        ("her_a2_shared", "HER $a$=2 s."),
    ]
    mae = [100 * _task(0.10, t)["mae"]["accepted_error_rate"] for t, _ in mae_tasks]
    exact_err = [100 * _task(0.10, t)["exact"]["accepted_error_rate"] for t, _ in mae_tasks]
    y2 = np.arange(len(mae_tasks))
    colors = [CORAL if v == max(mae) else AMBER for v in mae]
    ax.barh(y2, mae, height=0.52, color=colors, alpha=0.9)
    ax.plot(exact_err, y2, "o", color=TEAL, ms=4.2, label="exact certifier (0.00%)")
    ax.set_yticks(y2)
    ax.set_yticklabels([lab for _, lab in mae_tasks], fontsize=7.2)
    ax.invert_yaxis()
    ax.set_xlim(0, 26.0)
    ax.set_xlabel("accepted-set error rate (%)", fontsize=8.1)
    ax.set_title("(f) Silent reversals at $\\varepsilon=0.10$ eV", fontsize=8.6, pad=4)
    ax.tick_params(axis="x", labelsize=7.4)
    ax.legend(loc="upper right", fontsize=6.8, handlelength=1.2)
    for yi, v in zip(y2, mae):
        ax.text(v + 0.35, yi, f"{v:.2f}", va="center", fontsize=6.5, color=NAVY)

    fig.suptitle("Exact correlated certification versus uniform Lipschitz bounds and post-hoc MAE",
                 fontsize=9.6, color=NAVY, y=0.988)
    savefig_clean(fig, HERE / "fig2_certification.pdf")
    plt.close(fig)


# ---------------------------------------------------------------------------
# Figure 3: counterexamples and sharpness geometry
# ---------------------------------------------------------------------------
def fig_counterexamples():
    apply_formalchem_style()
    fig, axes = plt.subplots(3, 2, figsize=(7.2, 6.9))
    ax_a, ax_b = axes[0, 0], axes[0, 1]
    ax_c, ax_d = axes[1, 0], axes[1, 1]
    ax_e = axes[2, 0]
    axes[2, 1].axis("off")

    # (a) A4.3 cubic bifurcation: gamma=1, L=1, threshold b*=0.5
    gamma, L = 1.0, 1.0
    bstar = gamma ** 2 / (2 * L)
    x = np.linspace(-0.3, 2.3, 400)
    for b, color, ls, lab in [
        (0.25, TEAL, "-", r"$b=0.25<b_\ast$ (two roots)"),
        (bstar, AMBER, "--", r"$b=b_\ast=0.5$ (double root)"),
        (0.80, CORAL, ":", r"$b=0.80>b_\ast$ (no root)"),
    ]:
        deriv = -gamma * x + 0.5 * L * x ** 2 + b
        ax_a.plot(x, deriv, color=color, ls=ls, lw=1.1, label=lab)
    ax_a.axhline(0, color=SLATE, lw=0.6)
    ax_a.plot([1.0], [0.0], marker="o", ms=4.0, color=AMBER)
    ax_a.set_xlim(-0.25, 2.25)
    ax_a.set_ylim(-0.8, 1.6)
    ax_a.set_xlabel(r"$x$", fontsize=8.5)
    ax_a.set_ylabel(r"$V'_b(x)$", fontsize=8.5)
    ax_a.set_title(r"(a) A4.3 cubic threshold $b_\ast=\gamma^2/(2L)$", fontsize=8.8, pad=4)
    ax_a.legend(loc="upper left", fontsize=6.4, handlelength=1.5)
    ax_a.tick_params(labelsize=7.3)

    # (b) A4.1 arbitrarily small index flip
    t = 0.25
    xx = np.linspace(-1.1, 1.1, 600)
    q = -0.5 * xx ** 2
    flip = q + t ** 2 * xx ** 2 / (t ** 2 + xx ** 2)
    ax_b.plot(xx, q, color=SLATE, ls="--", lw=1.0, label=r"$V(x)=-x^2/2$ (max)")
    ax_b.plot(xx, flip, color=TEAL, lw=1.2, label=r"$\tilde V_t$ ($t=0.25$)")
    ax_b.axhline(0, color=RULE, lw=0.6)
    ax_b.axvline(0, color=RULE, lw=0.6)
    ax_b.plot([0], [0], "o", color=TEAL, ms=3.8)
    ax_b.annotate("strict local min\n$\\tilde V_t''(0)=+1$", xy=(0, 0), xytext=(0.18, -0.38),
                  fontsize=6.8, color=TEAL,
                  arrowprops=dict(arrowstyle="->", lw=0.6, color=TEAL))
    ax_b.annotate("max\n$V''(0)=-1$", xy=(0, 0), xytext=(-0.95, 0.12),
                  fontsize=6.8, color=SLATE,
                  arrowprops=dict(arrowstyle="->", lw=0.6, color=SLATE))
    ax_b.set_xlim(-1.12, 1.12)
    ax_b.set_ylim(-0.62, 0.22)
    ax_b.set_xlabel(r"$x$", fontsize=8.5)
    ax_b.set_ylabel(r"potential", fontsize=8.5)
    ax_b.set_title(r"(b) A4.1 index flip at $(t^2,t)=(0.0625,0.25)$", fontsize=8.8, pad=4)
    ax_b.legend(loc="lower left", fontsize=6.4, handlelength=1.5)
    ax_b.tick_params(labelsize=7.3)

    # (c) B3 isolated peak window: F=-x^2/2, kappa=1, eps=1
    xg = np.linspace(-3.2, 3.2, 500)
    F = -0.5 * xg ** 2
    e = np.minimum(1.0, 0.5 * xg ** 2 - 1.0)
    ax_c.plot(xg, F, color=NAVY, lw=1.1, label=r"$F(g)=-g^2/2$")
    ax_c.plot(xg, F + e, color=AMBER, lw=1.1, ls="--", label=r"$F(g)+e(g)$")
    ax_c.axhline(-1.0, color=CORAL, lw=0.8, ls=":", label=r"level $F(0)-2\varepsilon$")
    ax_c.axvspan(-2, 2, color=TEAL, alpha=0.08)
    ax_c.axvline(-2, color=TEAL, lw=0.7, ls="--")
    ax_c.axvline(2, color=TEAL, lw=0.7, ls="--")
    ax_c.plot([2], [-1.0], "o", color=CORAL, ms=3.5)
    ax_c.annotate(r"$|g|\leq 2\sqrt{\varepsilon/\kappa}=2$",
                  xy=(1.55, -1.0), xytext=(0.05, -2.6),
                  fontsize=7.0, color=TEAL)
    ax_c.set_xlim(-3.15, 3.15)
    ax_c.set_ylim(-4.8, 0.35)
    ax_c.set_xlabel(r"$g$", fontsize=8.5)
    ax_c.set_ylabel("energy", fontsize=8.5)
    ax_c.set_title(r"(c) B3 tight window $2\sqrt{\varepsilon/\kappa}$", fontsize=8.8, pad=4)
    ax_c.legend(loc="lower center", fontsize=6.3, handlelength=1.4)
    ax_c.tick_params(labelsize=7.3)

    # (d) OER flat optimal segment [0.12, 1.60] for U=1.23, c=3.20
    U, c = 1.23, 3.20
    aa = np.linspace(0.0, 2.4, 500)
    s1 = aa
    s2 = np.full_like(aa, c / 2)
    s3 = np.full_like(aa, c / 2)
    s4 = 4 * U - aa - c
    eta = np.maximum.reduce([s1, s2, s3, s4]) - U
    ax_d.plot(aa, eta, color=TEAL, lw=1.2)
    ax_d.axvspan(4 * U - 1.5 * c, c / 2, color=AMBER, alpha=0.14)
    ax_d.axhline(c / 2 - U, color=CORAL, lw=0.8, ls=":")
    ax_d.axvline(4 * U - 1.5 * c, color=SLATE, lw=0.6, ls="--")
    ax_d.axvline(c / 2, color=SLATE, lw=0.6, ls="--")
    ax_d.text(0.86, c / 2 - U + 0.08, "flat plateau\n"
              r"$a\in[0.12,1.60]$", ha="center", fontsize=7.0, color=AMBER)
    ax_d.set_xlim(-0.03, 2.38)
    ax_d.set_ylim(0.0, 2.0)
    ax_d.set_xlabel(r"scaling coordinate $a$ (eV)", fontsize=8.3)
    ax_d.set_ylabel(r"$\eta_{\mathrm{th}}$ (eV)", fontsize=8.3)
    ax_d.set_title(r"(d) OER flat optimal segment ($U=1.23$ V)", fontsize=8.8, pad=4)
    ax_d.tick_params(labelsize=7.3)

    # (e) B5 ranking reversal geometry (data from JSON)
    b5 = DATA["B5"]
    cases = [("nominal", "nominal"), ("common", "common\nMAE 0.02"),
             ("mixed", "mixed\nMAE 0.02"), ("smaller", "smaller\nMAE 0.01")]
    ypos = np.arange(len(cases))
    for yi, (key, _) in enumerate(cases):
        cdat = b5["cases"][key]
        a_val, b_val = cdat["eta_eV"]
        reversed_flag = cdat["reversed"]
        color = CORAL if reversed_flag else TEAL
        ax_e.plot([a_val, b_val], [yi, yi], color=color, lw=2.0, alpha=0.55, zorder=1)
        ax_e.plot([a_val], [yi], "o", ms=5.0, color=NAVY, label="A" if yi == 0 else None, zorder=2)
        ax_e.plot([b_val], [yi], "s", ms=4.6, color=AMBER, label="B" if yi == 0 else None, zorder=2)
        ax_e.text(max(a_val, b_val) + 0.004, yi, f"{a_val:.2f} vs {b_val:.2f} eV",
                  va="center", fontsize=6.7, color=color)
    ax_e.set_yticks(ypos)
    ax_e.set_yticklabels([lab for _, lab in cases], fontsize=7.2)
    ax_e.invert_yaxis()
    ax_e.set_xlim(0.350, 0.432)
    ax_e.set_xlabel(r"theoretical overpotential $\eta$ (eV)", fontsize=8.2)
    ax_e.set_title("(e) B5 ranking reversal at equal or smaller MAE", fontsize=8.8, pad=4)
    ax_e.text(b5["cases"]["nominal"]["eta_eV"][0], -0.28, "A", ha="center", va="bottom", fontsize=6.8, color=NAVY)
    ax_e.text(b5["cases"]["nominal"]["eta_eV"][1], -0.28, "B", ha="center", va="bottom", fontsize=6.8, color=AMBER)
    ax_e.tick_params(labelsize=7.2)

    fig.tight_layout(rect=[0, 0, 1, 0.985])
    savefig_clean(fig, HERE / "fig3_counterexamples.pdf")
    plt.close(fig)


def main():
    fig_architecture()
    fig_benchmark()
    fig_counterexamples()
    for name in ("fig1_architecture.pdf", "fig2_certification.pdf", "fig3_counterexamples.pdf"):
        p = HERE / name
        print(f"{name}: {p.stat().st_size} bytes")


if __name__ == "__main__":
    main()
