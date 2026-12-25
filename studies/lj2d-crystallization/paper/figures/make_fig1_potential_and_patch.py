#!/usr/bin/env python3
"""Generate Figure 1 of studies/lj2d-surface-energy.

Strictly tied to the paper's definitions:
  * v_LJ(r) = r^{-12} - 2 r^{-6}, minimum at r = 1 with v_LJ(1) = -1;
  * optimal scale a* = (Z(12)/Z(6))^{1/6} = 0.9901936363...,
    |v_LJ(a*)| = 0.996289772063...;
  * triangular lattice A_2 with u1 = (1,0), u2 = (1/2, sqrt3/2);
  * hexagonal patch H_k = {|m|<=k, |n|<=k, |m+n|<=k}, |H_2| = 19,
    bnd(H_2) = 30, bnd^2 = 900 = 48*19 - 12;
  * certified lower bounds and hexagonal excess calibration from
    Tables 12 and 13 of the paper.
"""
from __future__ import annotations

import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.patches import FancyArrowPatch  # noqa: E402

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    AMBER,
    CORAL,
    NAVY,
    PALETTE,
    RULE,
    SLATE,
    TEAL,
    TINT,
    apply_formalchem_style,
    savefig_clean,
)

A_STAR = 0.990193636287355
V_A_STAR = -0.996289772065
U1 = np.array([1.0, 0.0])
U2 = np.array([0.5, math.sqrt(3.0) / 2.0])
DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]


def v_lj(r: np.ndarray) -> np.ndarray:
    return r ** (-12) - 2.0 * r ** (-6)


def hex_patch(k: int):
    return {
        (m, n)
        for m in range(-k, k + 1)
        for n in range(-k, k + 1)
        if abs(m + n) <= k
    }


def pos(site):
    m, n = site
    return A_STAR * (m * U1 + n * U2)


def panel_potential(ax):
    r = np.linspace(0.82, 2.25, 800)
    ax.plot(r, v_lj(r), color=NAVY, lw=1.3, label=r"$v_{\mathrm{LJ}}(r)$")
    ax.axhline(-1.0, color=RULE, lw=0.7, ls="--", zorder=0)
    ax.plot([1.0], [-1.0], "o", ms=5.4, color="white", markeredgecolor=TEAL, markeredgewidth=1.2, zorder=5)
    ax.annotate(
        r"$v_{\mathrm{LJ}}(1)=-1$",
        xy=(1.0, -1.0),
        xytext=(1.22, -1.20),
        fontsize=6.8,
        color=TEAL,
        arrowprops=dict(arrowstyle="-", color=TEAL, lw=0.6),
    )
    ax.plot([A_STAR], [V_A_STAR], "s", ms=3.2, color=AMBER, zorder=6)
    ax.annotate(
        r"$a^{*}=0.9902$",
        xy=(A_STAR, V_A_STAR),
        xytext=(1.38, -0.42),
        fontsize=6.8,
        color=AMBER,
        arrowprops=dict(arrowstyle="-", color=AMBER, lw=0.6),
    )
    for q, lab, yy in [(1, "1", 1.38), (3, "3", 1.38), (4, "4", 1.15)]:
        rs = A_STAR * math.sqrt(q)
        ax.axvline(rs, color=SLATE, lw=0.6, ls=":", alpha=0.75)
        ax.text(rs, yy, rf"$q={lab}$", fontsize=6.5, color=SLATE, ha="center")
    ax.text(1.36, 0.72, r"shells $a^{*}\sqrt{q}$", fontsize=6.5, color=SLATE, ha="center")
    ax.set_xlim(0.82, 2.25)
    ax.set_ylim(-1.35, 1.58)
    ax.set_xlabel(r"pair distance $r$")
    ax.set_ylabel(r"$v_{\mathrm{LJ}}(r)$")
    ax.set_title(r"(a) $(12,6)$ potential", fontsize=8.8)
    ax.legend(loc="center right", bbox_to_anchor=(1.0, 0.42), fontsize=6.8, handlelength=1.2)


def panel_patch(ax):
    k = 2
    T = hex_patch(k)
    boundary = 0
    for p in sorted(T):
        x = pos(p)
        for d in DIRS:
            q = (p[0] + d[0], p[1] + d[1])
            if q in T:
                y = pos(q)
                if p < q:
                    ax.plot([x[0], y[0]], [x[1], y[1]], color=RULE, lw=0.65, zorder=1)
            else:
                boundary += 1
                y = pos(q)
                arr = FancyArrowPatch(
                    x,
                    y,
                    arrowstyle="-|>",
                    mutation_scale=4.5,
                    color=CORAL,
                    lw=0.5,
                    shrinkA=3.8,
                    shrinkB=0.3,
                    zorder=3,
                )
                ax.add_patch(arr)
    for p in sorted(T):
        x = pos(p)
        on_bnd = any((p[0] + d[0], p[1] + d[1]) not in T for d in DIRS)
        ax.plot(
            x[0],
            x[1],
            "o",
            ms=5.8 if not on_bnd else 5.0,
            color=NAVY if not on_bnd else "white",
            markeredgecolor=NAVY,
            markeredgewidth=0.65,
            zorder=4,
        )
    assert len(T) == 19 and boundary == 30
    ax.set_aspect("equal")
    ax.set_xlim(-2.75, 2.75)
    ax.set_ylim(-3.30, 2.60)
    ax.axis("off")
    ax.set_title(r"(b) patch $H_2\subset a^{*}A_2$", fontsize=8.8)
    ax.text(
        0.0,
        -2.96,
        r"$N=19$, $\mathrm{bnd}(H_2)=30$ exits" "\n"
        r"$\mathrm{bnd}^{2}=900=48N-12$",
        ha="center",
        va="center",
        fontsize=7.0,
        color=NAVY,
        linespacing=1.35,
    )


def panel_bounds(ax):
    rows = [
        (2, 19, 4.344157),
        (4, 61, 4.409224),
        (6, 127, 4.430083),
        (8, 217, 4.440242),
        (10, 331, 4.446238),
        (12, 469, 4.450191),
        (14, 631, 4.452992),
        (16, 817, 4.455080),
        (18, 1027, 4.456696),
        (20, 1261, 4.457985),
    ]
    Ns = np.array([r[1] for r in rows], dtype=float)
    vals = np.array([r[2] for r in rows], dtype=float)
    N = np.linspace(1.0, 1300.0, 500)
    N_ge2 = np.linspace(2.0, 1300.0, 480)
    ax.plot(
        N,
        3.9053398016173 - 0.52322 / np.sqrt(N),
        color=NAVY,
        lw=1.2,
        label="all shells",
    )
    ax.plot(
        N_ge2,
        3.834967554736 * np.ones_like(N_ge2),
        color=TEAL,
        lw=1.0,
        ls="--",
        label=r"pure root ($N\geq2$)",
    )
    ax.plot(
        N,
        3.451249 - 0.5 / np.sqrt(N),
        color=SLATE,
        lw=1.0,
        ls=":",
        label="nearest neighbour",
    )
    ax.plot(
        Ns,
        vals,
        "o",
        ms=3.8,
        color=AMBER,
        markeredgecolor="white",
        markeredgewidth=0.4,
        label=r"hexagons $H_k$ (Table 13)",
    )
    ax.set_xscale("log")
    ax.set_xlim(1, 1300)
    ax.set_ylim(2.85, 5.10)
    ax.set_xlabel(r"patch size $N$ (log scale)")
    ax.set_ylabel(r"excess $/\sqrt{N}$")
    ax.set_title(r"(c) bounds and calibration", fontsize=8.8)
    ax.legend(loc="upper left", fontsize=6.4, handlelength=1.5, borderaxespad=0.2)


def main():
    apply_formalchem_style()
    fig, axes = plt.subplots(1, 3, figsize=(6.55, 2.45), gridspec_kw={"width_ratios": [1.0, 1.15, 1.0]})
    panel_potential(axes[0])
    panel_patch(axes[1])
    panel_bounds(axes[2])
    fig.subplots_adjust(wspace=0.40)
    out = Path(__file__).resolve().parent / "fig1_potential_and_patch.pdf"
    savefig_clean(fig, out)
    plt.close(fig)
    print(out)


if __name__ == "__main__":
    main()
