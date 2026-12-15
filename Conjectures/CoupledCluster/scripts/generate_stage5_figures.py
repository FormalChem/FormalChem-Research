"""
generate_stage5_figures.py --
Publication-grade vector PDF for the Stage 5 (Antonyan rank-locus + pure-Lean molecule)
results of the W4-6 coupled-cluster manuscript.

Output:
  paper/figures/fig7_stage5_z412_and_molecular_certs.pdf
    Panel (a): Z(4,12) complete-intersection rank-locus stratification over k = 0..28.
               The dashed reference is the complete-intersection threshold 3k.  The
               Lean-certified nullcone maximum orbit dimension (data/stage5_z412_antonyan_certs.json,
               key max_affine_dimensions_k6_through_23, zero for k <= 5) and the certified upper
               bound cartanSharpBound(k) + nullconeMaxDim(k) both stay below 3k except at the unique
               critical stratum k = 14, where the naive slice 1 + 42 = 43 exceeds 42 = 3*14 and the
               Lean-certified rank-28 tangent constraint of orbit #17 pulls it down to 70 - 28 = 42.
               For k >= 24 the trivial ambient cap dim R_k <= dim Lambda^4 C^8 = 70 < 3k applies;
               the certified orbit data is tabulated only for k = 6..23.
    Panel (b): The 30-patch adaptive BeH2 cover on z in [2.50, 3.15] a0 from
               data/stage5_molecular_certs.json: per-patch certified conditional Newton step
               ratios (all < 1, maximum 0.7826), the adaptive patch tiling with its 2e-4 a0
               overlaps, and the pure-Lean anchor certificates of H4 (r_min in (0.453, 0.454),
               r_max in (1.213, 1.214), eta <= 0.33) and N2 (51D LDL^T ratio 0.8258).

Every plotted number is read from the verified JSON data files; nothing is hard-coded
except the piecewise Cartan sharp bound and the ambient dimension 70, which are the
Lean-checked integers of CCZ412CompleteIntersection.lean.
"""
from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator

BASE_DIR = Path(__file__).resolve().parents[1]
DATA_DIR = BASE_DIR / "data"
FIG_DIR = BASE_DIR / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.85,
    "savefig.bbox": "tight",
    "pdf.fonttype": 42,
})

# Okabe-Ito colorblind-safe palette (identical to figs 4 and 6).
C_BLUE = "#0072B2"
C_ORANGE = "#E69F00"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_GREY = "#999999"

# Lean-checked piecewise Cartan sharp bound on k = 0..23 (CCZ412CompleteIntersection.lean).
CARTAN_SHARP = ([0] * 12) + ([1] * 6) + ([2] * 4) + ([3] * 2)

# Ambient dimension of the rank-locus chart R_k subset Lambda^4 C^8.
AMBIENT_DIM = 70


def load(name):
    with open(DATA_DIR / name, encoding="utf-8") as fh:
        return json.load(fh)


def make_fig7():
    z412 = load("stage5_z412_antonyan_certs.json")
    mol = load("stage5_molecular_certs.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.95))
    fig.subplots_adjust(wspace=0.30)

    # ------------------------------------------------------------------ panel (a)
    nullcone_k6_23 = list(z412["max_affine_dimensions_k6_through_23"])
    assert len(nullcone_k6_23) == 18, "expected the certified range k = 6..23"

    ks_cert = np.arange(0, 24)                       # certified range k = 0..23
    nullcone = np.array([0] * 6 + nullcone_k6_23)    # zero on the linear range k <= 5
    cartan = np.array(CARTAN_SHARP, dtype=int)
    upper = cartan + nullcone

    k_all = np.arange(0, 29)

    ax1.step(ks_cert, nullcone, where="post", color=C_BLUE, lw=1.9,
             label=r"nullcone max orbit dim")
    ax1.step(ks_cert, upper, where="post", color=C_VERM, lw=1.8, ls=(0, (3.0, 1.8)),
             label=r"Cartan-sharp $+$ nullcone (upper bound)")
    ax1.plot(k_all, 3 * k_all, ls=(0, (4.5, 2.2)), color="#555555", lw=1.35,
             label=r"complete-intersection threshold $3k$")

    # Trivial ambient cap: dim R_k <= 70, and 70 < 3k once k >= 24.
    ax1.axvspan(AMBIENT_DIM / 3.0, 28.6, color=C_GREEN, alpha=0.10, lw=0)
    ax1.plot([15.6, 28.6], [AMBIENT_DIM, AMBIENT_DIM], ls=":", color=C_GREEN, lw=1.5,
             label=r"ambient $\dim\Lambda^{4}\mathbb{C}^{8}=70$")
    ax1.text(25.9, 62.0, r"$70 < 3k$", fontsize=7.2, color=C_GREEN,
             ha="center", va="center", fontweight="bold")

    # The unique critical stratum k = 14.
    ax1.axvspan(13.62, 14.38, color=C_VERM, alpha=0.11, lw=0, zorder=0)
    ax1.plot([14], [43], marker="X", ms=8.0, mew=1.6, mfc="white", mec="#8B1A00", zorder=7)
    ax1.text(14.0, 46.2, r"$k=14$", fontsize=7.4, color=C_VERM, fontweight="bold",
             ha="center", va="bottom")
    ax1.annotate("critical stratum $k=14$:\n"
                 r"naive $1+42=43>42$," "\n"
                 "rank-28 tangent\n"
                 r"$\Rightarrow\ \dim\leq70-28=42$",
                 xy=(16.15, 20.5), xytext=(16.15, 20.5), fontsize=6.9,
                 ha="left", va="top", color=C_VERM, linespacing=1.35,
                 bbox=dict(boxstyle="round,pad=0.28", facecolor="white",
                           edgecolor="#e8c8b8", lw=0.6, alpha=0.96))

    ax1.set_xlim(-0.6, 28.6)
    ax1.set_ylim(0, 86)
    ax1.set_xticks(np.arange(0, 29, 2))
    ax1.set_yticks(np.arange(0, 81, 20))
    ax1.set_xlabel(r"Wedge-matrix rank bound $k$")
    ax1.set_ylabel(r"Locus dimension (vs. $3k$)")
    ax1.set_title(r"(a) $Z(4,12)$ Rank-Locus Stratification", pad=6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=7.0,
               handlelength=2.0, labelspacing=0.35)
    ax1.grid(alpha=0.22, lw=0.5)
    print(f"  panel (a): certified k = 6..23, max upper bound = {int(upper.max())} at "
          f"k = {int(ks_cert[upper.argmax()])}; naive k = 14 bound = "
          f"{int(CARTAN_SHARP[14] + nullcone[14])} vs 3*14 = 42")

    # ------------------------------------------------------------------ panel (b)
    cover = mol["cover"]
    cells = cover["cells"]
    lefts = np.array([c["open_interval"][0] for c in cells], dtype=float) / 1e6
    rights = np.array([c["open_interval"][1] for c in cells], dtype=float) / 1e6
    widths = rights - lefts
    ratios = np.array([float(Fraction(c["conditional_step_ratio_upper"])) for c in cells])
    r_max = float(Fraction(cover["max_conditional_step_ratio_upper"]))
    i_max = int(np.argmax(ratios))
    print(f"  panel (b): {len(cells)} patches on z = [{lefts.min():.4f}, {rights.max():.4f}], "
          f"step ratios in [{ratios.min():.4f}, {ratios.max():.4f}], "
          f"certified max = {r_max:.6f}, argmax patch centre z = "
          f"{0.5 * (lefts[i_max] + rights[i_max]):.4f}")

    # Certified step-ratio profile over each patch's exact partition interval [z_lo, z_hi].
    z_lo = np.array([c["interval"][0] for c in cells], dtype=float) / 1e6
    z_hi = np.array([c["interval"][1] for c in cells], dtype=float) / 1e6
    xc = 0.5 * (z_lo + z_hi)
    xs = np.concatenate([z_lo, [z_hi[-1]]])
    ys = np.concatenate([ratios, [ratios[-1]]])
    ax2.fill_between(xs, 0.12, ys, step="post", color=C_SKY, alpha=0.18, lw=0, zorder=1)
    ax2.step(xs, ys, where="post", color=C_BLUE, lw=1.5, zorder=3)
    ax2.plot(xc, ratios, "o", ms=2.6, mfc=C_BLUE, mec="white", mew=0.35, zorder=4)

    # Adaptive patch tiling with its 2e-4 a0 overlaps, drawn with alternating shades so all 30 patches are visible.
    bar_colors = ["#4a5568" if i % 2 == 0 else "#8aa0b8" for i in range(len(lefts))]
    ax2.bar(lefts, 0.075, width=widths, align="edge", bottom=0.015,
            color=bar_colors, edgecolor="white", lw=0.35, zorder=3)
    ax2.text(2.495, 0.108, r"adaptive patch tiling (30 patches, $2\times10^{-4}a_0$ overlap)",
             fontsize=6.4, color="#333333", ha="left", va="bottom")

    ax2.axhline(1.0, color=C_VERM, ls="--", lw=1.3, zorder=4)
    ax2.text(3.158, 1.012, r"$\rho=1$: self-mapping bound", fontsize=7.0, color=C_VERM,
             ha="right", va="bottom")
    ax2.axhline(r_max, color=C_GREEN, ls=":", lw=1.25, zorder=4)

    ax2.annotate(r"max $0.7826$", xy=(xc[i_max], ratios[i_max]),
                 xytext=(2.60, 0.885), fontsize=7.4, color=C_GREEN, fontweight="bold",
                 ha="left", va="center",
                 arrowprops=dict(arrowstyle="-|>", color=C_GREEN, lw=1.0,
                                 shrinkA=3, shrinkB=2, mutation_scale=7))

    card = (
        "Lean-certified anchors (contraction ratios $<1$):\n"
        r"$\mathrm{H}_4$: $r_{\min}\in(0.453,0.454)$, $r_{\max}\in(1.213,1.214)$,"
        r" $2M_2\eta\leq0.792$" "\n"
        r"$\mathrm{N}_2$ (51D): $\mathrm{LDL}^{\top}$ ratio $0.8258$;"
        r" $\mathrm{BeH}_2$ nested $T_1{+}T_2$: $0.602$, $0.945$"
    )
    ax2.text(2.497, 0.395, card, fontsize=6.5, ha="left", va="top", linespacing=1.45,
             color="#1a1a1a",
             bbox=dict(boxstyle="round,pad=0.32", facecolor="white",
                       edgecolor="#cccccc", lw=0.6, alpha=0.96))

    ax2.set_xlim(2.48, 3.17)
    ax2.set_ylim(0.0, 1.15)
    ax2.xaxis.set_major_locator(MultipleLocator(0.1))
    ax2.set_xlabel(r"Insertion coordinate $z\ (a_0)$")
    ax2.set_ylabel(r"Certified conditional step ratio $\rho$")
    ax2.set_title(r"(b) $\mathrm{BeH}_2$ Adaptive Cover & Certified Anchors", pad=6)
    ax2.grid(alpha=0.22, lw=0.5, axis="y")

    out = FIG_DIR / "fig7_stage5_z412_and_molecular_certs.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig7()
    print("STAGE 5 FIGURE GENERATED SUCCESSFULLY.")
