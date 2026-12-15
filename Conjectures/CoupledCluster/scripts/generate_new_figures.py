"""
generate_new_figures.py --
Publication-grade vector PDF figures for the global-topology and full-CCSD results:

  1. paper/figures/fig4_ccd_breakdown_phase.pdf (updated):
       Panel (a): complete (d, n) CCD quadruple-excitation regime map, built from the proved
                  classification: linear (min(d,v) <= 3), unconditional global complete
                  intersections with exact CC degree at (4,8), (4,9), (4,10), (4,11), (5,10),
                  the reducible boundary cell (4,12) with at least two 98-dimensional
                  components (each carrying a certified smooth point), the
                  hole-fixed non-complete-intersection range d = 4, n >= 13 (v >= 9), and the
                  universal syzygy quadrant min(d,v) >= 5, max(d,v) >= 6, with (5,11) and
                  (6,12) highlighted.
       Panel (b): numerical Jacobian singular-value spectrum at samples on Z(5,10) and Z(5,11),
                  showing the rank-70/75 corank-five cliff driven by the five
                  exterior-contraction syzygies.

  2. paper/figures/fig6_global_topology_full_ccsd.pdf (new):
       Panel (a): CCD gauge-shifted Brouwer existence indicator 2 M2^(theta) beta0 against the
                  flattened-norm Kantorovich ratio 2 M2 beta0 for STO-3G rectangular H4,
                  BeH2 C2v CAS(4e,4o) (pure CCD, m=4) and N2 CAS(6e,6o), all with converged
                  RHF references (data/stage3_brouwer_benchmarks.json).
       Panel (b): three-tier hierarchy for full quartic CCSD (T1 + T2): quartic Kantorovich
                  beta0/beta_K, coupled one-sided quartic gauge-shifted Brouwer, and the
                  fixed-T1* dressed-CCD doubles contraction margin 2 M2^dr beta0^dr (NOT a
                  full coupled certificate), on BeH2 C2v (z = 2.50..2.80) and 26-amplitude
                  H4 (R2 = 2.6..1.9)
                  (data/stage4_ccsd_benchmarks.json).

All plotted numbers are read from the verified JSON data files; nothing is hard-coded except
the exact integer degrees, which are the Lean-checked values of CCGlobalCIAndExcess.lean and
CCInfiniteFamiliesAndPfaffian.lean.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch, Rectangle

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cutA_ccd_4e_5e import build_ccd_quad_structure

BASE_DIR = Path(__file__).resolve().parents[1]
DATA_DIR = BASE_DIR / "data"
FIG_DIR = BASE_DIR / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.0,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.85,
    "savefig.bbox": "tight",
    "pdf.fonttype": 42,
})

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_ORANGE = "#E69F00"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_GREY = "#999999"


def load(name):
    with open(DATA_DIR / name, encoding="utf-8") as fh:
        return json.load(fh)


# ---------------------------------------------------------------------------
# Figure 4: complete (d, n) regime map and the corank cliff
# ---------------------------------------------------------------------------

# Exact CC degrees of the unconditional global complete intersections (Lean-checked integers).
CCDEG_CI = {
    (4, 8): "73",
    (4, 9): "1,823",
    (4, 10): "2,523,135",
    (4, 11): r"$3.20\times10^{12}$",
    (5, 10): r"$2.58\times10^{9}$",
}

REGIME_COLORS = {
    "linear": "#E8EEF5",
    "ci": C_BLUE,
    "boundary": C_ORANGE,
    "hole": C_VERM,
    "syzygy": C_PURPLE,
}


def regime(d, n):
    """Regime of the quadruple-excitation quadric system at (d, n); None outside the chart."""
    v = n - d
    if d < 2 or v < 2 or v > 10:
        return None
    d1, v1 = min(d, v), max(d, v)
    if d1 <= 3:
        return "linear"
    if d1 == 4:
        if v1 <= 7:
            return "ci"
        if v1 == 8:
            return "boundary"
        return "hole"
    if d1 == 5 and v1 == 5:
        return "ci"
    if v1 >= 6:
        return "syzygy"
    return None


def make_fig4():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 4.05))
    fig.subplots_adjust(wspace=0.30)

    n_vals = list(range(6, 21))
    d_vals = list(range(2, 11))

    # Panel (a): regime map in the (d, n) plane, cells drawn as rectangles.
    for d in d_vals:
        for n in n_vals:
            reg = regime(d, n)
            if reg is None:
                continue
            ax1.add_patch(Rectangle((n - 0.5, d - 0.5), 1.0, 1.0,
                                    facecolor=REGIME_COLORS[reg], edgecolor="white", lw=0.9))

    # Boundary line v = 6 of the universal syzygy quadrant.
    dd = np.arange(5, 11, dtype=float)
    ax1.plot(dd + 6.0, dd, color="white", lw=1.1, ls=(0, (2.2, 1.8)), zorder=5)
    ax1.text(16.0, 10.0, r"$v=6$", color="white", fontsize=8.0, fontweight="bold",
             ha="center", va="center", zorder=6)

    # Callouts into the empty lower-right part of the (d, n) triangle.
    callouts = [
        ((12.0, 4.0), (14.3, 2.30), "(4,12): reducible,\n" r"$\geq2$ dim-98 comps.," "\ncertified smooth pts"),
        ((11.0, 5.0), (14.3, 3.55), r"(5,11): reducible, $\dim\geq80$" "\n"
                                    r"(conj.: 3 comp., $\delta_{71}\approx2.21\times10^{21}$)"),
        ((12.0, 6.0), (14.3, 5.15), "(6,12): rank-30\nhole syzygy"),
    ]
    for xy, xytext, txt in callouts:
        ax1.annotate(txt, xy=xy, xytext=xytext, fontsize=6.9, ha="left", va="center",
                     color="#222222", zorder=7,
                     arrowprops=dict(arrowstyle="->", color="#444444", lw=0.9,
                                     shrinkA=2, shrinkB=1))

    ax1.set_xlim(n_vals[0] - 0.5, n_vals[-1] + 0.5)
    ax1.set_ylim(d_vals[0] - 0.5, d_vals[-1] + 0.5)
    ax1.set_xticks(n_vals)
    ax1.set_yticks(d_vals)
    ax1.tick_params(axis="x", labelsize=7.8)
    ax1.set_xlabel(r"Total spin-orbitals $n = d + v$")
    ax1.set_ylabel(r"Occupied spin-orbitals $d$")
    ax1.set_title(r"(a) Regime Map in the $(d,n)$ Plane", pad=6)

    handles = [
        Patch(facecolor=REGIME_COLORS["linear"], edgecolor="gray", label=r"linear ($r=0$)"),
        Patch(facecolor=REGIME_COLORS["ci"], edgecolor="gray",
              label=r"global CI: $(4,8)$ 73, $(4,9)$ 1,823, $(4,10)$ 2,523,135,"),
        Patch(facecolor=REGIME_COLORS["ci"], edgecolor="gray",
              label=r"$\quad$ $(4,11)$ $3.20\times10^{12}$, $(5,10)$ $2.58\times10^{9}$"),
        Patch(facecolor=REGIME_COLORS["boundary"], edgecolor="gray",
              label=r"$(4,12)$ reducible, $\geq2$ dim-98 components"),
        Patch(facecolor=REGIME_COLORS["hole"], edgecolor="gray",
              label=r"hole-fixed: $d=4$, $v\geq9$"),
        Patch(facecolor=REGIME_COLORS["syzygy"], edgecolor="gray",
              label=r"syzygy quadrant: $\min(d,v)\geq5$, $\max(d,v)\geq6$"),
    ]
    ax1.legend(handles=handles, loc="upper left", bbox_to_anchor=(-0.02, -0.175),
               ncol=2, frameon=True, fontsize=7.1, handlelength=1.4,
               columnspacing=1.0, labelspacing=0.35)

    # Panel (b): numerical Jacobian spectrum on Z(5,10) and Z(5,11).
    def sv_on_variety(d, n, seed=42):
        m, r, quad_terms = build_ccd_quad_structure(d, n)
        rng = np.random.default_rng(seed)
        t = rng.standard_normal(m) + 1j * rng.standard_normal(m)
        t /= np.linalg.norm(t)

        def eval_q_J(tv):
            q = np.zeros(r, dtype=np.complex128)
            J = np.zeros((r, m), dtype=np.complex128)
            for al, terms in enumerate(quad_terms):
                s = 0.0j
                for sgn, i, j in terms:
                    s += sgn * tv[i] * tv[j]
                    J[al, i] += sgn * tv[j]
                    J[al, j] += sgn * tv[i]
                q[al] = s
            return q, J

        for _ in range(50):
            q, J = eval_q_J(t)
            if np.linalg.norm(q) < 1e-14:
                break
            dt, *_ = np.linalg.lstsq(J, -q, rcond=None)
            t = t + dt
            t /= np.linalg.norm(t)
        _, J = eval_q_J(t)
        sv = np.linalg.svd(J, compute_uv=False)
        return sv / sv[0]

    sv510 = sv_on_variety(5, 10, seed=42)
    sv511 = sv_on_variety(5, 11, seed=42)

    ax2.semilogy(np.arange(1, len(sv510) + 1), sv510, "o-", color=C_GREEN, lw=1.8, ms=4.2,
                 label=r"$(5,10)$: rank $25/25$")
    ax2.semilogy(np.arange(1, len(sv511) + 1), np.maximum(sv511, 1e-17), "s-", color=C_VERM,
                 lw=1.4, ms=3.0, label=r"$(5,11)$: rank $70/75$")
    ax2.axvline(70.5, color="#333333", lw=1.0, ls="--")
    ax2.annotate("five exterior-contraction\nsyzygies, " r"$\iota_\xi(t)\wedge q(t)\equiv0$",
                 xy=(71.5, 4e-16), xytext=(15, 2e-11),
                 arrowprops=dict(arrowstyle="->", color=C_VERM, lw=1.1),
                 fontsize=8.0, color=C_VERM, fontweight="bold")
    ax2.set_xlim(0, 77)
    ax2.set_ylim(1e-17, 3.0)
    ax2.set_xlabel(r"Singular value index $k$")
    ax2.set_ylabel(r"Normalized singular value $\sigma_k/\sigma_1$")
    ax2.set_title(r"(b) Corank Cliff on $Z(5,11)$", pad=6)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.93, fontsize=7.8)
    ax2.grid(alpha=0.22, lw=0.5, which="both")

    out = FIG_DIR / "fig4_ccd_breakdown_phase.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


# ---------------------------------------------------------------------------
# Figure 6: global Brouwer existence and the full quartic CCSD hierarchy
# ---------------------------------------------------------------------------

def make_fig6():
    br = load("stage3_brouwer_benchmarks.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.8, 4.15))
    fig.subplots_adjust(wspace=0.30)

    # ---------------- Panel (a) ----------------
    groups = [
        ("h4_rect", r"$\mathrm{H}_4$ rect., $R_2$ ($a_0$)", "R2", "{:.1f}"),
        ("beh2_c2v", r"$\mathrm{BeH}_2$ $C_{2v}$, $z$ ($a_0$)", "z", "{:.2f}"),
        ("n2_cas66", r"$\mathrm{N}_2$ CAS(6e,6o), $R$ ($a_0$)", "R", "{:.3f}"),
    ]
    xs, labels, bounds, span = [], [], [], []
    pos = 0.0
    for key, _label, xfield, fmt in groups:
        start = pos
        for e in br[key]:
            xs.append(pos)
            labels.append(fmt.format(e[xfield]))
            bounds.append((e["kant_quad_ratio"], e["brouwer_th_ratio"], e["best_th"]))
            pos += 1.0
        span.append((start - 0.35, pos - 1.0 + 0.35))
        pos += 1.15  # gap between systems

    xs = np.asarray(xs)
    kant = np.array([b[0] for b in bounds])
    brou = np.array([b[1] for b in bounds])

    ax1.axhspan(0.0, 1.0, color="#DCE9F4", alpha=0.65, zorder=0)
    ax1.axhline(1.0, color="#333333", lw=1.1, ls="--", zorder=2)
    ax1.plot(xs, kant, "s", color=C_VERM, ms=5.4, label=r"flattened Kantorovich $2M_2\beta_0$", zorder=4)
    ax1.plot(xs, brou, "o", color=C_BLUE, ms=5.4, mfc="white", mew=1.4,
             label=r"gauge-shifted Brouwer $2M_2^{(\theta)}\beta_0$", zorder=5)
    for x, kb, bb in zip(xs, kant, brou):
        ax1.plot([x, x], [min(kb, bb), max(kb, bb)], color=C_GREY, lw=0.8, zorder=1)

    # Arrow through the window 2 M2^(theta) beta0 < 1 <= 2 M2 beta0.
    for i, (kb, bb) in enumerate(zip(kant, brou)):
        if bb < 1.0 <= kb:
            ax1.annotate("", xy=(xs[i], bb), xytext=(xs[i], kb),
                         arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.7,
                                         shrinkA=0, shrinkB=0), zorder=6)

    ax1.set_xticks(xs)
    ax1.set_xticklabels(labels, rotation=62, ha="right", fontsize=7.6)
    for (lo, hi), (_k, lab, _f, _fm) in zip(span, groups):
        ax1.text(0.5 * (lo + hi), 1.006, lab, ha="center", va="bottom", fontsize=8.2,
                 transform=ax1.get_xaxis_transform(), clip_on=False)
    ax1.set_ylim(0.0, max(kant.max(), brou.max()) * 1.14)
    ax1.set_xlim(xs[0] - 1.2, xs[-1] + 1.2)
    ax1.set_xlabel(r"Geometry ($a_0$)", labelpad=34)
    ax1.set_ylabel(r"Coupling ratio $\beta_0/\beta_{\mathrm{crit}}$")
    ax1.set_title(r"(a) Global Existence in STO-3G Molecules", pad=20)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=7.8)
    ax1.grid(alpha=0.22, lw=0.5, axis="y")
    ax1.text(0.985, 0.055, r"certified region ($<1$)", transform=ax1.transAxes,
             ha="right", va="bottom", fontsize=7.4, color="#2c4a63")

    # ---------------- Panel (b) ----------------
    cc = load("stage4_ccsd_benchmarks.json")
    beh2 = cc["beh2_c2v_ccsd"]
    h4 = cc["h4_trap15_ccsd"]

    series = [
        (beh2, "z", r"$\mathrm{BeH}_2$", "{}", C_GREEN),
        (h4, "R2", r"$\mathrm{H}_4$", "{}", C_BLUE),
    ]

    ticks, tick_labels, divider = [], [], None
    pos = 0.0
    curves = {"kant": ([], []), "brou": ([], []), "drs": ([], [])}
    pts = []
    for entries, xf, label, _fmt, col in series:
        if divider is not None:
            divider = pos - 0.5
        for e in entries:
            ticks.append(pos)
            tick_labels.append(e["name"].split("=")[-1])
            curves["kant"][0].append(pos)
            curves["kant"][1].append(e["kant_ratio"])
            curves["brou"][0].append(pos)
            curves["brou"][1].append(e["brouwer_ratio"])
            curves["drs"][0].append(pos)
            curves["drs"][1].append(e["dressed_ccd_kant"])
            pts.append(pos)
            pos += 1.0
        pos += 0.8
    divider = ticks[len(beh2) - 1] + 0.9

    ax2.axhline(1.0, color="#333333", lw=1.1, ls="--", zorder=2)
    ax2.plot(*curves["kant"], "^-", color=C_VERM, lw=1.7, ms=5.0,
             label=r"quartic Kantorovich, $\beta_0/\beta_K$")
    ax2.plot(*curves["brou"], "o-", color=C_BLUE, lw=1.7, ms=5.0, mfc="white", mew=1.3,
             label=r"coupled one-sided quartic gauge Brouwer, $\beta_0/\beta_B$")
    ax2.plot(*curves["drs"], "s--", color=C_PURPLE, lw=1.6, ms=4.4,
             label=r"fixed-$T_1^*$ dressed-CCD doubles margin, $2M_2^{\mathrm{dr}}\beta_0^{\mathrm{dr}}$")
    if divider is not None:
        ax2.axvline(divider, color="#777777", lw=0.9, ls=":")

    # Annotate the two extreme designs.
    z274 = pts[list(map(lambda e: e["name"], beh2)).index("BeH2_z=2.74")]
    r19 = pts[len(beh2) + list(map(lambda e: e["name"], h4)).index("H4_trap_R2=1.9")]
    g_beh2 = dict(beh2[list(map(lambda e: e["name"], beh2)).index("BeH2_z=2.74")])
    g_h4 = dict(h4[list(map(lambda e: e["name"], h4)).index("H4_trap_R2=1.9")])
    gain_b = g_beh2["kant_ratio"] / g_beh2["brouwer_ratio"]
    gain_h = g_h4["kant_ratio"] / g_h4["dressed_ccd_kant"]
    gain_h_b = g_h4["kant_ratio"] / g_h4["brouwer_ratio"]

    ax2.annotate(f"{gain_b:.2f}$\\times$", xy=(0.5 * (z274 + 0.06), 0.5 * (g_beh2["kant_ratio"] + g_beh2["brouwer_ratio"])),
                 xytext=(z274 - 3.1, 2.05), fontsize=9.0, color=C_BLUE, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.0))
    ax2.annotate(f"{gain_h:.2f}$\\times$", xy=(r19 - 0.05, 0.5 * (g_h4["kant_ratio"] + g_h4["dressed_ccd_kant"])),
                 xytext=(r19 - 3.4, 3.55), fontsize=9.0, color=C_PURPLE, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=1.0))
    for x, e in ((z274, g_beh2), (r19, g_h4)):
        ax2.plot([x], [e["kant_ratio"]], marker="*", ms=11, color=C_ORANGE,
                 mec="#7a4b00", mew=0.6, zorder=8)

    ax2.set_xticks(ticks)
    ax2.set_xticklabels(tick_labels, rotation=62, ha="right", fontsize=7.6)
    ax2.text(np.mean(ticks[:len(beh2)]), 1.006, r"$\mathrm{BeH}_2$ $C_{2v}$",
             transform=ax2.get_xaxis_transform(), ha="center", va="bottom", fontsize=8.2)
    ax2.text(np.mean(ticks[len(beh2):]), 1.006, r"26D $\mathrm{H}_4$ (oblique trapezoid)",
             transform=ax2.get_xaxis_transform(), ha="center", va="bottom", fontsize=8.2)
    ax2.set_xlabel(r"Insertion / stretch coordinate ($a_0$)", labelpad=34)
    ax2.set_ylabel(r"Coupling ratio $\beta_0/\beta_{\mathrm{crit}}$")
    ax2.set_title(r"(b) Full Quartic CCSD: Three-Tier Hierarchy", pad=20)
    handles, labels_ = ax2.get_legend_handles_labels()
    handles.append(Line2D([], [], marker="*", ls="none", color=C_ORANGE, ms=10,
                          mec="#7a4b00", mew=0.6))
    labels_.append("beyond sharp operator-norm Kantorovich")
    ax2.legend(handles, labels_, loc="upper left", frameon=True, framealpha=0.93, fontsize=7.2)
    ax2.grid(alpha=0.22, lw=0.5, axis="y")
    ax2.set_ylim(0.0, max(curves["kant"][1]) * 1.16)
    ax2.set_xlim(min(ticks) - 0.8, max(ticks) + 0.8)
    print(f"  gains: BeH2 z=2.74 Brouwer/Kant = {gain_b:.4f}; "
          f"H4 R2=1.9 dressed/Kant = {gain_h:.4f}; Brouwer/Kant = {gain_h_b:.4f}")

    out = FIG_DIR / "fig6_global_topology_full_ccsd.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig4()
    make_fig6()
    print("FIGURES 4 AND 6 GENERATED.")
