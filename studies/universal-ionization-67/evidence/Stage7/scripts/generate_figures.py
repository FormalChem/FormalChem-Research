"""Generate 7 publication-grade vector figures (.pdf + 300 DPI .png) for the ionization paper.

Dynamic data are read at runtime: every certificate curve in
`attempts/Conjectures/W4_IonizationSublinear/probes/*.json`, the finite-charge witness
tables of `lean/W4Ionization/Unconditional/RealHPS7FiniteWitness.lean`, the four-channel
records of `RealHPS7Calibrated.lean` / `RealHPS7VirialUniform.lean`, the per-atom margins
parsed from the audited Lean modules, and the module / declaration counts of
`audit_w4_full.log`. Fixed constants with no runtime source are literature baselines
(Lieb 1984, Nam 2012, the prior s=2 cosine-SOS rows, Fefferman--Seco--SSS) and a small
number of summary values copied by hand from the audited Lean modules (for example the
exact Li N=4 margin 19/12500 = 0.00152 Ha); each such constant is annotated where it is
defined.
Pure CPU, Python -B, zero scipy/pip dependencies.
"""
from __future__ import annotations

import argparse
import ast
from bisect import bisect_right
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction as Q
from itertools import combinations
import glob
import importlib.util
import json
import math
from pathlib import Path
import re
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import FancyBboxPatch, Patch
import numpy as np

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------
BASE = Path(__file__).resolve().parent.parent
ROOT = BASE.parents[3]
PROBES = BASE / "probes"
LEAN_ROOT = ROOT / "lean/Conjectures/UniversalIonization/Stage7/lean" / "W4Ionization"
OUT_DIR = BASE / "paper_archive" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

# ---------------------------------------------------------------------------
# Publication typography & muted colorblind-safe palette (Nature / CMP / AMS)
# ---------------------------------------------------------------------------
PALETTE = {
    "navy": "#1B365D",       # primary new result
    "crimson": "#B22234",    # breakthrough / peak / highlight
    "teal": "#0E7C7B",       # secondary certified / positive gap
    "amber": "#C97A00",      # threshold / ceiling / warning
    "purple": "#664C8E",     # multiscale / FCI
    "steel": "#5A6778",      # prior baseline
    "slate": "#8D99AE",      # light secondary baseline
    "charcoal": "#1F242D",   # dark text / physical ground truth
    "soft_red": "#F4D6D9",
    "soft_teal": "#D4ECEB",
    "soft_amber": "#FBE9C7",
    "soft_navy": "#D9E3F0",
    "soft_gray": "#ECEFF4",
}

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif", "Times New Roman", "serif"],
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 10.0,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "legend.fontsize": 8.2,
    "axes.linewidth": 0.85,
    "axes.edgecolor": "#2B2D42",
    "xtick.major.width": 0.8,
    "ytick.major.width": 0.8,
    "xtick.minor.width": 0.55,
    "ytick.minor.width": 0.55,
    "xtick.direction": "out",
    "ytick.direction": "out",
    "grid.color": "#CBD2DC",
    "grid.linewidth": 0.6,
    "grid.linestyle": "--",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.08,
})


def qf(x) -> float:
    """Parse exact rational string or number into float."""
    if isinstance(x, (int, float)):
        return float(x)
    return float(Q(x))


def style_axes(ax, hide_top_right: bool = True):
    if hide_top_right:
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
    ax.grid(True, which="major", alpha=0.45, zorder=0)
    ax.set_axisbelow(True)


def save_figure(fig: plt.Figure, stem: str) -> dict:
    pdf_path = OUT_DIR / f"{stem}.pdf"
    png_path = OUT_DIR / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf")
    fig.savefig(png_path, format="png", dpi=300)
    plt.close(fig)
    # Read PNG pixel dimensions from header
    with open(png_path, "rb") as f:
        hdr = f.read(24)
        w = int.from_bytes(hdr[16:20], "big")
        h = int.from_bytes(hdr[20:24], "big")
    return {
        "pdf": str(pdf_path),
        "pdf_bytes": pdf_path.stat().st_size,
        "png": str(png_path),
        "png_bytes": png_path.stat().st_size,
        "png_px": (w, h),
    }


# ===========================================================================
# FIGURE 1: Universal Slope Landscape & Asymptotic Progression
# ===========================================================================
def generate_fig1() -> dict:
    u3 = PROBES / "universal_slope_3ch"
    u4 = PROBES / "universal_break_1052"
    ceiling = json.loads((u3 / "ceiling.json").read_text())
    ceiling_probe = json.loads((u4 / "ceiling.json").read_text())
    radial_up = json.loads((u3 / "radial_upper.json").read_text())
    finite_z = json.loads((u3 / "finite_z.json").read_text())
    power_obs = json.loads((PROBES / "newtool_operator_pauli_tf" / "power_obstructions.json").read_text())
    multiscale = json.loads((PROBES / "newtool_operator_pauli_tf" / "multiscale_screening.json").read_text())

    # Verify Lean 4 constants directly from CertS445.lean & CeilingSharpBridge.lean
    cert445_src = (LEAN_ROOT / "Universal" / "CertS445.lean").read_text(encoding="utf-8")
    ceil_bridge_src = (LEAN_ROOT / "Universal" / "CeilingSharpBridge.lean").read_text(encoding="utf-8")
    assert "94807 / 100000" in cert445_src or "94807/100000" in cert445_src
    assert "(34 / 5 : ℝ)" in cert445_src
    m_ceil = re.search(
        r"theorem\s+variational_ceiling_sharp_toReal\b.*?≤\s*([0-9]+\s*/\s*[0-9]+)",
        ceil_bridge_src,
        re.S,
    )
    assert m_ceil, "Could not parse variational_ceiling_sharp_toReal from CeilingSharpBridge.lean"
    uniform_ceil_q = Q(re.sub(r"\s+", "", m_ceil.group(1)))
    assert uniform_ceil_q == Q(9513, 10000), f"Unexpected uniform barrier: {uniform_ceil_q}"

    # Load all verified 3-channel certificates in s in [3.5, 4.8]
    by_s_ext: dict[float, float] = {}
    by_s_base: dict[float, float] = {}
    for fp in sorted(glob.glob(str(u3 / "verified_*.json"))):
        d = json.loads(Path(fp).read_text())
        if d.get("status") != "integer_interval_proof_passed":
            continue
        if d.get("channels") != 3:
            continue
        s_val = float(d["s"])
        if not (3.5 <= s_val <= 4.8):
            continue
        k_val = qf(d["kappa"])
        name = Path(fp).name
        if "extended" in name:
            by_s_ext[s_val] = max(by_s_ext.get(s_val, 0.0), k_val)
        elif "compact" not in name:
            by_s_base[s_val] = max(by_s_base.get(s_val, 0.0), k_val)

    # Load verified 4-channel certificates in probes/universal_break_1052/
    ch4_pts: list[tuple[float, float]] = []
    for fp in sorted(glob.glob(str(u4 / "channel_4_*.json"))):
        d = json.loads(Path(fp).read_text())
        if d.get("channels") != 4:
            continue
        ch4_pts.append((float(d["s"]), qf(d["kappa"])))
    ch4_pts.sort()
    ch4_s = [p[0] for p in ch4_pts]
    ch4_k = [p[1] for p in ch4_pts]

    ch4_445 = json.loads((u4 / "channel_4_4.45.json").read_text())
    s445_prev = qf(ch4_445["kappa"])                       # 94807/100000 (earlier certificate)

    # Upgraded four-channel record: read straight from the Lean headline modules.
    cal_src = (LEAN_ROOT / "Unconditional" / "RealHPS7Calibrated.lean").read_text(encoding="utf-8")
    vir_src = (LEAN_ROOT / "Unconditional" / "RealHPS7VirialUniform.lean").read_text(encoding="utf-8")
    m_v2 = re.search(r"real_fermion_ionization_s445_v2[\s\S]*?\(200000\s*:\s*ℝ\)\s*/\s*(\d+)[\s\S]*?\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)", cal_src)
    assert m_v2 and m_v2.group(1) == "189667", "could not parse the s=4.45 v2 record from Lean"
    assert m_v2.group(2) == "6285333" and m_v2.group(3) == "1000000"
    vir_statement = vir_src.split("real_fermion_ionization_s445_virial", 1)[1].split(":= by", 1)[0]
    vir_pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)", vir_statement)]
    assert (200000, 189667) in vir_pairs and (1084899, 200000) in vir_pairs, vir_pairs
    s445_lo = Q(189667, 200000)                            # 0.948335
    s445_slope = float(1 / s445_lo)                        # 200000/189667 = 1.0544796...
    s445_C = 6285333.0 / 1000000.0                         # 6.285333
    s445_C_vir = 1084899.0 / 200000.0                      # 5.424495
    slope_prev = float(1 / s445_prev)                      # 1.0547744...

    # Best 3-channel certified curve across s in [3.5, 4.8]
    all_s = sorted(set(by_s_ext) | set(by_s_base))
    env_s = [sv for sv in all_s if (sv in by_s_ext or sv in (3.5, 4.8))]
    env_k = [max(by_s_ext.get(sv, 0.0), by_s_base.get(sv, 0.0)) for sv in env_s]

    # Proven all-s ceilings (initial 4769/5000 and tightened uniform barrier 9513/10000 from Lean 4)
    ceiling_val = qf(ceiling["all_s_ge_1_upper"])          # 4769/5000 = 0.9538
    ceiling_inv = qf(ceiling["inverse_lower"])             # 5000/4769 = 1.0484378...
    uniform_ceil_val = float(uniform_ceil_q)               # 9513/10000 = 0.9513
    uniform_ceil_inv = float(1 / uniform_ceil_q)           # 10000/9513 = 1.051193104... (> 1.051193)
    slope_gap_to_barrier = s445_slope - uniform_ceil_inv   # 0.0032866... (< 0.00329)

    s4_lo = qf(finite_z["4.0"]["k"])                       # 0.94191
    s4_hi = qf(radial_up["upper_rational"])                # 0.9426559
    s43_lo = qf(finite_z["4.3"]["k"])                      # 0.94657
    s43_slope = qf(finite_z["4.3"]["slope"])               # 100000/94657
    s43_C = qf(finite_z["4.3"]["C"])                       # 162/25 = 6.48
    s40_slope = qf(finite_z["4.0"]["slope"])               # 100000/94191
    s40_C = qf(finite_z["4.0"]["C"])                       # 147/25 = 5.88

    # Certified pointwise upper-envelope trial bounds from ceiling.json + s=4.0
    obs_pts = [(4.0, qf(power_obs["s"]["4"]["beta_upper"]))]
    for skey in ("4.3", "4.4", "4.45", "4.5", "4.6", "4.65", "4.7", "4.8"):
        if skey in ceiling_probe["fixed"]:
            best_u = min(qf(v) for v in ceiling_probe["fixed"][skey].values())
            obs_pts.append((float(skey), best_u))

    # Historical kappa values
    k_1ch_s3 = 2297.0 / 2500.0   # 0.9188 (1-channel cosine-SOS, s=3)
    k_hps = 0.8941               # HPS 2025 (s=3, 1/1.1185)
    k_nam = 0.8197               # Nam 2012 (1/1.22)

    # Multiscale bound & crossovers from multiscale_screening.json
    ms_pref = float(multiscale["charge_log_prefactor"])    # 33512
    z_cross_3ch = float(multiscale["log_crossover_against_three_channel"]["first_integer_Z"])
    z_cross_pow = float(multiscale["crossover_against_three_channel"]["first_integer_Z"])
    pow_exp = int(math.floor(math.log10(z_cross_pow)))
    pow_mant = z_cross_pow / (10.0 ** pow_exp)

    # Exact bisection for log multiscale crossover against new 4-channel s=4.45 bound.
    # The baseline is the Virial sharpening 200000/189667 Z + 5.424495 Z^{1/3}, matching
    # the statement in the paper text. Using the mean-field coefficient 6.285333 instead
    # gives the same root to ten significant digits, because the whole Z^{1/3} term is of
    # order 10^{-31} at the crossover.
    lo_lz, hi_lz = 45.0, 50.0
    for _ in range(90):
        mid_lz = 0.5 * (lo_lz + hi_lz)
        zv = 10.0 ** mid_lz
        ms_v = ms_pref * (zv ** (-1.0 / 7.0)) * ((3.0 + math.log(zv)) ** (3.0 / 7.0))
        ch4_v = (s445_slope - 1.0) + s445_C_vir * (zv ** (-2.0 / 3.0))
        if ms_v > ch4_v:
            lo_lz = mid_lz
        else:
            hi_lz = mid_lz
    log10_z_cross_4ch = 0.5 * (lo_lz + hi_lz)
    c4_exp = int(math.floor(log10_z_cross_4ch))
    c4_mant = 10.0 ** (log10_z_cross_4ch - c4_exp)
    c3_exp = int(math.floor(math.log10(z_cross_3ch)))
    c3_mant = z_cross_3ch / (10.0 ** c3_exp)

    fig = plt.figure(figsize=(12.6, 5.25))
    outer = GridSpec(1, 2, figure=fig, width_ratios=[1.05, 1.07], wspace=0.27)

    # --- Panel (a): Split-y axis for full benchmark context + tight peak resolution ---
    left_gs = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[0], height_ratios=[3.3, 1.0], hspace=0.09)
    ax_top = fig.add_subplot(left_gs[0])
    ax_bot = fig.add_subplot(left_gs[1], sharex=ax_top)

    style_axes(ax_top)
    style_axes(ax_bot)
    ax_top.spines["bottom"].set_visible(False)
    ax_top.tick_params(axis="x", which="both", bottom=False, labelbottom=False)
    ax_bot.spines["top"].set_visible(False)

    # Shaded forbidden region above certified uniform Lean 4 ceiling (9513/10000)
    ax_top.axhspan(uniform_ceil_val, 0.9615, color=PALETTE["soft_amber"], alpha=0.52, zorder=1)
    ax_top.axhspan(ceiling_val, 0.9615, color=PALETTE["soft_amber"], alpha=0.38, zorder=1)

    # Earlier five-profile ceiling (4769/5000 = 0.9538)
    ax_top.axhline(ceiling_val, color="#9C640C", ls=":", lw=1.2, zorder=3)
    ax_top.text(
        3.485, ceiling_val + 0.00055,
        r"Earlier ceiling (4769/5000): $0.9538$ ($\frac{5000}{4769} \approx 1.048438$)",
        fontsize=7.30, color="#8A5200", va="bottom", ha="left", zorder=6
    )

    # Certified uniform Lean 4 barrier (9513/10000 = 0.9513) — compact 3-line block staying left of s=4.22
    ax_top.axhline(uniform_ceil_val, color=PALETTE["amber"], ls="--", lw=1.6, zorder=4)
    ax_top.text(
        3.485, uniform_ceil_val - 0.00055,
        r"$\mathbf{Certified\ uniform\ barrier\ (9513/10000,\ Lean\ 4)}$:" + "\n"
        + r"$\sup_{s\geq 1}\beta_s^{\mathrm{3D}} \leq 0.9513$ ($\frac{10000}{9513} > 1.051193$)" + "\n"
        + r"($s \geq 1$, measurable $0 < c \leq g(r) \leq C$)",
        fontsize=6.45, color="#7A4400", va="top", ha="left",
        bbox=dict(boxstyle="round,pad=0.16", fc="#FFFDF7", ec="none", alpha=0.88),
        zorder=6
    )

    # Certified 3-channel curve (extended envelope)
    ax_top.plot(env_s, env_k, color=PALETTE["navy"], lw=1.9, zorder=4,
                label=r"3-ch ($\ell\leq 2$) extended $\kappa_s$")
    ax_top.scatter(env_s, env_k, color=PALETTE["navy"], s=28, zorder=5, edgecolors="white", linewidths=0.55)

    # Compact 3-channel points (open circles)
    base_only_s = [sv for sv in all_s if sv in by_s_base and sv not in (3.5, 4.8)]
    base_only_k = [by_s_base[sv] for sv in base_only_s]
    ax_top.scatter(base_only_s, base_only_k, facecolors="white", edgecolors=PALETTE["steel"],
                   s=22, linewidths=0.9, zorder=4, label=r"Compact 3-ch ($\leq 30$ terms)")

    # 4-channel curve (ell=0,1,2,3)
    ax_top.plot(ch4_s, ch4_k, color=PALETTE["crimson"], lw=2.0, zorder=6,
                label=r"4-ch ($\ell\leq 3$) $\kappa_s$")
    ax_top.scatter(ch4_s, ch4_k, marker="D", color=PALETTE["crimson"], s=28, zorder=7,
                   edgecolors="white", linewidths=0.55)

    # Certified pointwise upper-envelope trial bounds (decreases past s~4.65; 3-ch lower bound also decreases at s=4.7, 4.8)
    obs_s = [p[0] for p in obs_pts]
    obs_u = [p[1] for p in obs_pts]
    ax_top.scatter(obs_s, obs_u, marker="v", color=PALETTE["amber"], s=30, zorder=6,
                   edgecolors="#6E4100", linewidths=0.45,
                   label=r"Certified upper envelope on $\beta_s^{\mathrm{3D}}$")

    # Tight bracket highlight at s = 4.0: [0.94191, 0.9426559]
    ax_top.plot([4.0, 4.0], [s4_lo, s4_hi], color=PALETTE["teal"], lw=3.2, solid_capstyle="butt", zorder=5)
    ax_top.annotate(
        r"$s=4$ tight bracket:" + "\n" + r"$[0.94191,\; 0.9426559]$",
        xy=(4.0, s4_lo - 0.0002),
        xytext=(3.495, 0.9372),
        fontsize=7.2, color=PALETTE["teal"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec=PALETTE["teal"], lw=0.75, alpha=0.95),
        arrowprops=dict(arrowstyle="->", color=PALETTE["teal"], lw=0.9, connectionstyle="arc3,rad=-0.12"),
        zorder=7,
    )

    # 3-ch peak callout at s = 4.3
    ax_top.scatter([4.3], [s43_lo], marker="o", s=55, facecolors="none",
                   edgecolors=PALETTE["navy"], linewidths=1.5, zorder=7)
    ax_top.annotate(
        r"3-ch ($s=4.3$):" + "\n" + r"$\kappa = 0.94657 \Rightarrow \approx 1.056446\,Z$",
        xy=(4.3, s43_lo - 0.0003),
        xytext=(3.95, 0.9316),
        fontsize=7.25, color=PALETTE["navy"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="#F5F8FC", ec=PALETTE["navy"], lw=0.8, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=PALETTE["navy"], lw=0.95, connectionstyle="arc3,rad=0.14"),
        zorder=8,
    )

    # 4-ch record star at s = 4.45 (unconditional on RealHamiltonian.H Z N for all Z >= 1)
    ax_top.scatter([4.45], [s445_lo], marker="*", s=205, color=PALETTE["crimson"],
                   edgecolors="white", linewidths=0.75, zorder=9)
    ax_top.annotate(
        r"$\mathbf{4\text{-}ch\ record\ s=4.45\ (uncond.\ 3D)}$:" + "\n"
        + r"$\kappa = \frac{189667}{200000} = 0.948335$" + "\n"
        + rf"$\Rightarrow \approx {s445_slope:.6f}\,Z$ (gap $\approx {slope_gap_to_barrier:.6f}$)",
        xy=(4.45, s445_lo),
        xytext=(4.60, 0.9390),
        fontsize=7.15, color=PALETTE["crimson"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.24", fc="#FFF7F8", ec=PALETTE["crimson"], lw=0.95, alpha=0.97),
        arrowprops=dict(arrowstyle="->", color=PALETTE["crimson"], lw=1.1, connectionstyle="arc3,rad=0.18"),
        zorder=9,
    )

    # 1-channel cosine-SOS (s=3) benchmark in top panel
    ax_top.axhline(k_1ch_s3, color=PALETTE["steel"], ls=":", lw=1.25, zorder=2)
    ax_top.text(3.49, k_1ch_s3 + 0.0006, r"1-ch cosine-SOS ($s=3$): $\kappa = 0.9188$",
                fontsize=7.6, color=PALETTE["steel"], va="bottom", ha="left")

    # Bottom sub-axis: HPS 2025 & Nam 2012
    ax_bot.axhline(k_hps, color=PALETTE["purple"], ls="-.", lw=1.25, zorder=2)
    ax_bot.text(3.49, k_hps - 0.004, r"HPS (2025, $s=3$): $\kappa \approx 0.8941$",
                fontsize=7.8, color=PALETTE["purple"], va="top", ha="left")

    ax_bot.axhline(k_nam, color=PALETTE["slate"], ls="--", lw=1.25, zorder=2)
    ax_bot.text(3.49, k_nam + 0.004, r"Nam (2012, $s=2$): $\kappa \approx 0.8197$",
                fontsize=7.8, color="#4A5568", va="bottom", ha="left")

    ax_top.set_xlim(3.45, 5.10)
    ax_top.set_xticks([3.6, 3.8, 4.0, 4.2, 4.4, 4.6, 4.8, 5.0])
    ax_top.set_ylim(0.915, 0.9598)
    ax_bot.set_ylim(0.805, 0.904)
    ax_bot.set_yticks([0.82, 0.85, 0.88])
    ax_top.set_yticks([0.92, 0.93, 0.94, 0.95])
    ax_bot.set_xlabel(r"Radial weight exponent $s$")
    ax_top.set_ylabel(r"Certified 3D constant $\kappa_s \leq \beta_s^{\mathrm{3D}}$")
    ax_top.yaxis.set_label_coords(-0.13, 0.36)

    # Diagonal axis-break marks between ax_top and ax_bot
    d = 0.012
    kw = dict(transform=ax_top.transAxes, color="#2B2D42", clip_on=False, lw=0.9)
    ax_top.plot((-d, +d), (-d, +d), **kw)
    kw2 = dict(transform=ax_bot.transAxes, color="#2B2D42", clip_on=False, lw=0.9)
    ax_bot.plot((-d, +d), (1 - d * 3.1, 1 + d * 3.1), **kw2)

    ax_top.legend(loc="lower right", frameon=True, facecolor="white", edgecolor="#D0D7DE",
                  framealpha=0.95, fontsize=6.9, handlelength=1.6, borderpad=0.36, labelspacing=0.26)
    ax_top.set_title(r"(a) Certified Variational Bounds on $\beta_s^{\mathrm{3D}}$ ($s \in [3.5, 4.8]$)",
                     loc="left", pad=8)

    # --- Panel (b): Universal Fermionic Bounds N_c(Z)/Z across log10(Z) in [0, 50] ---
    ax_b = fig.add_subplot(outer[1])
    style_axes(ax_b)

    logZ = np.linspace(0.0, 50.0, 1200)
    Z = 10.0 ** logZ
    mask4 = Z >= 4.0

    y_lieb = 1.0 + 1.0 / Z
    y_nam = 0.22 + 3.0 * (Z ** (-2.0 / 3.0))
    y_hps = (1.1185 - 1.0) + 4.0 * (Z ** (-2.0 / 3.0))
    y_1ch_s3 = (2500.0 / 2297.0 - 1.0) + 3.91 * (Z ** (-2.0 / 3.0))
    y_s40 = (s40_slope - 1.0) + s40_C * (Z ** (-2.0 / 3.0))
    y_s43 = (s43_slope - 1.0) + s43_C * (Z ** (-2.0 / 3.0))
    y_s445 = (s445_slope - 1.0) + s445_C * (Z ** (-2.0 / 3.0))
    y_s445_vir = (s445_slope - 1.0) + s445_C_vir * (Z ** (-2.0 / 3.0))

    # Exact crossovers of the two s=4.45 curves with the s=3 1-channel curve, obtained by
    # solving (200000/189667 - 1) + c Z^{-2/3} = (2500/2297 - 1) + 3.91 Z^{-2/3} for Z.
    # Both roots are computed from the same constants that define the plotted curves, so the
    # annotation below cannot drift away from the drawn lines.
    def _crossover_z(c_coeff: float) -> float:
        a445 = 200000.0 / 189667.0 - 1.0
        a3 = 2500.0 / 2297.0 - 1.0
        return ((c_coeff - 3.91) / (a3 - a445)) ** 1.5

    z_cross_445 = _crossover_z(s445_C)          # 586.6181...
    z_cross_445_vir = _crossover_z(s445_C_vir)  # 298.6555...
    y_sub = 180.0 * (Z ** (-1.0 / 9.0))
    y_ms = ms_pref * (Z ** (-1.0 / 7.0)) * ((3.0 + np.log(Z)) ** (3.0 / 7.0))
    y_floor_init = ceiling_inv - 1.0       # 5000/4769 - 1 = 0.0484378...
    y_floor_unif = uniform_ceil_inv - 1.0  # 10000/9513 - 1 = 0.0511931...

    # Historical bounds
    ax_b.plot(logZ, y_lieb, color="#9AA5B4", ls=":", lw=1.35, label=r"Lieb (1984): $2+Z^{-1}$", zorder=2)
    ax_b.plot(logZ, y_nam, color=PALETTE["slate"], ls="-.", lw=1.4, label=r"Nam (2012): $1.22+3Z^{-2/3}$", zorder=2)
    ax_b.plot(logZ[mask4], y_hps[mask4], color=PALETTE["steel"], ls="--", lw=1.4,
              label=r"HPS (2025): $1.1185+4Z^{-2/3}$", zorder=3)
    ax_b.plot(logZ[mask4], y_1ch_s3[mask4], color="#3B6EA5", ls="--", lw=1.45,
              label=r"1-ch cosine-SOS ($s=3$)", zorder=3)

    # This work: 3-channel (s=4.0, s=4.3), unconditional 4-channel (s=4.45), multiscale slope-1 log
    ax_b.plot(logZ[mask4], y_s40[mask4], color=PALETTE["teal"], lw=1.45, ls="--",
              label=r"3-ch ($s=4.0$)$^*$ (cond.)", zorder=4)
    ax_b.plot(logZ[mask4], y_s43[mask4], color=PALETTE["navy"], lw=1.75,
              label=r"3-ch ($s=4.3$)$^*$ (cond.)", zorder=5)
    ax_b.plot(logZ, y_s445, color=PALETTE["crimson"], lw=2.25,
              label=r"$\mathbf{4\text{-}ch\ (s=4.45,\ uncond.\ 3D)}$", zorder=6)
    ax_b.plot(logZ, y_s445_vir, color="#8E1B2A", lw=1.9, ls=(0, (5, 2)),
              label=r"4-ch Virial (uncond. 3D)", zorder=6)
    ax_b.plot(logZ, y_sub, color=PALETTE["teal"], lw=2.0, ls=(0, (1.2, 1.4)),
              label=r"$\mathbf{Asymptotic\ neutrality}$: $1+180Z^{-1/9}$", zorder=6)
    ax_b.plot(logZ, y_ms, color=PALETTE["purple"], lw=2.1,
              label=r"Slope-1 log$^\dagger$ (cond.)", zorder=7)

    # Certified uniform radial-weight barrier (10000/9513) & earlier ceiling (5000/4769)
    ax_b.axhspan(0.012, y_floor_unif, color=PALETTE["soft_amber"], alpha=0.28, zorder=1)
    ax_b.axhline(y_floor_unif, color=PALETTE["amber"], ls="--", lw=1.55, zorder=4)
    ax_b.axhline(y_floor_init, color="#9C640C", ls=":", lw=1.15, zorder=3)
    ax_b.text(
        1.0, y_floor_init * 0.90,
        r"$\mathbf{Certified\ uniform\ barrier\ (9513/10000)}$: $\frac{10000}{9513} > 1.051193$"
        + "\n"
        + r"(Lean 4, $s \geq 1$, measurable $0 < c \leq g(r) \leq C$; earlier ceiling $\frac{4769}{5000} \Rightarrow \frac{5000}{4769} \approx 1.048438$)",
        fontsize=6.45, color="#7A4400", va="top", ha="left", zorder=6
    )

    # Direct on-curve annotation for the slope-1 multiscale curve (placed in open corridor between 1.1185 and 1.220)
    z_ms_ann = 10.0 ** 43.2
    y_ms_ann = ms_pref * (z_ms_ann ** (-1.0 / 7.0)) * ((3.0 + math.log(z_ms_ann)) ** (3.0 / 7.0))
    ax_b.annotate(
        r"Slope-1 log curve" + "\n" + r"(cond. on $\mathrm{MultiscaleScreeningInput}$)",
        xy=(43.2, y_ms_ann),
        xytext=(24.5, 0.165),
        fontsize=6.45, color=PALETTE["purple"], fontweight="bold", ha="center", va="center",
        bbox=dict(boxstyle="round,pad=0.20", fc="#FAF8FD", ec=PALETTE["purple"], lw=0.8, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=PALETTE["purple"], lw=0.95, connectionstyle="arc3,rad=0.05"),
        zorder=8,
    )

    # Crossover star on the 4-channel curve, evaluated on the same Virial-sharpened baseline
    # used by the bisection above (Z_x ~ 4.49e46, matching the bisection root 4.48644961467848e46;
    # 3-ch verified 3.48e46). The mean-field coefficient 6.285333 would place the star at the
    # same height to beyond ten significant digits, since the whole Z^{1/3} term is of order
    # 10^{-31} at the crossover, but the Virial coefficient is the one the bisection used.
    z4 = 10.0 ** log10_z_cross_4ch
    y_cross_4 = (s445_slope - 1.0) + s445_C_vir * (z4 ** (-2.0 / 3.0))
    ax_b.scatter([log10_z_cross_4ch], [y_cross_4], marker="*", s=180, color=PALETTE["crimson"],
                 edgecolors="white", linewidths=0.7, zorder=8)
    ax_b.axvline(log10_z_cross_4ch, color=PALETTE["crimson"], ls=":", lw=0.95, alpha=0.7, zorder=2)
    ax_b.annotate(
        rf"Log crossover vs 4-ch: $Z_\times \approx {c4_mant:.2f} \times 10^{{{c4_exp}}}$"
        + "\n"
        + rf"(3-ch verified ${c3_mant:.2f} \times 10^{{{c3_exp}}}$; pure-power ${pow_mant:.2f} \times 10^{{{pow_exp}}}$)",
        xy=(log10_z_cross_4ch, y_cross_4),
        xytext=(19.2, 0.0178),
        fontsize=7.2, color=PALETTE["crimson"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.25", fc="#FFF7F8", ec=PALETTE["crimson"], lw=0.85, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=PALETTE["crimson"], lw=1.05, connectionstyle="arc3,rad=0.16"),
        zorder=8,
    )

    # Direct curve-aligned asymptote callouts (clearly tied to their plotted curves, separated from legend & purple line)
    ax_b.text(44.8, 1.07, r"Lieb $\to 2.00$", fontsize=7.2, color="#6C7785", ha="center", va="bottom")
    ax_b.text(39.4, 0.233, r"Nam $\to 1.22$", fontsize=7.2, color="#5A6778", ha="right", va="bottom")
    ax_b.text(42.8, 0.125, r"HPS $\to 1.1185$", fontsize=7.2, color=PALETTE["steel"], ha="right", va="bottom")
    ax_b.text(43.2, 0.092, r"1-ch ($s\!=\!3$) $\to \approx\!1.0884$", fontsize=7.1, color="#3B6EA5", ha="right", va="bottom")
    # Exact computed crossovers (see _crossover_z above), placed in the clear white corridor
    # between the s=3 (1.0884) and 3-ch s=4.0 (1.062) asymptotes, left of the dotted neutrality curve.
    ax_b.text(7.5, 0.075,
              rf"$s\!=\!4.45$ crosses $s\!=\!3$ at $Z\approx{z_cross_445:.0f}$ (Virial: $Z\approx{z_cross_445_vir:.0f}$)",
              fontsize=6.7, color="#3B6EA5", ha="left", va="center")

    ax_b.set_yscale("log")
    ax_b.set_xlim(0.0, 50.0)
    ax_b.set_ylim(0.015, 2.35)

    # Custom y-ticks labeled as N_c(Z)/Z (exact values 1 + y)
    yt = [0.02, 0.05, 0.10, 0.20, 0.50, 1.00, 2.00]
    ax_b.set_yticks(yt)
    ax_b.set_yticklabels([f"{1.0 + v:.2f}" for v in yt])
    ax_b.yaxis.set_minor_locator(mticker.NullLocator())

    ax_b.set_xlabel(r"Nuclear charge $\log_{10} Z$")
    ax_b.set_ylabel(r"Upper bound ratio $N_c(Z)/Z$ (log excess $N_c/Z - 1$)")
    ax_b.set_title(r"(b) Finite-$Z$ Bounds ($s=4.45$ Uncond. 3D; $^*$,$^\dagger$ Cond.)", loc="left", pad=8)
    # Legend parked in the one curve-free rectangle of the panel (no curve, no annotation)
    ax_b.legend(loc="center", bbox_to_anchor=(0.212, 0.690), frameon=True,
                facecolor="white", edgecolor="#D0D7DE", framealpha=1.0,
                fontsize=5.40, handlelength=1.10, borderpad=0.22, labelspacing=0.14,
                handletextpad=0.50)

    info = save_figure(fig, "fig1_universal_slope_landscape")
    info["uniform_barrier_verified"] = {
        "s445_kappa": str(s445_lo),
        "earlier_s445_kappa": str(Q(ch4_445["kappa"])),
        "s445_slope": s445_slope,
        "s445_C": s445_C,
        "uniform_ceiling_kappa": str(uniform_ceil_q),
        "uniform_ceiling_slope": uniform_ceil_inv,
        "initial_ceiling_kappa": ceiling["all_s_ge_1_upper"],
        "initial_ceiling_slope": ceiling_inv,
        "slope_gap_to_barrier": slope_gap_to_barrier,
        "log10_z_cross_4ch": log10_z_cross_4ch,
    }
    return info


# ===========================================================================
# FIGURE 2: Light Atoms Periodic-Table Records (Z = 1..10) + Verified Margins
# ===========================================================================
def _parse_q(expr: str) -> Q:
    """Parse a simple Lean rational literal like '(-159 / 25)' or '83/50'."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    s = re.sub(r"\s+", "", s)
    return Q(s)


def _parse_q_list(expr: str) -> list[Q]:
    inner = expr.strip()
    if not inner:
        return []
    return [_parse_q(tok) for tok in inner.split(",") if tok.strip()]


def _read_li_ge6_lean_margin() -> Q:
    """Parse exact rational N=6 occupation margin directly from LiGe6.lean."""
    src = (LEAN_ROOT / "LithiumDianion" / "LiGe6.lean").read_text(encoding="utf-8")
    m = re.search(
        r"quadratic_removal_constant_screen\s+N\s+\(([^)]+)\)\s+\(([^)]+)\)\s+\(([^)]+)\)\s+\[([^\]]*)\]\s+\[\]\s+\(([^)]+)\)",
        src,
    )
    if not m:
        raise ValueError("Could not parse LiGe6.lean constant screen theorem parameters")
    beta = _parse_q(m.group(1))
    U = _parse_q(m.group(2))
    floor = _parse_q(m.group(3))
    s_levels = _parse_q_list(m.group(4))
    g = _parse_q(m.group(5))
    N = 6
    occ = N * floor + 2 * sum(t - floor for t in s_levels)
    return occ + N * g - beta * U


def _fmt_q_half_up(q: Q, decimals: int) -> str:
    """Format exact Fraction with decimal ROUND_HALF_UP (avoids IEEE-754 half-to-even drift)."""
    d = Decimal(q.numerator) / Decimal(q.denominator)
    quant = Decimal("1" if decimals == 0 else "0." + "0" * (decimals - 1) + "1")
    return str(d.quantize(quant, rounding=ROUND_HALF_UP))


def _read_lean_exact_margins() -> dict[str, Q]:
    """Read every light-atom Lean-certified margin directly from the Lean 4 source files."""
    out: dict[str, Q] = {}

    # He (N >= 3): dimensionless gradient coercivity from He3Weight.lean
    he3_src = (LEAN_ROOT / "HeliumSharp" / "He3Weight.lean").read_text(encoding="utf-8")
    m = re.search(r"theorem\s+gradient_coefficient\s*:.*?=\s*([0-9]+\s*/\s*[0-9]+)", he3_src, re.S)
    if not m:
        raise ValueError("Could not parse gradient_coefficient from He3Weight.lean")
    out["he3_coerc"] = _parse_q(m.group(1))

    # He (N = 3): unconditional three-electron eta-direction coercivity constant
    # from Unconditional/RealHe7Coercivity.lean (already > 1/200)
    he3_scalar_src = (LEAN_ROOT / "Unconditional" / "RealHe7Coercivity.lean").read_text(encoding="utf-8")
    m = re.search(
        r"\((7161428250691\s*/\s*1000000000000000)\s*:\s*ℝ\)\s*\*\s*‖v3\s+η‖", he3_scalar_src
    )
    if not m:
        raise ValueError("Could not parse the three-electron coercivity constant from RealHe7Coercivity.lean")
    out["he3_scalar"] = _parse_q(m.group(1))

    # He (N = 4): unconditional pure-kernel margin from Unconditional/RealHe4Main.lean
    he4_uncond_src = (LEAN_ROOT / "Unconditional" / "RealHe4Main.lean").read_text(encoding="utf-8")
    m = re.search(
        r"theorem\s+he4_cut_gap.*?([0-9]+\s*/\s*[0-9]+)\s*\*\s*‖fermionGraphValue\s+4",
        he4_uncond_src,
        re.S,
    )
    if not m:
        raise ValueError("Could not parse he4_cut_gap margin from Unconditional/RealHe4Main.lean")
    out["he4_uncond"] = _parse_q(m.group(1))

    # He (N >= 4): legacy conditional margin from He4Main.lean
    he4_src = (LEAN_ROOT / "HeliumDianion" / "He4Main.lean").read_text(encoding="utf-8")
    m = re.search(r"theorem\s+he4_margin_pos\s*:.*?=\s*([0-9]+\s*/\s*[0-9]+)", he4_src, re.S)
    if not m:
        raise ValueError("Could not parse he4_margin_pos from He4Main.lean")
    out["he4"] = _parse_q(m.group(1))

    # Li (N >= 5): exact margin from Li5Main.lean
    li5_src = (LEAN_ROOT / "LithiumDianion" / "Li5Main.lean").read_text(encoding="utf-8")
    m = re.search(r"theorem\s+li5_margin_exact\s*:.*?=\s*([0-9]+\s*/\s*[0-9]+)", li5_src, re.S)
    if not m:
        raise ValueError("Could not parse li5_margin_exact from Li5Main.lean")
    out["li5"] = _parse_q(m.group(1))

    # Li (N >= 6): exact margin from LiGe6.lean
    out["li6"] = _read_li_ge6_lean_margin()

    # Second-period upper bounds from SlaterTrials.lean
    slater_src = (LEAN_ROOT / "SecondPeriod" / "SlaterTrials.lean").read_text(encoding="utf-8")
    uppers: dict[str, Q] = {}
    for name in ("boronUpper", "carbonUpper", "nitrogenUpper", "oxygenUpper", "fluorineUpper", "neonUpper"):
        m = re.search(rf"def\s+{name}\s*:\s*ℚ\s*:=\s*([^\n]+)", slater_src)
        if not m:
            raise ValueError(f"Could not parse {name} from SlaterTrials.lean")
        uppers[name] = _parse_q(m.group(1))

    # Second-period theorems from SecondPeriod/Main.lean
    sp_src = (LEAN_ROOT / "SecondPeriod" / "Main.lean").read_text(encoding="utf-8")
    const_specs = [
        ("b9", "boron_nonbinding_ge_9"),
        ("c10", "carbon_nonbinding_ge_10"),
        ("n11", "nitrogen_nonbinding_ge_11"),
        ("o12", "oxygen_nonbinding_ge_12"),
        ("f14", "fluorine_nonbinding_ge_14"),
        ("ne15", "neon_nonbinding_ge_15"),
    ]
    for key, thm in const_specs:
        m = re.search(
            rf"theorem\s+{thm}.*?constant_screen_nonbinding\s+M\s+\([^)]+\)\s+\([^)]+\)\s+(\d+)\s+\([^)]+\)\s+"
            rf"\w+\s+\(([^)]+)\)\s+(\w+)\s+\(([^)]+)\)\s+\[([^\]]*)\]\s+\[([^\]]*)\]\s+\(([^)]+)\)",
            sp_src,
            re.S,
        )
        if not m:
            raise ValueError(f"Could not parse {thm} from SecondPeriod/Main.lean")
        N0 = int(m.group(1))
        beta = _parse_q(m.group(2))
        U = uppers[m.group(3)]
        floor = _parse_q(m.group(4))
        s_levels = _parse_q_list(m.group(5))
        p_levels = _parse_q_list(m.group(6))
        g = _parse_q(m.group(7))
        occ = N0 * floor + 2 * sum(t - floor for t in s_levels) + 6 * sum(t - floor for t in p_levels)
        out[key] = occ + N0 * g - beta * U

    # F (N = 13): 1-moment empty-core theorem in SecondPeriod/Main.lean
    m = re.search(
        r"theorem\s+fluorine_nonbinding_thirteen.*?quadratic_removal_empty_core_moment\s+(\d+)\s+"
        r"\(([^)]+)\)\s+(\w+)\s+\(([^)]+)\)\s+\[([^\]]*)\]\s+\[([^\]]*)\]\s+"
        r"\([^)]+\)\s+\w+\s+\([^)]+\)\s+\d+\s+\([^)]+\)\s+\(([^)]+)\)",
        sp_src,
        re.S,
    )
    if not m:
        raise ValueError("Could not parse fluorine_nonbinding_thirteen from SecondPeriod/Main.lean")
    N0 = int(m.group(1))
    beta = _parse_q(m.group(2))
    U = uppers[m.group(3)]
    floor = _parse_q(m.group(4))
    s_levels = _parse_q_list(m.group(5))
    p_levels = _parse_q_list(m.group(6))
    G_val = _parse_q(m.group(7))
    occ = N0 * floor + 2 * sum(t - floor for t in s_levels) + 6 * sum(t - floor for t in p_levels)
    out["f13"] = occ + G_val - beta * U

    return out


def generate_fig2() -> dict:
    om = json.loads((PROBES / "be_dianion_breakthrough" / "one_moment.json").read_text())
    he3_core = json.loads((PROBES / "he3_complete_proof" / "core_exterior.json").read_text())
    lean_margins = _read_lean_exact_margins()

    Z = np.arange(1, 11)
    symbols = ["H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne"]
    ref_nc = np.array([2, 2, 4, 4, 6, 7, 7, 9, 10, 10])
    dianion = Z + 1
    lieb = 2 * Z

    # Prior best rigorous bounds before this work:
    # H=2 (Lieb), He=2 & Li<=4 (SYT 2026), Be<=6 (prior zero-box),
    # B<=10 & C<=12 (Lieb), N<=13, O<=14, F<=16, Ne<=17 (prior s=2 cosine-SOS).
    # Hard-coded literature baselines: the s=2 cosine-SOS constants 5000/4327 and 2.87
    # and Nam's 1.22 Z + 3 Z^{1/3} have no runtime source in this repository.
    prior_s2_cos = np.array([int(math.floor((5000.0 / 4327.0) * z + 2.87 * (z ** (1.0 / 3.0)))) for z in Z])
    nam_bnd = np.array([int(math.floor(1.22 * z + 3.0 * (z ** (1.0 / 3.0)))) for z in Z])
    prior_best = np.array([2, 2, 4, 6, 10, 12, int(prior_s2_cos[6]), int(prior_s2_cos[7]),
                           int(prior_s2_cos[8]), int(prior_s2_cos[9])])

    # Formal bounds from this work:
    # Unconditional pure-kernel 3D bounds directly on RealHamiltonian.H Z N:
    #   He (Nc(2) = 2 exact), Li (Nc(3) = 4 exact),
    #   and all six second-period records B..Ne (8,9,10,11,12,14).
    # Both exact values are unconditional in the kernel (RealHe7Main / RealLi7Main);
    # no conditional spectral interface is used anywhere in this panel.
    uncond_Z = np.array([2, 3, 5, 6, 7, 8, 9, 10])
    uncond_bnd = np.array([2, 4, 8, 9, 10, 11, 12, 14])
    exact_Z = np.array([2, 3])
    exact_bnd = np.array([2, 4])
    sec_Z = np.array([5, 6, 7, 8, 9, 10])
    sec_bnd = np.array([8, 9, 10, 11, 12, 14])

    # Exact Lean-certified margins / coercivity directly from Lean 4 sources
    he3_coerc = float(lean_margins["he3_coerc"])     # 1/200 = 0.005 (dimless; 1-e 3D ang. uncond.)
    he3_scalar = float(lean_margins["he3_scalar"])   # 7161428250691/10^15 = 0.007161... Ha
                                                     # (uncond. 3-e coerc.; coefficient of ||v3 eta||^2)
    he4_uncond_margin = float(lean_margins["he4_uncond"])  # 1/50 = 0.020 Ha (uncond. 3D)
    he4_margin = float(lean_margins["he4"])          # 24/125 = 0.192 Ha (legacy cond.)
    li5_margin = float(lean_margins["li5"])          # 191/20000 = 0.00955 Ha (uncond. pure-kernel 3D on H 3 N)
    li6_margin = float(lean_margins["li6"])          # 16/25 = 0.640 Ha (uncond. 3D, tree-free)
    b9_margin = float(lean_margins["b9"])            # 1759/200 = 8.795 Ha
    c10_margin = float(lean_margins["c10"])          # 6467/1000 = 6.467 Ha
    n11_margin = float(lean_margins["n11"])          # 759/200 = 3.795 Ha
    o12_margin = float(lean_margins["o12"])          # 5079/2000 = 2.5395 Ha
    f13_margin = float(lean_margins["f13"])          # 0.009933517... Ha (uncond. 3D + Sturm)
    f13_refined = max(r["margin_lower_float"] for r in om["fluorine"]["refined"] if r["status"] == "passed")
    f14_margin = float(lean_margins["f14"])          # 8.370099... Ha
    ne15_margin = float(lean_margins["ne15"])        # 2993/500 = 5.986 Ha

    def _fmt_margin(q: Q, decimals: int = 3) -> str:
        s = _fmt_q_half_up(q, decimals)
        exact = (Q(s) == q)
        return rf"$+{s}$ Ha" if exact else rf"$\approx +{s}$ Ha"

    # (y-label, value, method_kind, is_conditional, right-side text)
    # The Li N=4 value 19/12500 = 0.00152 Ha is the hand-copied difference between the
    # audited pure-STO upper bound E(3,4) <= -374851/50000 of real_li_anion_upper and the
    # Hylleraas Temple lower bound E(3,3) >= -14991/2000 of real_li_three_lower
    # (RealLi7Lower.lean / RealLiAnionTrial.lean); it is an energy in Ha.
    margins = [
        (r"Li ($N\!=\!4$: $E(3{,}4)\!<\!E(3{,}3)$)", 19.0 / 12500.0, "bind", False,
         r"$+0.00152$ Ha ($\frac{19}{12500}$; uncond. exact)"),
        (r"He ($N\!=\!3$, 3-e$^-$ coerc., Ha)", he3_scalar, "coerc", False,
         r"uncond. $\frac{7161428250691}{10^{15}}$ Ha"),
        (r"He ($N\!=\!4$, uncond.)", he4_uncond_margin, "1m", False,
         rf"$+{he4_uncond_margin:.3f}$ Ha ($\frac{{1}}{{50}}$; uncond. 3D)"),
        (r"He ($N\!=\!4$, leg. cond.)", he4_margin, "1m", True,
         rf"$+{he4_margin:.3f}$ Ha ($\frac{{24}}{{125}}$; legacy cond.)"),
        (r"Li ($N\!=\!5$, uncond.)", li5_margin, "p2", False,
         rf"$+{li5_margin:.5f}$ Ha ($\frac{{191}}{{20000}}$; uncond. 3D)"),
        (r"Li ($N\!\geq\!6$, uncond.)", li6_margin, "0m", False,
         rf"$+{li6_margin:.3f}$ Ha ($\frac{{16}}{{25}}$; uncond. 3D)"),
        (r"B ($N\!\geq\!9$, uncond.)", b9_margin, "0m", False,
         _fmt_margin(lean_margins["b9"], 3)),
        (r"C ($N\!\geq\!10$, uncond.)", c10_margin, "0m", False,
         _fmt_margin(lean_margins["c10"], 3)),
        (r"N ($N\!\geq\!11$, uncond.)", n11_margin, "0m", False,
         _fmt_margin(lean_margins["n11"], 3)),
        (r"O ($N\!\geq\!12$, uncond.)", o12_margin, "0m", False,
         _fmt_margin(lean_margins["o12"], 3)),
        (r"F ($N\!=\!13$, uncond.)", f13_margin, "1m", False,
         rf"$\approx +{_fmt_q_half_up(lean_margins['f13'], 5)}$ Ha (uncond. 3D + Sturm)"),
        (r"F ($N\!\geq\!14$, uncond.)", f14_margin, "0m", False,
         _fmt_margin(lean_margins["f14"], 3)),
        (r"Ne ($N\!\geq\!15$, uncond.)", ne15_margin, "0m", False,
         _fmt_margin(lean_margins["ne15"], 3)),
    ]

    fig = plt.figure(figsize=(13.8, 5.85))
    gs = GridSpec(1, 2, figure=fig, width_ratios=[1.42, 1.16], wspace=0.38)

    # --- Panel (a): Periodic table bounds Z = 1..10 ---
    ax = fig.add_subplot(gs[0])
    style_axes(ax)

    # Shaded bound-state region below empirical / reference N_c(Z)
    ax.fill_between(Z, 0, ref_nc, color=PALETTE["soft_gray"], alpha=0.85, zorder=1)
    ax.plot(Z, ref_nc, color=PALETTE["charcoal"], lw=1.75, marker="o", ms=5.0, zorder=4,
            label=r"Empirical / reference $N_c(Z)$")

    # Dianion threshold Z+1
    ax.plot(Z, dianion, color=PALETTE["amber"], ls="-.", lw=1.4, zorder=3,
            label=r"Dianion threshold ($Z+1$)")

    # Lieb 1984 (2Z, dashed line)
    ax.plot(Z, lieb, color="#9AA5B4", ls="--", lw=1.35, marker="o", mfc="white", mec="#8D99AE", ms=4.2, zorder=2,
            label=r"Lieb (1984): $N_c(Z) \leq 2Z$")

    # Nam 2012 where strictly tighter than Lieb (Z = 8, 9, 10)
    nam_mask = Z >= 8
    ax.scatter(Z[nam_mask], nam_bnd[nam_mask], marker="s", s=36, facecolors="white",
               edgecolors=PALETTE["purple"], linewidths=1.15, zorder=4,
               label=r"Nam (2012): $\lfloor 1.22 Z + 3 Z^{1/3}\rfloor$")

    # Prior best rigorous bounds: SYT 2026 (He=2, Li<=4), Lieb (H=2, B<=10, C<=12),
    # prior s=2 cosine-SOS (N<=13, O<=14, F<=16, Ne<=17)
    prior_mask = Z != 4
    ax.scatter(Z[prior_mask], prior_best[prior_mask], marker="^", s=48, color=PALETTE["steel"], zorder=5,
               label=r"Prior best (SYT 2026 / Lieb / $s=2$ cos.-SOS)")

    # Prior zero-box baseline Be <= 6 (earlier analytical result, not formalized in Lean here)
    ax.scatter([4], [6], marker="D", s=58, color=PALETTE["teal"], edgecolors="white", linewidths=0.7, zorder=6,
               label=r"Prior zero-box baseline: Be ($\leq 6$, earlier)")

    # Downward improvement arrows from prior_best to this work's new second-period records (B..Ne)
    for zv, nv in zip(sec_Z, sec_bnd):
        pv = prior_best[zv - 1]
        ax.annotate(
            "", xy=(zv, nv + 0.38), xytext=(zv, pv - 0.30),
            arrowprops=dict(arrowstyle="-|>", color=PALETTE["crimson"], lw=1.18, alpha=0.78),
            zorder=5,
        )

    # Unconditional pure-kernel 3D bounds directly on RealHamiltonian.H Z N
    # (He exact 2, Li exact 4, B..Ne upper bounds)
    ax.scatter(uncond_Z, uncond_bnd, marker="*", s=195, color=PALETTE["crimson"],
               edgecolors="white", linewidths=0.65, zorder=7,
               label=r"Uncond. pure-kernel 3D ($\mathrm{H}\;Z\;N$): exact He, Li; B–Ne")

    # Ring emphasising that He N_c(2)=2 and Li N_c(3)=4 are kernel-exact, not conditional
    ax.scatter(exact_Z, exact_bnd, marker="o", s=210, facecolors="none",
               edgecolors=PALETTE["crimson"], linewidths=1.5, zorder=7,
               label=r"Exact in kernel: $N_c(2)\!=\!2$, $N_c(3)\!=\!4$")

    # Direct numeric labels for unconditional pure-kernel bounds
    for zv, nv in zip(sec_Z, sec_bnd):
        ax.text(zv - 0.28, nv - 0.05, rf"$\mathbf{{\leq {nv}}}$", fontsize=8.2,
                color=PALETTE["crimson"], ha="right", va="center", zorder=8)
    ax.text(2.16, 2.42, r"$\mathbf{=\,2}$", fontsize=8.0,
            color=PALETTE["crimson"], ha="left", va="center", zorder=8)
    ax.text(2.82, 4.42, r"$\mathbf{=\,4}$", fontsize=8.0,
            color=PALETTE["crimson"], ha="right", va="center", zorder=8)

    # Callout for He: unconditional pure-kernel 3D N_c(2) = 2 directly on RealHamiltonian.H 2 N
    ax.annotate(
        r"$\mathbf{He:\; Uncond.\; pure\text{-}kernel\; 3D\; N_c(2)\!=\!2\; (\mathrm{H}\;2\;N)}$" + "\n"
        + r"$\bullet$ Threshold exclusion $E(2,N)\!=\!E(2,N\!-\!1)$, $\neg$HasEigenLeThreshold ($N\!\geq\!3$)" + "\n"
        + r"$\bullet$ Floor $-\frac{35}{16}$, gap $\geq\frac{5}{7}$; coercivity $\frac{43}{5000}$ ($\frac{7161428250691}{10^{15}}$)" + "\n"
        + r"$\bullet$ 22-term Temple $\geq -2.903738$ Ha; $N\!=\!4$ margin $+\frac{1}{50}$ Ha (RealHe4Main)",
        xy=(2.0, 2.0), xytext=(0.56, 9.95),
        fontsize=6.05, color="#095857",
        bbox=dict(boxstyle="round,pad=0.22", fc="#F2FAFA", ec=PALETTE["teal"], lw=0.95, alpha=0.97),
        arrowprops=dict(arrowstyle="->", color=PALETTE["teal"], lw=1.15, connectionstyle="arc3,rad=0.17"),
        zorder=9,
    )

    # Callout for Li: 100% UNCONDITIONAL pure-kernel 3D N_c(3) = 4 directly on RealHamiltonian.H 3 N
    ax.annotate(
        r"$\mathbf{Li:\; Uncond.\; pure\text{-}kernel\; 3D\; N_c(3)\!=\!4\; (\mathrm{H}\;3\;N)}$" + "\n"
        + r"$\bullet$ Pure-STO $\mathrm{Li}^-$ trial $\leq -\frac{374851}{50000}$ Ha $+$ 2 ext. gaps" + "\n"
        + r"$\bullet$ 16,088 leaves / 32 shards $+$ 109-seg. Riccati; occ. margin $+\frac{191}{20000}$ Ha" + "\n"
        + r"$\bullet$ Temple $E(3{,}3)\!\geq\!-\frac{14991}{2000}$ Ha; $E(3{,}4)\!<\!E(3{,}3)$, margin $+\frac{19}{12500}$ Ha",
        xy=(3.0, 4.0), xytext=(4.35, 0.95),
        fontsize=6.05, color=PALETTE["crimson"],
        bbox=dict(boxstyle="round,pad=0.24", fc="#FFF7F8", ec=PALETTE["crimson"], lw=0.95, alpha=0.97),
        arrowprops=dict(arrowstyle="->", color=PALETTE["crimson"], lw=1.15, connectionstyle="arc3,rad=-0.16"),
        zorder=9,
    )

    # Callout for Fluorine unconditional single-moment record
    ax.annotate(
        r"$\mathrm{F}$: $\leq 12$ (uncond. 3D" + "\n" + r"1-mom. $+$ Sturm ext.)",
        xy=(9.0, 12.0), xytext=(6.35, 18.25),
        fontsize=7.25, color=PALETTE["navy"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.23", fc="#F3F6FA", ec=PALETTE["navy"], lw=0.8, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=PALETTE["navy"], lw=0.95, connectionstyle="arc3,rad=-0.15"),
        zorder=8,
    )

    # Label prior zero-box baseline Be <= 6
    ax.text(4.18, 6.22, r"Be $\leq 6$", fontsize=7.65, color=PALETTE["teal"], fontweight="bold", ha="left", va="bottom")

    ax.set_xticks(Z)
    ax.set_xticklabels([f"{z}\n({sym})" for z, sym in zip(Z, symbols)])
    ax.set_xlim(0.5, 10.65)
    ax.set_ylim(0.5, 21.4)
    ax.set_yticks(range(2, 22, 2))
    ax.set_xlabel(r"Nuclear charge $Z$ (element)")
    ax.set_ylabel(r"Maximal bound electron count $N$")
    ax.set_title(r"(a) Light-Atom Bounds ($Z = 1, \dots, 10$; unconditional 3D kernel)", loc="left", pad=8)
    ax.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="#D0D7DE",
              framealpha=0.96, fontsize=6.05, borderpad=0.34, labelspacing=0.24)

    # --- Panel (b): Exact Lean-certified positive margins & coercivity ---
    ax2 = fig.add_subplot(gs[1])
    style_axes(ax2)

    y_pos = np.arange(len(margins))[::-1]
    labels = [m[0] for m in margins]
    vals = [m[1] for m in margins]
    kinds = [m[2] for m in margins]
    is_conds = [m[3] for m in margins]
    val_txts = [m[4] for m in margins]

    kind_color = {
        "coerc": PALETTE["teal"],
        "bind": PALETTE["amber"],
        "p2": PALETTE["purple"],
        "1m": PALETTE["crimson"],
        "0m": PALETTE["navy"],
    }

    for yp, val, kind, is_cond in zip(y_pos, vals, kinds, is_conds):
        col = kind_color[kind]
        if is_cond:
            ax2.barh(
                yp, val, height=0.62, facecolor=col, alpha=0.52,
                edgecolor=col, linewidth=0.9, hatch="////", zorder=4,
            )
        else:
            ax2.barh(
                yp, val, height=0.62, facecolor=col, edgecolor="white",
                linewidth=0.6, zorder=4,
            )

    ax2.set_xscale("log")
    ax2.set_xlim(0.0008, 950.0)
    ax2.set_ylim(-0.7, len(margins) + 2.35)
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=7.8)
    ax2.set_xticks([0.001, 0.005, 0.02, 0.1, 0.5, 2.0, 10.0, 50.0])
    ax2.set_xticklabels(["0.001", "0.005", "0.02", "0.1", "0.5", "2", "10", "50"])
    ax2.xaxis.set_minor_locator(mticker.NullLocator())

    for yp, val, kind, txt in zip(y_pos, vals, kinds, val_txts):
        col = kind_color[kind]
        ax2.text(val * 1.18, yp, txt, va="center", ha="left", fontsize=7.05, fontweight="bold", color=col)

    handles = [
        Patch(facecolor=PALETTE["amber"], label=r"Exact binding margin (Ha)"),
        Patch(facecolor=PALETTE["teal"], label=r"3-e$^-$ scalar coercivity (Ha)"),
        Patch(facecolor=PALETTE["purple"], label=r"3D $P_2$-Gram + Barta (Ha)"),
        Patch(facecolor=PALETTE["crimson"], label=r"1-moment empty-core (Ha)"),
        Patch(facecolor=PALETTE["navy"], label=r"0-moment zero-box (Ha)"),
        Patch(facecolor="#4A5568", edgecolor="white", label=r"Solid: uncond. 3D ($\mathrm{H}\;Z\;N$)"),
        Patch(facecolor="#CBD2DC", edgecolor="#4A5568", hatch="////", label=r"Hatched: cond. typed int."),
    ]
    ax2.legend(handles=handles, loc="upper center", ncol=2, bbox_to_anchor=(0.50, 0.998),
               frameon=True, facecolor="white", edgecolor="#D0D7DE", framealpha=0.96,
               fontsize=6.55, borderpad=0.28, labelspacing=0.22, columnspacing=0.80, handlelength=1.25)
    ax2.set_xlabel(r"Lean-certified margin / coercivity (Ha, log scale)")
    ax2.set_title(r"(b) Lean-Certified Margins (Uncond. 3D & Cond.)", loc="left", pad=8)

    info = save_figure(fig, "fig2_light_atoms_records")
    info["lean_margins"] = {k: {"exact": str(v), "float": float(v)} for k, v in lean_margins.items()}
    info["f13_refined_sturm_float"] = f13_refined
    return info


# ===========================================================================
# FIGURE 3: Helium Dianion Certificate (Screen + Riccati + 1,013 Leaves)
# ===========================================================================
def replay_he4_leaves():
    """Exact pure-Python rational replay of probes/he_li_dianion/he4_geometry.json."""
    geo_path = PROBES / "he_li_dianion" / "he4_geometry.json"
    rr_path = PROBES / "he_li_dianion" / "run_results.json"
    geo = json.loads(geo_path.read_text())
    rr = json.loads(rr_path.read_text())["he4"]

    BETA = Q(rr["beta"])
    B = Q(rr["b"][0])
    D = Q(rr["d"][0])
    RATE = Q(rr["rates"][0])
    TARGET = Q(geo["target"])
    KN = tuple(Q(x) for x in rr["knots"])
    FIELD = tuple(Q(x) for x in rr["screen"])
    PAIRS = tuple(combinations(range(4), 2))
    MAX_R = Q(400)
    PRECISION = 10**7
    OUTER_C = Q(15, 13)

    def screen(r: Q) -> Q:
        k = bisect_right(KN, r) - 1
        if k == len(KN) - 1:
            return FIELD[-1]
        return FIELD[k] + (FIELD[k + 1] - FIELD[k]) * (r - KN[k]) / (KN[k + 1] - KN[k])

    def moment_tangent(x: Q):
        if x < B:
            return -x / (2 * D * B), -1 / (2 * D * B)
        return (x - B) ** 2 - 1 / (2 * D), 2 * (x - B)

    def cube_bracket(q: Q):
        target = q.numerator * (PRECISION ** 3) // q.denominator
        high = 1 << ((target.bit_length() + 2) // 3)
        low = 0
        while high - low > 1:
            mid = (high + low) // 2
            if mid ** 3 <= target:
                low = mid
            else:
                high = mid
        if high ** 3 <= target:
            low = high
        return Q(low, PRECISION), Q(low + 1, PRECISION)

    def tangent_triangle(a: Q, b: Q):
        total = a + b
        numerator = a * a + b * b
        y = numerator / total
        denom = numerator / (total ** 2)
        return y, 2 * a / total - denom, 2 * b / total - denom

    def normalize(box):
        lo, hi = map(list, zip(*box))
        for i in range(1, 4):
            if lo[i - 1] > lo[i]:
                lo[i] = lo[i - 1]
        for i in range(2, -1, -1):
            if hi[i + 1] < hi[i]:
                hi[i] = hi[i + 1]
        return tuple(zip(lo, hi))

    def split(box, axis: int):
        low, high = box[axis]
        mid = (low + high) / 2
        return (
            normalize(box[:axis] + ((low, mid),) + box[axis + 1:]),
            normalize(box[:axis] + ((mid, high),) + box[axis + 1:]),
        )

    def gram(factors):
        p2 = PRECISION * PRECISION
        return tuple(
            tuple(sum(Q(v[i] * v[j], p2) for v in factors) for j in range(4))
            for i in range(4)
        )

    def pos_support(box, K=None, subset=(), outer=False) -> Q:
        lo, hi = zip(*box)
        mid = tuple((a + b) / 2 for a, b in box)
        dmom, slope = moment_tangent(mid[0])
        const = RATE * (dmom - slope * mid[0])
        line = [Q(-2)] * 4
        line[0] += RATE * slope
        quad = [Q(0)] * 4
        if outer:
            for i in range(1, 4):
                line[i] += OUTER_C

        for i, j in PAIRS:
            a, b = mid[i], mid[j]
            if i in subset and j in subset:
                coef = cube_bracket(K[i][j])[0]
                p, q = cube_bracket(BETA + a * a + b * b)
                scale = 2 * coef / q
                dx, dy = scale * a, scale * b
                const += Q(3, 2) * coef * p * p - dx * a - dy * b
                const -= 2 * coef * (1 / p - 1 / q) * (a * (a - lo[i]) + b * (b - lo[j]))
            else:
                if outer and i > 0:
                    total = hi[i] + hi[j]
                    y = 2 * BETA / total - BETA * (a + b) / (total ** 2)
                    dx = dy = -BETA / (total ** 2)
                else:
                    y, dx, dy = tangent_triangle(a, b)
                    total = hi[i] + hi[j]
                    y += 2 * BETA / total - BETA * (a + b) / (total ** 2)
                    dx -= BETA / (total ** 2)
                    dy -= BETA / (total ** 2)
                const += y - dx * a - dy * b
            line[i] += dx
            line[j] += dy

        for i in subset:
            quad[i] = -sum(K[i][j] for j in subset) / 2
        for i in range(4):
            interior = KN[bisect_right(KN, lo[i]):bisect_right(KN, hi[i])]
            const += min(line[i] * r + quad[i] * r * r - screen(r) for r in (lo[i], hi[i], *interior))
        return const

    depths, slacks, modes = [], [], []
    root = ((Q(0), MAX_R),) * 4
    for path, source, factors in geo["records"]:
        box = root
        for ch in path:
            code = int(ch)
            box = split(box, code // 2)[code % 2]
        if source == "outer":
            val = pos_support(box, outer=True)
            mode = "outer"
        elif source == "triangle":
            val = pos_support(box)
            mode = "triangle"
        else:
            subset = tuple(source)
            val = pos_support(box, gram(factors), subset)
            mode = "psd4" if len(subset) == 4 else "psd3"
        depths.append(len(path))
        slacks.append(float(val - TARGET))
        modes.append(mode)

    assert len(depths) == geo["leaves"] == 1013
    assert abs(min(slacks) - geo["smallest_slack"]) < 1e-12
    return geo, rr, np.array(depths), np.array(slacks), modes


def generate_fig3() -> dict:
    geo, rr, depths, slacks, modes = replay_he4_leaves()

    knots = np.array([qf(x) for x in rr["knots"]])
    screen_vals = np.array([qf(x) for x in rr["screen"]])
    b_core = qf(rr["b"][0])         # 1.85
    U0 = qf(rr["U"])                # -2.903
    margin = qf(rr["exact_margin"]) # 24/125 = 0.192
    tail_bound = qf(geo["tail_bound"])  # 1223/39 = 31.35897...

    # Enclosures: (ell, node_idx, tau_lower, tau_upper)
    enc = [(e[0], e[1], qf(e[2]), qf(e[3])) for e in rr["radial_eigenvalue_enclosures"]]
    tau_1s_lo, tau_1s_hi = enc[0][2], enc[0][3]
    tau_2s_lo, tau_2s_hi = enc[1][2], enc[1][3]
    tau_1p_lo, tau_1p_hi = enc[2][2], enc[2][3]

    r_grid = np.linspace(0.20, 6.4, 800)
    g_grid = np.interp(r_grid, knots, screen_vals)
    # Weighted radial effective potential in tau units:
    # V_eff,l^wt(r) = -8/r - r^2/(2(4+r^2)) + g(r) + l(l+1)(4+r^2)/(2 r^2)
    v_eff_0 = -8.0 / r_grid - (r_grid ** 2) / (2.0 * (4.0 + r_grid ** 2)) + g_grid
    v_eff_1 = v_eff_0 + (4.0 + r_grid ** 2) / (r_grid ** 2)

    fig = plt.figure(figsize=(12.4, 5.2))
    outer = GridSpec(1, 2, figure=fig, width_ratios=[1.05, 1.05], wspace=0.27)

    # --- Panel (a): 13-knot radial screen g(r), effective potentials, Riccati enclosures ---
    ax_a = fig.add_subplot(outer[0])
    style_axes(ax_a)

    # Plot 13-knot piecewise linear screen g(r)
    r_screen = np.concatenate([knots, [6.4]])
    y_screen = np.concatenate([screen_vals, [screen_vals[-1]]])
    ax_a.plot(r_screen, y_screen, color=PALETTE["navy"], lw=2.0, zorder=5,
              label=r"13-knot piecewise-linear screen $g(r)$")
    ax_a.scatter(knots, screen_vals, color=PALETTE["navy"], s=28, edgecolors="white", linewidths=0.55, zorder=6)

    # Plot effective potentials V_eff(r) for ell=0 and ell=1
    ax_a.plot(r_grid, v_eff_0, color=PALETTE["teal"], lw=1.8, ls="-", zorder=4,
              label=r"$V_{\mathrm{eff},\ell=0}^{\mathrm{wt}}(r) = -\frac{8}{r} - \frac{r^2}{2(4+r^2)} + g(r)$")
    ax_a.plot(r_grid, v_eff_1, color=PALETTE["purple"], lw=1.7, ls="--", zorder=4,
              label=r"$V_{\mathrm{eff},\ell=1}^{\mathrm{wt}}(r) = V_{\mathrm{eff},0}^{\mathrm{wt}}(r) + \frac{4+r^2}{r^2}$")

    # Empty-core radius b = 1.85 marker (positioned cleanly below legend)
    ax_a.axvline(b_core, color=PALETTE["amber"], ls=":", lw=1.25, zorder=2)
    ax_a.text(b_core + 0.08, -2.55, r"Empty-core $b = \frac{37}{20} = 1.85$",
              fontsize=7.7, color="#8A5200", fontweight="bold", ha="left", va="top",
              bbox=dict(boxstyle="round,pad=0.16", fc="white", ec="none", alpha=0.85))

    # Certified Riccati eigenvalue enclosures as shaded horizontal bands inside the wells
    # 1s: [-10.50, -10.41)
    ax_a.axhspan(tau_1s_lo, tau_1s_hi, xmin=0.08, xmax=0.68, color=PALETTE["crimson"], alpha=0.28, zorder=3)
    ax_a.plot([0.5, 4.35], [tau_1s_lo, tau_1s_lo], color=PALETTE["crimson"], lw=1.4, zorder=5)
    ax_a.text(4.45, 0.5 * (tau_1s_lo + tau_1s_hi),
              r"$1s \in [-10.50, -10.41)$", fontsize=7.9, color=PALETTE["crimson"],
              fontweight="bold", va="center", ha="left")

    # 2s: [-7.71, -7.68)
    ax_a.axhspan(tau_2s_lo, tau_2s_hi, xmin=0.14, xmax=0.64, color=PALETTE["teal"], alpha=0.35, zorder=3)
    ax_a.plot([0.9, 4.10], [tau_2s_lo, tau_2s_lo], color=PALETTE["teal"], lw=1.4, zorder=5)
    ax_a.text(4.20, tau_2s_lo - 0.14,
              r"$2s \in [-7.71, -7.68)$", fontsize=7.9, color=PALETTE["teal"],
              fontweight="bold", va="top", ha="left")

    # 1p: [-6.90, -6.80)
    ax_a.axhspan(tau_1p_lo, tau_1p_hi, xmin=0.22, xmax=0.61, color=PALETTE["purple"], alpha=0.30, zorder=3)
    ax_a.plot([1.4, 3.92], [tau_1p_lo, tau_1p_lo], color=PALETTE["purple"], lw=1.4, zorder=5)
    ax_a.text(4.02, -6.97,
              r"$1p \in [-6.90, -6.80)$", fontsize=7.9, color=PALETTE["purple"],
              fontweight="bold", va="center", ha="left",
              bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.82), zorder=7)

    # Flat tail annotation for g(r) — clean pointer far from 1p label
    ax_a.annotate(
        r"Flat tail: $g(r) = -\frac{133}{20} = -6.65$ ($r \geq 5.5$)",
        xy=(5.85, -6.65), xytext=(4.45, -4.65),
        fontsize=7.55, color=PALETTE["navy"], ha="center",
        arrowprops=dict(arrowstyle="->", color=PALETTE["navy"], lw=0.85, connectionstyle="arc3,rad=-0.12"),
        zorder=7,
    )

    # Pauli occupation budget callout box
    budget_txt = (
        r"$\mathbf{Pauli\ Occupation\ Budget\ (\beta\!=\!4,\; Z\!=\!2)}$" + "\n"
        + r"$2\tau_{1s} + 2\tau_{2s} + G = 2(-10.50) + 2(-7.71) + 25 = -11.420$" + "\n"
        + r"$4 U_0 = 4(-2.903) = -11.612 \;\Rightarrow\; \mathbf{margin = +\frac{24}{125} = +0.192\ Ha}$"
    )
    ax_a.text(
        0.50, 0.04, budget_txt, transform=ax_a.transAxes,
        fontsize=7.45, color=PALETTE["charcoal"], ha="center", va="bottom",
        bbox=dict(boxstyle="round,pad=0.36", fc="#F7F9FC", ec=PALETTE["navy"], lw=0.85, alpha=0.96),
        zorder=9,
    )

    ax_a.set_xlim(0.0, 6.45)
    ax_a.set_ylim(-13.4, 0.65)
    ax_a.set_xlabel(r"Radial coordinate $r$ (Bohr)")
    ax_a.set_ylabel(r"Weighted radial energy / screen $\tau,\; g(r)$ (Ha)")
    ax_a.set_title(r"(a) $\mathrm{He}^{2-}$ Radial Screen $g(r)$, Effective Potentials & Riccati Levels",
                   loc="left", pad=8)
    ax_a.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#D0D7DE",
                framealpha=0.95, fontsize=7.5, borderpad=0.4)

    # --- Panel (b): 1,013 Certified 4-Radius Leaves (Depth & Slack Distributions) ---
    right_gs = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[1], height_ratios=[1.05, 1.0], hspace=0.38)
    ax_b1 = fig.add_subplot(right_gs[0])
    ax_b2 = fig.add_subplot(right_gs[1])
    style_axes(ax_b1)
    style_axes(ax_b2)

    # Top: Stacked bar histogram of leaf count vs tree depth 0..41 by certificate mode
    mode_order = [
        ("psd4", "PSD 4-body (674)", PALETTE["navy"]),
        ("outer", "Outer 3-body (194)", PALETTE["teal"]),
        ("triangle", "Triangle (111)", PALETTE["amber"]),
        ("psd3", "PSD 3-body (34)", PALETTE["purple"]),
    ]
    depth_bins = np.arange(0, 43)
    bottom = np.zeros(len(depth_bins) - 1)
    for m_key, m_label, m_col in mode_order:
        sel = depths[[m == m_key for m in modes]]
        counts, _ = np.histogram(sel, bins=depth_bins)
        ax_b1.bar(depth_bins[:-1], counts, width=0.82, bottom=bottom, color=m_col,
                  edgecolor="white", linewidth=0.35, label=m_label, zorder=4)
        bottom += counts

    ax_b1.set_xlim(-0.5, 42.5)
    ax_b1.set_ylim(0, max(bottom) * 1.32)
    ax_b1.set_xlabel(r"4-radius subdivision tree depth (0–41)")
    ax_b1.set_ylabel(r"Certified leaves")
    ax_b1.set_title(r"(b) 1,013 Certified 4-Radius Leaves (Depth & Slack)", loc="left", pad=8)
    ax_b1.legend(loc="upper left", ncol=2, frameon=True, facecolor="white", edgecolor="#D0D7DE",
                 framealpha=0.95, fontsize=7.3, handlelength=1.2, columnspacing=0.9, borderpad=0.35)

    # Analytical tail cutoff annotation relocated into open left-mid valley (0-pixel overlap with depth-39 bar & legend)
    ax_b1.text(
        0.022, 0.61,
        r"$r_{\max} > 400$: analytic 3-body $\frac{2}{\sqrt{3}}$" + "\n"
        + rf"tail bound $= \frac{{1223}}{{39}} \approx {tail_bound:.2f} \geq 25$",
        transform=ax_b1.transAxes, fontsize=7.3, color="#8A5200", fontweight="bold",
        ha="left", va="top",
        bbox=dict(boxstyle="round,pad=0.24", fc="#FFFDF5", ec=PALETTE["amber"], lw=0.75, alpha=0.95),
        zorder=7,
    )

    # Bottom: Log-spaced distribution of leaf lower-bound slacks G_leaf - 25 > 0
    log_slacks = np.log10(slacks)
    s_bins = np.linspace(-3.0, 4.1, 36)
    s_bottom = np.zeros(len(s_bins) - 1)
    for m_key, _, m_col in mode_order:
        sel = log_slacks[[m == m_key for m in modes]]
        cnt, _ = np.histogram(sel, bins=s_bins)
        ax_b2.bar(s_bins[:-1], cnt, width=np.diff(s_bins), align="edge", bottom=s_bottom,
                  color=m_col, edgecolor="white", linewidth=0.3, zorder=4)
        s_bottom += cnt

    min_slack = float(np.min(slacks))
    min_log = math.log10(min_slack)
    ax_b2.axvline(min_log, color=PALETTE["crimson"], ls="--", lw=1.45, zorder=6)
    ax_b2.axvspan(-3.2, min_log, color=PALETTE["soft_red"], alpha=0.35, zorder=1)
    ax_b2.annotate(
        rf"Min slack $\approx +{min_slack:.5f} > 0$" + "\n(all 1,013 leaves strictly pass)",
        xy=(min_log, max(s_bottom) * 0.96),
        xytext=(min_log + 0.55, max(s_bottom) * 1.07),
        fontsize=7.65, color=PALETTE["crimson"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.24", fc="#FFF7F8", ec=PALETTE["crimson"], lw=0.8, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=PALETTE["crimson"], lw=1.0),
        zorder=7,
    )

    ax_b2.set_xlim(-3.2, 4.15)
    ax_b2.set_ylim(0, max(s_bottom) * 1.38)
    ax_b2.set_xticks([-3, -2, -1, 0, 1, 2, 3, 4])
    ax_b2.set_xticklabels([r"$10^{-3}$", r"$10^{-2}$", r"$10^{-1}$", r"$10^{0}$",
                           r"$10^{1}$", r"$10^{2}$", r"$10^{3}$", r"$10^{4}$"])
    ax_b2.set_xlabel(r"Leaf lower-bound slack $\Delta = G_{\mathrm{leaf}} - 25$ (log scale)")
    ax_b2.set_ylabel(r"Leaf count")

    return save_figure(fig, "fig3_helium_dianion_certificate")


# ===========================================================================
# FIGURE 4: Be^{2-} Obstruction, Dual-Certified 2-RDM & Jastrow-Feshbach Anatomy
# ===========================================================================
def generate_fig4() -> dict:
    fb = PROBES / "newtool_feshbach_be2m"
    be_dir = PROBES / "be_dianion_breakthrough"
    j2 = PROBES / "be2m_jastrow_2rdm"
    s3_bf_dir = PROBES / "stage3_be2m_screened_bf"
    s3_rat_dir = PROBES / "stage3_ne14_and_be2m_opt"

    verdict = json.loads((j2 / "verdict.json").read_text())
    lifting = json.loads((j2 / "lifting.json").read_text())
    schur_core = json.loads((j2 / "schur_core_bounds.json").read_text())
    j_fin = json.loads((j2 / "jastrow_finite_comparison.json").read_text())
    core_gap = json.loads((fb / "core_gap.json").read_text())
    pair_ims = json.loads((fb / "pair_ims.json").read_text())
    be_res = json.loads((be_dir / "be_results.json").read_text())
    s3_bf = json.loads((s3_bf_dir / "results.json").read_text())
    s3_rat = json.loads((s3_rat_dir / "be2m_rational.json").read_text())

    R_vals = np.array([12, 16, 20, 25])
    E_Be_ref = qf(verdict["threshold_reference"])  # -3666839/250000 = -14.667356 Ha
    max_width_ha = qf(verdict["max_finite_energy_interval_width_Ha"])  # < 6.34e-8 Ha

    # Be^{2-} screened-base ball-smearing (V_res >= 0) & exact rational Sturm M_L=5 (3s+2p) cap (R=12, tested Plummer bg.)
    s3_screened_base = float(s3_bf["energy_bounds"]["screened_base_certified"]["Ha"])   # -17.689268 Ha
    s3_screened_bf = float(s3_bf["energy_bounds"]["screened_BF_certified"]["Ha"])       # -17.675708 Ha
    s3_bf_gain_over_ceil = float(
        s3_bf["deltas_Ha"]["screened_BF_certified"]["stage2_bare_core_BF_ceiling"]
    )  # +0.246514 Ha over -17.922222 Ha
    # Use the SAME tested Plummer background (a=8/5, q=5547/1000, b=1671/1000) as screened base & rank-210 BF
    s3_tested_row = next(r for r in s3_rat["rows"] if r["label"] == "prior_plummer")
    s3_ml5_cap = float(s3_tested_row["direct_BF_upper"]["full_sp"]["Ha"])               # -17.402749 Ha
    s3_ml5_gap_below_be = E_Be_ref - s3_ml5_cap                                         # +2.735393 Ha

    def extract_verdict(so: int, n_val: int, level: str):
        out = []
        for R in R_vals:
            for row in verdict["finite_basis_rows"]:
                if row["spin_orbitals"] == so and row["R"] == R and row["N"] == n_val:
                    out.append(qf(row["energy_Ha"][level]["exact"][0]))
                    break
        return np.array(out)

    def extract_tightening_mha(so: int, n_val: int, step: str):
        out = []
        for R in R_vals:
            for row in verdict["finite_basis_rows"]:
                if row["spin_orbitals"] == so and row["R"] == R and row["N"] == n_val:
                    lo = qf(row["tightening_Ha"][step]["exact"][0])
                    hi = qf(row["tightening_Ha"][step]["exact"][1])
                    out.append(500.0 * (lo + hi))  # mHa midpoint (width < 1e-4 mHa)
                    break
        return np.array(out)

    pqgt1t2_20 = extract_verdict(20, 6, "PQGT1T2")
    pqgt1t2_12 = extract_verdict(12, 6, "PQGT1T2")
    t1_mha_20 = extract_tightening_mha(20, 6, "PQG_to_PQGT1")
    t2_mha_20 = extract_tightening_mha(20, 6, "PQGT1_to_PQGT1T2")

    qhq_n6 = np.array([
        next(float(r["lower_float"]) for r in core_gap if r["R"] == R and r["N"] == 6)
        for R in R_vals
    ])
    jas_gap = np.array([
        next(qf(r["cusp_correlated_Q_gap_lower"]) for r in schur_core["radii"] if r["R"] == R)
        for R in R_vals
    ])
    jas_qhq = E_Be_ref + jas_gap
    cont_n6 = np.array([
        next(qf(r["certified_energy_lower"]) for r in schur_core["radii"] if r["R"] == R)
        for R in R_vals
    ])
    bf_lower = np.array([
        next(float(r["lower_Ha"]) for r in lifting["rows"] if r["R"] == R and r["N"] == 6)
        for R in R_vals
    ])
    bf_ceil = np.array([
        next(qf(r["parameter_independent_model_ceiling"]) for r in lifting["rows"] if r["R"] == R and r["N"] == 6)
        for R in R_vals
    ])

    # Exact Schur vs Cauchy-Schwarz finite diagnostic & core correlation tax
    schur_dir = float(j_fin["finite_schur_directional"])          # 0.079098 Ha
    cs_dir = float(j_fin["finite_CS_directional"])                # 0.112650 Ha
    cs_ratio = float(j_fin["finite_CS_to_Schur"])                 # 1.424188x
    fci20_r25 = float(j_fin["finite_ground_energy"])              # -14.535193 Ha
    fci_gap_mha = 1000.0 * (fci20_r25 - pqgt1t2_20[-1])           # ~0.120 mHa
    sz_norm_r25 = next(qf(r["transported_Sz_norm_upper"]) for r in schur_core["radii"] if r["R"] == 25)

    be2p_indep = float(pair_ims["pair"][0]["lower_float"])        # -16.0
    be2p_temple = float(pair_ims["pair"][-1]["lower_float"])      # -13.748866
    be2p_exact = -13.655566
    recovery_pct = 100.0 * (be2p_temple - be2p_indep) / (be2p_exact - be2p_indep)

    # Equal-shell asymptotic slopes c_k (k=0..5) and IMS status
    asym = [row for row in be_res["asymptotics"] if row["k"] <= 5]
    k_vals = np.array([row["k"] for row in asym])
    c_vals = np.array([float(row["coefficient"]) for row in asym])
    k3_weighted = next(r["normalized_lower"] for r in be_res["combined_sectors"] if r["k"] == 3)
    k3_unweighted = next(
        r["lower"] for r in be_res["phase0_comparison"]
        if r["k"] == 3 and r["r1"] == "24" and r["outer_pairs_included"]
    )
    ims_pos_r25 = verdict["R25_IMS_existing_certificate"]["positive_inside_counts"]
    ims_unres_r25 = verdict["R25_IMS_existing_certificate"]["unresolved_inside_counts"]

    fig = plt.figure(figsize=(13.5, 6.45))
    outer = GridSpec(1, 2, figure=fig, width_ratios=[1.20, 1.0], wspace=0.27)

    # --- Panel (a): Dirichlet ball R in {12, 16, 20, 25} full energy landscape ---
    ax_a = fig.add_subplot(outer[0])
    style_axes(ax_a)

    # Positive spectral gap shading from Be up to QHQ
    ax_a.fill_between(R_vals, E_Be_ref, qhq_n6, color=PALETTE["soft_teal"], alpha=0.45, zorder=1)
    ax_a.axhline(E_Be_ref, color=PALETTE["amber"], ls="--", lw=1.6, zorder=4,
                 label=rf"Neutral Be threshold (${E_Be_ref:.4f}\ \mathrm{{Ha}}$)")

    # Continuum non-double-1s QHQ
    ax_a.plot(R_vals, qhq_n6, color=PALETTE["teal"], lw=2.25, marker="o", ms=5.8,
              markeredgecolor="white", markeredgewidth=0.6, zorder=6,
              label=r"Continuum Feshbach $QHQ$ ($+0.889\ \mathrm{Ha}$)")

    # Jastrow-correlated complement Q_Jas H Q_Jas
    ax_a.plot(R_vals, jas_qhq, color="#1F9D8B", lw=1.75, ls="-.", marker="^", ms=5.2,
              markeredgecolor="white", markeredgewidth=0.5, zorder=6,
              label=r"Jastrow-corr. complement ($+0.341\ \mathrm{Ha}$)")

    # 12-orb and 20-orb dual-certified PQGT1T2
    ax_a.plot(R_vals, pqgt1t2_12, color="#4A7BB7", lw=1.5, ls=":", marker="s", ms=4.5, zorder=5,
              label=r"12-orb. dual-cert. PQGT1T2 ($N\!=\!6$)")
    ax_a.plot(R_vals, pqgt1t2_20, color=PALETTE["navy"], lw=2.0, marker="D", ms=5.0,
              markeredgecolor="white", markeredgewidth=0.5, zorder=6,
              label=r"20-orb. dual-cert. PQGT1T2 ($-14.5353\ \mathrm{Ha}$)")

    # Continuum unrestricted 6-e- lower bound
    ax_a.plot(R_vals, cont_n6, color="#9B3B5A", lw=1.45, ls=":", marker="x", ms=5.2, zorder=5,
              label=r"Continuum unrestricted 6-e$^-$ ($-17.553\ \mathrm{Ha}$)")

    # Bare-core Bazley-Fox structural ceiling (-1613/90 ~ -17.922 Ha) and bound (-18.564 Ha)
    ax_a.plot(R_vals, bf_ceil, color="#9C640C", lw=1.55, ls="-.", marker="v", ms=4.8, zorder=5,
              label=r"Bare-core ceiling ($-\frac{1613}{90} \approx -17.922$)")
    ax_a.plot(R_vals, bf_lower, color=PALETTE["crimson"], lw=1.9, ls="--", marker="X", ms=5.5, zorder=6,
              label=r"Bare-core BF bound ($-18.564\ \mathrm{Ha}$)")

    # Reference line at bare-core ceiling (-17.922 Ha) so the R=12 screened-base improvement is visually clear
    ax_a.axhline(bf_ceil[-1], color="#9C640C", ls=":", lw=0.95, alpha=0.55, zorder=2)

    # R=12: Screened-base (V_res >= 0) rank-210 Bazley-Fox & exact Sturm M_L=5 (3s+2p) cap on tested Plummer bg.
    ax_a.scatter([12.0], [s3_screened_bf], marker="*", s=205, color=PALETTE["purple"],
                 edgecolors="white", linewidths=0.75, zorder=9,
                 label=rf"Screened base + rank-210 BF ($R\!=\!12$: ${s3_screened_bf:.3f}\ \mathrm{{Ha}}$)")
    ax_a.plot([11.35, 12.65], [s3_ml5_cap, s3_ml5_cap], color="#8B1E3F", lw=2.3, solid_capstyle="butt", zorder=8)
    ax_a.scatter([12.0], [s3_ml5_cap], marker="v", s=54, color="#8B1E3F",
                 edgecolors="white", linewidths=0.55, zorder=9,
                 label=rf"Sturm $M_L\!=\!5$ ($3s\!+\!2p$ finite-basis) cap (${s3_ml5_cap:.3f}\ \mathrm{{Ha}}$)")

    # Vertical double-arrow showing 2.735 Ha gap between M_L=5 (3s+2p) cap (-17.402749) and Be (-14.667356)
    ax_a.annotate(
        "", xy=(11.30, E_Be_ref), xytext=(11.30, s3_ml5_cap),
        arrowprops=dict(arrowstyle="<->", color="#8B1E3F", lw=1.35),
        zorder=7,
    )
    ax_a.text(
        10.55, 0.5 * (E_Be_ref + s3_ml5_cap),
        rf"$\mathbf{{-{s3_ml5_gap_below_be:.3f}\ Ha}}$" + "\n" + r"($3s\!+\!2p$ basis cap)",
        fontsize=6.55, color="#8B1E3F", fontweight="bold", ha="center", va="center", rotation=90,
        bbox=dict(boxstyle="round,pad=0.15", fc="#FFF7F8", ec="#8B1E3F", lw=0.65, alpha=0.95),
        zorder=8,
    )

    # Vertical arrow highlighting +0.247 Ha improvement over bare-core ceiling at R=12
    ax_a.annotate(
        "", xy=(12.42, s3_screened_bf), xytext=(12.42, bf_ceil[-1]),
        arrowprops=dict(arrowstyle="->", color=PALETTE["purple"], lw=1.3),
        zorder=8,
    )
    ax_a.text(
        12.68, bf_ceil[-1] - 0.05,
        rf"$+{s3_bf_gain_over_ceil:.3f}$ Ha vs bare-core ceiling",
        fontsize=6.5, color=PALETTE["purple"], fontweight="bold", ha="left", va="top",
        bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.90),
        zorder=8,
    )

    # Vertical double-arrow highlighting +0.889 Ha strict QHQ gap at R = 25
    gap_25 = qhq_n6[-1] - E_Be_ref
    ax_a.annotate(
        "", xy=(25.0, qhq_n6[-1]), xytext=(25.0, E_Be_ref),
        arrowprops=dict(arrowstyle="<->", color=PALETTE["teal"], lw=1.65),
        zorder=7,
    )
    ax_a.text(
        24.55, 0.5 * (qhq_n6[-1] + E_Be_ref) + 0.08,
        rf"$\mathbf{{+{gap_25:.3f}\ Ha}}$" + "\n" + r"$QHQ$ gap",
        fontsize=7.55, color="#095857", ha="right", va="center",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec=PALETTE["teal"], lw=0.8, alpha=0.95),
        zorder=8,
    )

    # Direct right-edge numeric labels for bare-core ceiling & lower bound at R=25
    ax_a.text(24.85, bf_ceil[-1] - 0.07, rf"Bare-core ceiling $-\frac{{1613}}{{90}} \approx {bf_ceil[-1]:.3f}$",
              fontsize=7.05, color="#7E5109", fontweight="bold", ha="right", va="top")
    ax_a.text(24.85, bf_lower[-1] - 0.08, rf"Bare-core BF ${bf_lower[-1]:.3f}\ \mathrm{{Ha}}$ ($R\!=\!25$)",
              fontsize=7.2, color=PALETTE["crimson"], fontweight="bold", ha="right", va="top")

    # Screened-Base & M_L=5 (3s+2p) Symmetry Cap callout box cleanly above R=12, well left of zoom inset
    s3_box = (
        r"$\mathbf{Screened\text{-}Base\ (R\!=\!12,\; V_{\mathrm{res}}\!\geq\!0)}$" + "\n"
        + rf"Base ${s3_screened_base:.3f}\!\to\!$Rank-210 BF $\mathbf{{{s3_screened_bf:.3f}\ Ha}}$" + "\n"
        + rf"($\mathbf{{+{s3_bf_gain_over_ceil:.3f}}}$ $>$ bare-core ceil. $-17.922$)" + "\n"
        + rf"Sturm $M_L\!=\!5$ ($3s\!+\!2p$ finite-basis) cap: $\mathbf{{{s3_ml5_cap:.6f}}}$" + "\n"
        + rf"(${s3_ml5_gap_below_be:.3f}$ $<$ Be; tested Plummer bg.)"
    )
    ax_a.annotate(
        s3_box,
        xy=(12.05, s3_ml5_cap + 0.02),
        xytext=(12.05, -17.06),
        fontsize=5.85, color=PALETTE["charcoal"], ha="left", va="bottom",
        bbox=dict(boxstyle="round,pad=0.24", fc="#FBF7FD", ec=PALETTE["purple"], lw=0.85, alpha=0.97),
        arrowprops=dict(arrowstyle="->", color=PALETTE["purple"], lw=0.95, connectionstyle="arc3,rad=0.14"),
        zorder=9,
    )

    # Zoom inset placed cleanly on the RIGHT side of the open middle band (zero overlap with R=12 callout!)
    ax_ins = ax_a.inset_axes([0.598, 0.345, 0.386, 0.375])
    ax_ins.set_facecolor("#FAFBFD")
    ax_ins.fill_between(R_vals, E_Be_ref, jas_qhq, color=PALETTE["soft_teal"], alpha=0.35, zorder=1)
    ax_ins.plot(R_vals, jas_qhq, color="#1F9D8B", lw=1.45, ls="-.", marker="^", ms=3.8, zorder=5)
    ax_ins.plot(R_vals, pqgt1t2_12, color="#4A7BB7", lw=1.3, ls=":", marker="s", ms=3.4, zorder=4)
    ax_ins.plot(R_vals, pqgt1t2_20, color=PALETTE["navy"], lw=1.6, marker="D", ms=3.6, zorder=5)
    ax_ins.axhline(E_Be_ref, color=PALETTE["amber"], ls="--", lw=1.25, zorder=3)

    # Gap callouts inside zoom inset at R=25
    ax_ins.annotate("", xy=(25.0, jas_qhq[-1]), xytext=(25.0, E_Be_ref),
                    arrowprops=dict(arrowstyle="<->", color="#1F9D8B", lw=1.0), zorder=6)
    ax_ins.text(12.15, -14.212, r"Jastrow $QHQ$ ($+0.341$)", fontsize=5.95, color="#095857",
                fontweight="bold", va="bottom", ha="left")
    ax_ins.text(16.1, -14.405, r"12-orb PQGT1T2", fontsize=5.85, color="#3A6399",
                fontweight="bold", va="bottom", ha="left")
    ax_ins.text(14.8, -14.542, r"20-orb PQGT1T2 ($+0.132$)", fontsize=5.85, color=PALETTE["navy"],
                fontweight="bold", va="top", ha="left")
    ax_ins.text(12.15, -14.655, r"Be ($-14.667$)", fontsize=5.75, color="#8A5200", va="bottom", ha="left")

    ax_ins.set_xlim(11.3, 25.8)
    ax_ins.set_ylim(-14.70, -14.15)
    ax_ins.set_xticks(R_vals)
    ax_ins.set_yticks([-14.65, -14.45, -14.25])
    ax_ins.tick_params(labelsize=6.15, length=2.4, pad=1.5)
    ax_ins.grid(True, alpha=0.35, lw=0.45)
    ax_ins.set_title(r"Zoom: PQGT1T2 & Jastrow $QHQ$ vs Be", fontsize=6.4, pad=2.5, color=PALETTE["charcoal"])
    for sp in ax_ins.spines.values():
        sp.set_edgecolor("#8D99AE")
        sp.set_linewidth(0.75)

    ax_a.set_xlim(9.85, 26.15)
    ax_a.set_ylim(-18.95, -13.35)
    ax_a.set_xticks(R_vals)
    ax_a.set_xlabel(r"Dirichlet ball radius $R$ (Bohr)")
    ax_a.set_ylabel(r"Energy lower bound / complement bound (Ha)")
    ax_a.set_title(r"(a) $\mathrm{Be}^{2-}$ Box Spectra, Screened-Base BF & $M_L\!=\!5$ Cap", loc="left", pad=8)
    ax_a.legend(loc="upper left", bbox_to_anchor=(0.128, 0.748), frameon=True,
                facecolor="white", edgecolor="#D0D7DE", framealpha=0.96,
                fontsize=5.65, handlelength=1.35, borderpad=0.26, labelspacing=0.20)

    # --- Panel (b): 3-strip anatomy (Waterfall, CS/Core Tax, IMS Obstructions) ---
    right_gs = GridSpecFromSubplotSpec(3, 1, subplot_spec=outer[1],
                                       height_ratios=[1.05, 0.68, 1.15], hspace=0.52)
    ax_b1 = fig.add_subplot(right_gs[0])
    ax_b2 = fig.add_subplot(right_gs[1])
    ax_b3 = fig.add_subplot(right_gs[2])
    style_axes(ax_b1)
    style_axes(ax_b2)
    style_axes(ax_b3)

    # (b1) 20-orbital N=6 2-RDM tightening waterfall: PQG -> +T1 -> +T2
    x_r = np.arange(len(R_vals))
    ax_b1.bar(x_r, t1_mha_20, width=0.52, color=PALETTE["teal"], edgecolor="white",
              lw=0.6, label=r"$+T_1$ ($\mathrm{PQG}\!\to\!\mathrm{PQGT1}$)", zorder=4)
    ax_b1.bar(x_r, t2_mha_20, width=0.52, bottom=t1_mha_20, color=PALETTE["navy"], edgecolor="white",
              lw=0.6, label=r"$+T_2$ ($\mathrm{PQGT1}\!\to\!\mathrm{PQGT1T2}$)", zorder=4)

    for xi, t1v, t2v in zip(x_r, t1_mha_20, t2_mha_20):
        tot = t1v + t2v
        ax_b1.text(xi, tot + 0.25, rf"$+{tot:.2f}$", ha="center", va="bottom",
                   fontsize=7.35, fontweight="bold", color=PALETTE["navy"])
        if t2v > 2.2:
            ax_b1.text(xi, t1v + 0.5 * t2v, rf"$+{t2v:.2f}$", ha="center", va="center",
                       fontsize=6.8, color="white", fontweight="bold", zorder=6)

    # R=25 exact waterfall callout in open upper-right region
    width_ceil = math.ceil(max_width_ha * 1e10) / 100.0  # 6.34 (for < 6.34e-8 Ha)
    wf_box = (
        r"$\mathbf{R\!=\!25\ (20\text{-}orb.,\; N\!=\!6)}$" + "\n"
        + rf"$\mathrm{{PQG}}\!\to\!+T_1\ (+{t1_mha_20[-1]:.2f})\!\to\!+T_2\ (+{t2_mha_20[-1]:.2f})\ \mathrm{{mHa}}$" + "\n"
        + rf"FCI gap ${fci_gap_mha:.2f}\ \mathrm{{mHa}}$; 72 intervals $< {width_ceil:.2f}\!\times\!10^{{-8}}\ \mathrm{{Ha}}$"
    )
    ax_b1.text(
        0.99, 0.94, wf_box, transform=ax_b1.transAxes,
        fontsize=6.55, color=PALETTE["charcoal"], ha="right", va="top",
        bbox=dict(boxstyle="round,pad=0.26", fc="#F7F9FC", ec=PALETTE["navy"], lw=0.8, alpha=0.96),
        zorder=7,
    )
    ax_b1.set_xticks(x_r)
    ax_b1.set_xticklabels([f"$R={r}$" for r in R_vals], fontsize=8.0)
    ax_b1.set_ylim(0, 12.2)
    ax_b1.set_yticks([0, 3, 6, 9, 12])
    ax_b1.set_ylabel(r"Tightening (mHa)")
    ax_b1.legend(loc="upper left", bbox_to_anchor=(0.175, 0.99), frameon=True,
                 facecolor="white", edgecolor="#D0D7DE", fontsize=6.35, borderpad=0.22,
                 handlelength=1.25, labelspacing=0.20)
    ax_b1.set_title(r"(b) 2-RDM Tightening, Schur/CS Ratio & IMS Sector Obstructions", loc="left", pad=7)

    # (b2) Cauchy-Schwarz vs exact Schur ratio (1.424x) + 1s^2 core correlation tax summary
    y_cs = np.array([1, 0])
    ax_b2.barh(y_cs, [schur_dir, cs_dir], height=0.52,
               color=[PALETTE["teal"], PALETTE["purple"]], edgecolor="white", lw=0.6, zorder=4)
    ax_b2.text(schur_dir + 0.004, 1.0, rf"${schur_dir:.4f}\ \mathrm{{Ha}}$ (exact Schur)",
               va="center", ha="left", fontsize=7.25, fontweight="bold", color="#095857")
    ax_b2.text(cs_dir + 0.004, 0.0, rf"${cs_dir:.4f}\ \mathrm{{Ha}}$ ($\mathbf{{{cs_ratio:.3f}\times}}$ CS ratio)",
               va="center", ha="left", fontsize=7.25, fontweight="bold", color=PALETTE["purple"])

    sz_exp = int(math.floor(math.log10(sz_norm_r25)))
    sz_mant = sz_norm_r25 / (10.0 ** sz_exp)
    tax_note = (
        rf"$1s^2$ core tax: $\mathbf{{{recovery_pct:.1f}\%}}$ (pair-ims probe:" + "\n"
        + r"$-16.0\!\to\!-13.749$ vs $-13.656\ \mathrm{Ha}$)" + "\n"
        + r"§5.4 Temple: $E(4,2)\geq-13.655594\ \mathrm{Ha}$" + "\n"
        + rf"Continuum $\|S_z\|\leq {sz_mant:.2f}\!\times\!10^{{{sz_exp}}}\ \mathrm{{Ha}}$"
    )
    ax_b2.text(
        0.99, 0.50, tax_note, transform=ax_b2.transAxes,
        fontsize=5.9, color=PALETTE["charcoal"], ha="right", va="center",
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFFDF5", ec=PALETTE["amber"], lw=0.75, alpha=0.96),
        zorder=7,
    )
    ax_b2.set_xlim(0.0, 0.50)
    ax_b2.set_ylim(-0.62, 1.62)
    ax_b2.set_yticks(y_cs)
    ax_b2.set_yticklabels([r"Schur", r"C.–S."], fontsize=8.0)
    ax_b2.set_xticks([0.0, 0.05, 0.10, 0.15])
    ax_b2.set_xlabel(r"Directional $20$-orb. $R\!=\!25$ coupling energy (Ha)", fontsize=8.4)

    # (b3) Equal-shell asymptotic obstructions c_k (k=0..5) + IMS sector status
    bar_cols = [PALETTE["crimson"] if c < 0 else PALETTE["teal"] for c in c_vals]
    ax_b3.axhline(0.0, color="#2B2D42", lw=0.9, zorder=3)
    ax_b3.bar(k_vals, c_vals, width=0.56, color=bar_cols, edgecolor="white", linewidth=0.6, zorder=4)

    geom_tags = {
        0: (r"$-4.03$" + "\n(octa.)", -4.18, "top"),
        1: (r"$-2.05$", -2.20, "top"),
        2: (r"$-0.65$" + "\n(tetra.)", -0.80, "top"),
        3: (r"$+0.46$" + "\n(tri.)", 0.58, "bottom"),
        4: (r"$+1.00$", 1.12, "bottom"),
        5: (r"$+1.00$", 1.12, "bottom"),
    }
    for kv, (lbl, ypos, va) in geom_tags.items():
        col = PALETTE["crimson"] if c_vals[kv] < 0 else "#095857"
        ax_b3.text(kv, ypos, lbl, ha="center", va=va, fontsize=7.0, fontweight="bold", color=col)

    pos_str = ",".join(str(x) for x in ims_pos_r25)
    unres_str = f"{ims_unres_r25[0]}..{ims_unres_r25[-1]}"
    ims_box = (
        r"$\mathbf{Certified\ IMS\ Sector\ Status}$" + "\n"
        + rf"$\bullet\ R\!=\!25$: $k\!\in\!\{{{pos_str}\}}$ pos.; $k\!\in\!\{{{unres_str}\}}$ unres." + "\n"
        + rf"$\bullet\ k\!=\!3$: flipped pos. ($+{k3_weighted:.3f}$ wt. / $+{k3_unweighted:.3f}$ unwt.)" + "\n"
        + r"$\bullet\ k\!=\!0,1,2$: octa./tetra. escape ($c_k<0$)"
    )
    ax_b3.text(
        0.988, 0.05, ims_box, transform=ax_b3.transAxes,
        fontsize=6.75, color=PALETTE["charcoal"], ha="right", va="bottom",
        bbox=dict(boxstyle="round,pad=0.26", fc="#F7F9FC", ec=PALETTE["steel"], lw=0.75, alpha=0.96),
        zorder=7,
    )

    ax_b3.set_xlim(-0.6, 5.65)
    ax_b3.set_ylim(-5.60, 2.25)
    ax_b3.set_xticks(k_vals)
    ax_b3.set_xticklabels([f"$k={k}$\n($m={6-k}$)" for k in k_vals], fontsize=7.8)
    ax_b3.set_ylabel(r"Slope $c_k$", fontsize=8.8)

    info = save_figure(fig, "fig4_be2m_obstruction_feshbach")
    info["screened_be2m"] = {
        "screened_base_Ha": s3_screened_base,
        "screened_bf_rank210_Ha": s3_screened_bf,
        "gain_over_bare_ceiling_Ha": s3_bf_gain_over_ceil,
        "ml5_3s2p_cap_Ha": s3_ml5_cap,
        "ml5_gap_below_be_Ha": s3_ml5_gap_below_be,
    }
    return info


# ===========================================================================
# FIGURE 5: Lithium Dianion (Li^{2-}) 3D P2-Gram + 107,964-Leaf Certificate
# ===========================================================================
def _count_li5_lean_riccati_segments() -> list[tuple[str, int]]:
    """Count exact coarsened Riccati intervals directly from Lean 4 data modules."""
    base = LEAN_ROOT / "LithiumDianion"
    specs = [
        ("1s", "Li5RiccatiDataS0.lean"),
        ("2s", "Li5RiccatiDataS1.lean"),
        ("3s", "Li5RiccatiDataS2.lean"),
        ("2p", "Li5RiccatiDataP0.lean"),
    ]
    out = []
    for label, fname in specs:
        txt = (base / fname).read_text(encoding="utf-8")
        m = re.search(r"knots\s*:=\s*\[(.*?)\]", txt, re.S)
        if not m:
            raise ValueError(f"Could not parse knots from {fname}")
        knots = [ln.strip() for ln in m.group(1).splitlines() if ln.strip()]
        out.append((label, len(knots) - 1))
    return out


def _lbfgs_minimize(fun_grad, x0: np.ndarray, maxiter: int = 240, m: int = 12, gtol: float = 1e-8):
    """Pure-NumPy two-loop L-BFGS with Armijo backtracking (zero scipy dependency)."""
    x = x0.astype(float).copy()
    f, g = fun_grad(x)
    s_list, y_list, rho_list = [], [], []
    for _ in range(maxiter):
        if float(np.linalg.norm(g, np.inf)) < gtol:
            break
        q = g.copy()
        alphas = []
        for s, y, rho in zip(reversed(s_list), reversed(y_list), reversed(rho_list)):
            a = rho * float(np.dot(s, q))
            alphas.append(a)
            q = q - a * y
        if y_list:
            sy_last = float(np.dot(s_list[-1], y_list[-1]))
            yy_last = float(np.dot(y_list[-1], y_list[-1]))
            gamma = sy_last / max(yy_last, 1e-30)
        else:
            gamma = 1.0 / max(1.0, float(np.linalg.norm(g)))
        r = gamma * q
        for s, y, rho, a in zip(s_list, y_list, rho_list, reversed(alphas)):
            b = rho * float(np.dot(y, r))
            r = r + s * (a - b)
        d = -r
        dg = float(np.dot(d, g))
        if dg >= 0.0:
            d = -g
            dg = -float(np.dot(g, g))
            s_list.clear()
            y_list.clear()
            rho_list.clear()
        step = 1.0
        accepted = False
        f_new, g_new = f, g
        for _ls in range(28):
            fn, gn = fun_grad(x + step * d)
            if math.isfinite(fn) and fn <= f + 1e-4 * step * dg:
                f_new, g_new = fn, gn
                accepted = True
                break
            step *= 0.5
        if not accepted:
            break
        sk = step * d
        yk = g_new - g
        sy = float(np.dot(sk, yk))
        if sy > 1e-18 * float(np.linalg.norm(sk)) * float(np.linalg.norm(yk)):
            if len(s_list) >= m:
                s_list.pop(0)
                y_list.pop(0)
                rho_list.pop(0)
            s_list.append(sk)
            y_list.append(yk)
            rho_list.append(1.0 / sy)
        x, f, g = x + sk, f_new, g_new
    return x, f


def _golden_min(f, lo: float, hi: float, tol: float = 1e-13) -> float:
    """Exact 1D golden-section minimization on [lo, hi]."""
    phi = 0.5 * (math.sqrt(5.0) - 1.0)
    c = hi - phi * (hi - lo)
    d = lo + phi * (hi - lo)
    fc, fd = f(c), f(d)
    for _ in range(72):
        if hi - lo < tol:
            break
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - phi * (hi - lo)
            fc = f(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + phi * (hi - lo)
            fd = f(d)
    return min(f(lo), f(hi), f(0.5 * (lo + hi)), fc, fd)


def _eval_li5_final_configs(case_specs: list[tuple[str, str, list[float]]]) -> list[dict]:
    """Evaluate P1-only, P1+P2-Gram, P1+P2+P3-Gram, and multi-start L-BFGS minimum ((S^2)^5)
    using the EXACT final parameters from probes/li5_p2_breakthrough/li5_p2_radial.py
    (BETA=5/2, THETA=1/2, G=77/2=38.5, final 16-knot screen g(r), empty-core moments B, D, RATE).
    """
    rad_path = PROBES / "li5_p2_breakthrough" / "li5_p2_radial.py"
    spec = importlib.util.spec_from_file_location("_li5_p2_radial_final", rad_path)
    rad = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rad)

    Z = int(rad.Z)
    N = int(rad.N)
    BETA = float(rad.BETA)
    THETA = float(rad.THETA)
    B_ARR = np.array([float(x) for x in rad.B], dtype=float)
    D_ARR = np.array([float(x) for x in rad.D], dtype=float)
    RATE_ARR = np.array([float(x) for x in rad.RATE], dtype=float)
    KN = np.array([float(x) for x in rad.KN], dtype=float)
    FIELD = np.array([float(x) for x in rad.FIELD], dtype=float)
    TARGET = float(rad.GEOMETRY_TARGET)
    II, JJ = np.triu_indices(N, 1)

    def radial_base(r: np.ndarray) -> float:
        r_s = np.sort(r)
        scr = np.interp(r_s, KN, FIELD)
        q = r_s[: len(B_ARR)]
        mom = np.where(q >= B_ARR, (q - B_ARR) ** 2 - 1.0 / (2.0 * D_ARR), 0.0)
        return float(-Z * np.sum(r_s) - np.sum(scr) + mom @ RATE_ARR)

    def heuristic_barta_K(r: np.ndarray) -> np.ndarray:
        a, b = r[II], r[JJ]
        A = a * a + b * b
        H = 1.0 + 1.0 / (a * a) + 1.0 / (b * b)
        rate = (A + BETA) * a * b / (2.0 * THETA * (A ** 1.5) * H)
        k = 0.85 * rate / (0.85 + rate)
        K = np.zeros((N, N), dtype=float)
        K[II, JJ] = K[JJ, II] = k
        return K

    def exact_pair_min(ri: float, rj: float, lin_coef: float, quad_coef: float = 0.0, oct_coef: float = 0.0) -> float:
        A = ri * ri + rj * rj
        num = A + BETA
        p2 = 2.0 * ri * rj

        def f(t: float) -> float:
            d = math.sqrt(max(1e-30, A - p2 * t))
            v = num / d + lin_coef * t - quad_coef * (3.0 * t * t - 1.0)
            if oct_coef != 0.0:
                v -= oct_coef * (5.0 * t * t * t - 3.0 * t)
            return v

        ts = np.linspace(-1.0, 1.0, 201)
        vals = num / np.sqrt(np.maximum(1e-30, A - p2 * ts)) + lin_coef * ts - quad_coef * (3.0 * ts * ts - 1.0)
        if oct_coef != 0.0:
            vals -= oct_coef * (5.0 * ts ** 3 - 3.0 * ts)
        best = min(float(vals[0]), float(vals[-1]))
        for idx in range(1, len(ts) - 1):
            if vals[idx] <= vals[idx - 1] and vals[idx] <= vals[idx + 1]:
                best = min(best, _golden_min(f, float(ts[idx - 1]), float(ts[idx + 1])))
        best = min(best, _golden_min(f, -1.0, float(ts[1])), _golden_min(f, float(ts[-2]), 1.0))
        return best

    def solve_dual_psd(r: np.ndarray, K: np.ndarray, use_p2: bool, use_p3: bool = False) -> float:
        a, b = r[II], r[JJ]
        A_r = a * a + b * b
        numer = A_r + BETA
        p2_r = 2.0 * a * b
        c = 0.5 * THETA * (1.0 + BETA / (r * r))
        sc_s = np.sqrt(c)
        t_grid = -np.cos(np.linspace(0.0, math.pi, 101))
        t2_grid = 3.0 * t_grid * t_grid - 1.0
        t3_grid = 5.0 * t_grid ** 3 - 3.0 * t_grid
        f_grid = numer[:, None] / np.sqrt(np.maximum(1e-24, A_r[:, None] - p2_r[:, None] * t_grid[None, :]))
        k_vec = K[II, JJ]
        const_k = -float(np.sum(c[:, None] * (K * K)))
        KcK = K.T @ (c[:, None] * K)
        rng = np.random.default_rng(123)
        parts = [(0.45 * np.eye(N) + 0.04 * rng.normal(size=(N, N))).ravel()]
        if use_p2:
            parts.append((0.30 * np.eye(N) + 0.04 * rng.normal(size=(N, N))).ravel())
        if use_p3:
            parts.append((0.10 * np.eye(N) + 0.02 * rng.normal(size=(N, N))).ravel())
        parts.append(np.zeros(N))
        x = np.concatenate(parts)

        def unpack(z):
            pos = 0
            U = z[pos:pos + 25].reshape(N, N)
            pos += 25
            V = z[pos:pos + 25].reshape(N, N) if use_p2 else None
            if use_p2:
                pos += 25
            W = z[pos:pos + 25].reshape(N, N) if use_p3 else None
            if use_p3:
                pos += 25
            st = z[pos:pos + N]
            return U, V, W, st / sc_s, st

        def obj(z, tau: float):
            U, V, W, s_vec, st = unpack(z)
            A_mat = U.T @ U
            B_mat = V.T @ V if use_p2 else None
            C_mat = W.T @ W if use_p3 else None
            cs = c * (1.0 - s_vec)
            gamma = -2.0 * (cs[II] + cs[JJ]) * k_vec - 2.0 * KcK[II, JJ]
            const = const_k - float(np.sum(st * st)) - np.trace(A_mat)
            lin = gamma - 2.0 * A_mat[II, JJ]
            phi = f_grid + lin[:, None] * t_grid[None, :]
            if use_p2:
                const -= np.trace(B_mat)
                phi = phi - B_mat[II, JJ][:, None] * t2_grid[None, :]
            if use_p3:
                const -= np.trace(C_mat)
                phi = phi - C_mat[II, JJ][:, None] * t3_grid[None, :]
            m = np.min(phi, axis=1, keepdims=True)
            ex = np.exp(-tau * (phi - m))
            Z_ex = np.sum(ex, axis=1, keepdims=True)
            val = const + float(np.sum(m[:, 0] - np.log(Z_ex[:, 0]) / tau))
            p = ex / Z_ex
            et = p @ t_grid
            et2 = p @ t2_grid
            et3 = p @ t3_grid
            G_A = -np.eye(N)
            G_A[II, JJ] = G_A[JJ, II] = -et
            grads = [(2.0 * U @ G_A).ravel()]
            if use_p2:
                G_B = -np.eye(N)
                G_B[II, JJ] = G_B[JJ, II] = -0.5 * et2
                grads.append((2.0 * V @ G_B).ravel())
            if use_p3:
                G_C = -np.eye(N)
                G_C[II, JJ] = G_C[JJ, II] = -0.5 * et3
                grads.append((2.0 * W @ G_C).ravel())
            grad_s = -2.0 * c * s_vec
            np.add.at(grad_s, II, 2.0 * c[II] * k_vec * et)
            np.add.at(grad_s, JJ, 2.0 * c[JJ] * k_vec * et)
            grads.append(grad_s / sc_s)
            return -val, -np.concatenate(grads)

        for tau in (5.0, 25.0, 120.0, 600.0, 2500.0):
            x, _ = _lbfgs_minimize(lambda z: obj(z, tau), x, maxiter=220, gtol=1e-8)

        U, V, W, s_vec, st = unpack(x)
        A_mat = U.T @ U
        B_mat = V.T @ V if use_p2 else None
        C_mat = W.T @ W if use_p3 else None
        cs = c * (1.0 - s_vec)
        gamma = -2.0 * (cs[II] + cs[JJ]) * k_vec - 2.0 * KcK[II, JJ]
        const = const_k - float(np.sum(st * st)) - float(np.trace(A_mat))
        if use_p2:
            const -= float(np.trace(B_mat))
        if use_p3:
            const -= float(np.trace(C_mat))
        pair_sum = 0.0
        for idx, (i, j) in enumerate(zip(II, JJ)):
            lin = float(gamma[idx] - 2.0 * A_mat[i, j])
            qc = float(B_mat[i, j]) if use_p2 else 0.0
            oc = float(C_mat[i, j]) if use_p3 else 0.0
            pair_sum += exact_pair_min(float(r[i]), float(r[j]), lin, qc, oc)
        return const + pair_sum

    def multistart_s2_min(r: np.ndarray, K: np.ndarray, restarts: int = 24) -> float:
        rng = np.random.default_rng(42)
        a, b = r[II], r[JJ]
        A = a * a + b * b
        numer = A + BETA
        gap = (a - b) ** 2
        prod = a * b
        c = 0.5 * THETA * (1.0 + BETA / (r * r))

        def obj(x):
            w = x.reshape(N, 3)
            norm = np.linalg.norm(w, axis=1)
            u = w / norm[:, None]
            z = np.clip(np.sum(u[II] * u[JJ], axis=1), -1.0, 1.0)
            d = np.sqrt(np.maximum(1e-24, gap + 2.0 * prod * (1.0 - z)))
            rep = float(numer @ (1.0 / d))
            S = K @ u
            t = np.sum(S * u, axis=1)
            ang = -float(c @ (2.0 * t + np.sum(S * S, axis=1) - t * t))
            dot_grad = numer * prod / (d ** 3)
            grad_u = np.zeros_like(u)
            np.add.at(grad_u, II, dot_grad[:, None] * u[JJ])
            np.add.at(grad_u, JJ, dot_grad[:, None] * u[II])
            ct = c * (2.0 - 2.0 * t)
            grad_u -= ct[:, None] * S + K @ (ct[:, None] * u) + 2.0 * K @ (c[:, None] * S)
            grad_w = (grad_u - u * np.sum(u * grad_u, axis=1)[:, None]) / norm[:, None]
            return rep + ang, grad_w.ravel()

        tri = np.array([[1.0, 0.0, 0.0], [-0.5, math.sqrt(0.75), 0.0], [-0.5, -math.sqrt(0.75), 0.0]])
        tbp = np.vstack([tri, [[0.0, 0.0, 1.0], [0.0, 0.0, -1.0]]])
        sqp = np.array([[1.0, 0.0, -0.2], [0.0, 1.0, -0.2], [-1.0, 0.0, -0.2], [0.0, -1.0, -0.2], [0.0, 0.0, 1.0]])
        starts = [tbp, sqp] + [rng.normal(size=(N, 3)) for _ in range(restarts)]
        best = 1e30
        for s in starts:
            _, fv = _lbfgs_minimize(obj, s.ravel(), maxiter=220, gtol=1e-9)
            if fv < best:
                best = fv
        return best

    rows = []
    for key, label, r_list in case_specs:
        r = np.array(r_list, dtype=float)
        K = heuristic_barta_K(r)
        rb = radial_base(r)
        b_p1 = rb + solve_dual_psd(r, K, use_p2=False, use_p3=False)
        b_p12 = rb + solve_dual_psd(r, K, use_p2=True, use_p3=False)
        b_p123 = rb + solve_dual_psd(r, K, use_p2=True, use_p3=True)
        b_s2 = rb + multistart_s2_min(r, K, restarts=24)
        assert b_p1 < TARGET < b_p12 <= b_s2 + 1e-9, (key, b_p1, TARGET, b_p12, b_s2)
        rows.append({
            "name": key,
            "label": label,
            "radii": r_list,
            "p1_only": b_p1,
            "p1_p2": b_p12,
            "p1_p2_p3": b_p123,
            "s2_lbfgsb_min": b_s2,
            "lift": b_p12 - b_p1,
            "p3_shift": abs(b_p123 - b_p12),
        })
    return rows


def generate_fig5() -> dict:
    li5_dir = PROBES / "li5_p2_breakthrough"
    summary = json.loads((li5_dir / "li5_p2_breakthrough_summary.json").read_text())
    radial = json.loads((li5_dir / "li5_p2_radial_summary.json").read_text())

    # Five hardest P1-failing radial configurations evaluated live under the EXACT final
    # parameters from probes/li5_p2_breakthrough/li5_p2_radial.py (beta=5/2, theta=1/2, G=77/2=38.5).
    case_specs = [
        ("5D_orth_ce", "Rank-5 orth.\n$(0.78^4, 0.99)$", [0.779, 0.779, 0.779, 0.779, 0.991]),
        ("equi_0.82", "Equiradial\n$(0.82^5)$", [0.82, 0.82, 0.82, 0.82, 0.82]),
        ("4D_simplex_ce", "Rank-4 simplex\n$(0.90^5)$", [0.90, 0.90, 0.90, 0.90, 0.90]),
        ("5d_w_2", "2-1-2 shell\n$(0.68^2, 0.91, 1.21^2)$",
         [0.6789780063558736, 0.6789780070209919, 0.9060842998893307, 1.2105835784832009, 1.2105892850328006]),
        ("4in_1out_0.75_2.0", "4-in / 1-out\n$(0.75^4, 2.00)$", [0.75, 0.75, 0.75, 0.75, 2.00]),
    ]
    eval_rows = _eval_li5_final_configs(case_specs)
    p1_vals = np.array([row["p1_only"] for row in eval_rows])
    p12_vals = np.array([row["p1_p2"] for row in eval_rows])
    s2_vals = np.array([row["s2_lbfgsb_min"] for row in eval_rows])
    max_p3_diff = max(row["p3_shift"] for row in eval_rows)

    target_val = qf(summary["exact_bounds"]["geometry_target"])       # 77/2 = 38.5
    tail_val = float(summary["exact_bounds"]["tail_bound_float"])     # 41.3207...
    min_slack = float(summary["exact_bounds"]["geometry_smallest_slack"])
    exact_margin = float(summary["exact_bounds"]["exact_margin_float"])  # 0.00955
    total_leaves = int(summary["geometry"]["leaves"])                 # 107,964
    max_depth = int(summary["geometry"]["max_depth"])                 # 78
    tiers = summary["geometry"]["tier_counts"]
    hist = summary["geometry"]["p12_rank_uv_histogram"]

    # Tier-3 (rank U, rank V) aggregation
    p12_total = int(tiers["p12"])
    c_00 = int(hist["0,0"])
    c_01 = int(hist["0,1"])
    c_11 = int(hist["1,1"])
    c_other = p12_total - (c_00 + c_01 + c_11)

    # Coarsened Lean 4 Riccati segment counts + exact rational tau thresholds
    lean_segs = _count_li5_lean_riccati_segments()
    total_lean_segs = sum(s for _, s in lean_segs)
    rad_taus = [qf(r["tau"]) for r in radial["radial"]]  # 1s, 2s, 3s, 2p

    fig = plt.figure(figsize=(13.1, 6.05))
    outer = GridSpec(1, 2, figure=fig, width_ratios=[1.10, 1.04], wspace=0.30, top=0.875)
    fig.text(
        0.50, 0.962,
        rf"Unconditional 3D $\mathrm{{Li}}^{{2-}}$ weighted-removal occupation balance ($\mathrm{{H}}\;3\;5$): "
        rf"exact margin $\mathbf{{+\frac{{191}}{{20000}} = +{exact_margin:.5f}\ Ha}}$",
        ha="center", va="center", fontsize=8.9, color=PALETTE["navy"], fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.30", fc="#F3F6FA", ec=PALETTE["navy"], lw=0.85, alpha=0.97),
    )

    # --- Panel (a): P1-only vs P1+P2-Gram vs Multi-start L-BFGS minimum ((S^2)^5) ---
    ax_a = fig.add_subplot(outer[0])
    style_axes(ax_a)

    x_pos = np.arange(len(case_specs))
    y_lo, y_hi = 37.36, 40.68
    ax_a.axhspan(y_lo, target_val, color=PALETTE["soft_red"], alpha=0.40, zorder=1)
    ax_a.axhspan(target_val, y_hi, color=PALETTE["soft_teal"], alpha=0.32, zorder=1)
    ax_a.axhline(target_val, color=PALETTE["amber"], ls="--", lw=1.7, zorder=3)

    ax_a.text(
        2.50, target_val, r"Target $G = \frac{77}{2} = 38.50$",
        fontsize=7.35, color="#8A5200", fontweight="bold", ha="center", va="center",
        bbox=dict(boxstyle="round,pad=0.20", fc="#FFFDF5", ec=PALETTE["amber"], lw=0.8, alpha=0.98),
        zorder=7,
    )
    ax_a.text(-0.46, y_lo + 0.08, r"Fails target ($G < 38.5$):" + "\n" + r"rank-4/5 counterexamples",
              fontsize=7.15, color=PALETTE["crimson"], style="italic", ha="left", va="bottom", zorder=5)

    # Connect P1 -> P1+P2 with bold lift arrows and P1+P2 -> S^2 minimum with dotted stems
    for xi, v1, v12, v3d in zip(x_pos, p1_vals, p12_vals, s2_vals):
        ax_a.annotate(
            "", xy=(xi, v12 - 0.055), xytext=(xi, v1 + 0.055),
            arrowprops=dict(arrowstyle="-|>", color=PALETTE["teal"], lw=2.1, shrinkA=0, shrinkB=0),
            zorder=5,
        )
        ax_a.plot([xi, xi], [v12, v3d], color=PALETTE["slate"], ls=":", lw=1.25, zorder=4)

        # Direct numeric labels cleanly positioned
        ax_a.text(xi, v1 - 0.075, f"{v1:.2f}", ha="center", va="top",
                  fontsize=7.55, fontweight="bold", color=PALETTE["crimson"], zorder=8)
        ax_a.text(xi + 0.10, 0.5 * (v1 + v12) + 0.14, rf"$+{v12 - v1:.2f}$",
                  ha="left", va="center", fontsize=7.35, fontweight="bold", color="#095857", zorder=8)
        ax_a.text(xi - 0.10, v12 + 0.03, f"{v12:.2f}", ha="right", va="bottom",
                  fontsize=7.45, fontweight="bold", color=PALETTE["navy"], zorder=8)
        ax_a.text(xi, v3d + 0.07, f"{v3d:.2f}", ha="center", va="bottom",
                  fontsize=7.1, color=PALETTE["charcoal"], zorder=8)

    # Scatter markers
    ax_a.scatter(x_pos, p1_vals, marker="s", s=62, color=PALETTE["crimson"],
                 edgecolors="white", linewidths=0.7, zorder=7,
                 label=r"Dipole $P_1$-Gram only (fails target)")
    ax_a.scatter(x_pos, p12_vals, marker="o", s=72, color=PALETTE["navy"],
                 edgecolors="white", linewidths=0.7, zorder=7,
                 label=r"3D Quadrupole $P_1{+}P_2$-Gram (all $> 38.5$)")
    ax_a.scatter(x_pos, s2_vals, marker="D", s=46, facecolors="white",
                 edgecolors=PALETTE["charcoal"], linewidths=1.2, zorder=7,
                 label=r"Multi-start L-BFGS minimum ($(\mathbb{S}^2)^5$)")

    # Final parameter consistency, P3 insignificance & unconstrained Barta K note
    if max_p3_diff > 0.0:
        p3_exp = int(math.floor(math.log10(max_p3_diff)))
        p3_mant = max_p3_diff / (10.0 ** p3_exp)
        p3_str = rf"$\Delta_{{\max}} = {p3_mant:.1f}\!\times\!10^{{{p3_exp}}}$"
    else:
        p3_str = r"$\Delta_{\max} < 10^{-12}$"
    note_a = (
        r"Final params ($\beta\!=\!\frac{5}{2},\,\theta\!=\!\frac{1}{2}$, shared $K_0(r)$)" + "\n"
        + rf"Adding $P_3$ shifts num. min. by $< 10^{{-9}}$ ({p3_str})" + "\n"
        + r"107,964 boxes $\to$ 16,088 pure-kernel Lean leaves $\geq \frac{77}{2}$"
    )
    ax_a.text(
        0.985, 0.035, note_a, transform=ax_a.transAxes,
        fontsize=6.85, color=PALETTE["charcoal"], ha="right", va="bottom",
        bbox=dict(boxstyle="round,pad=0.26", fc="white", ec=PALETTE["navy"], lw=0.8, alpha=0.96),
        zorder=8,
    )

    ax_a.set_xlim(-0.55, 4.55)
    ax_a.set_ylim(y_lo, y_hi)
    ax_a.set_xticks(x_pos)
    ax_a.set_xticklabels([lbl for _, lbl, _ in case_specs], fontsize=7.75)
    ax_a.set_ylabel(r"5-body screened geometry lower bound $G$")
    ax_a.set_title(r"(a) 3D Quadrupole $P_2$-Gram Kills Rank-4 & Rank-5 Counterexamples", loc="left", pad=8)
    ax_a.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#D0D7DE",
                framealpha=0.96, fontsize=7.2, borderpad=0.38, labelspacing=0.28)

    # --- Panel (b): 107,964-Leaf Exact-Rational Certificate + Tier-3 Ranks + Lean 4 Riccati ---
    right_gs = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[1], height_ratios=[1.0, 1.08], hspace=0.46)
    ax_b1 = fig.add_subplot(right_gs[0])
    ax_b2 = fig.add_subplot(right_gs[1])
    style_axes(ax_b1)
    style_axes(ax_b2)

    # Top (b1): 4-tier breakdown of the 107,964 certified 5-radius leaves (log x-scale)
    tier_rows = [
        (r"Tier 3: $P_1{+}P_2$-Gram", int(tiers["p12"]), PALETTE["navy"]),
        (r"Tier 2: $P_1$-Gram", int(tiers["p1_gram"]), PALETTE["purple"]),
        (r"Tier 1: Triangle", int(tiers["triangle"]), PALETTE["amber"]),
        (r"Tier 0: Outer 3-body", int(tiers["outer"]), PALETTE["teal"]),
    ]
    y_t = np.arange(len(tier_rows))[::-1]
    t_vals = [r[1] for r in tier_rows]
    t_cols = [r[2] for r in tier_rows]
    ax_b1.barh(y_t, t_vals, height=0.58, color=t_cols, edgecolor="white", lw=0.6, zorder=4)
    ax_b1.set_xscale("log")
    ax_b1.set_xlim(100, 1.5e6)
    ax_b1.set_ylim(-0.65, 3.65)
    ax_b1.set_yticks(y_t)
    ax_b1.set_yticklabels([r[0] for r in tier_rows], fontsize=8.1)
    ax_b1.set_xticks([100, 1000, 10000, 100000])
    ax_b1.set_xticklabels([r"$10^2$", r"$10^3$", r"$10^4$", r"$10^5$"])
    ax_b1.xaxis.set_minor_locator(mticker.NullLocator())

    for yp, cnt, col in zip(y_t, t_vals, t_cols):
        pct = 100.0 * cnt / total_leaves
        ax_b1.text(cnt * 1.18, yp, f"{cnt:,} ({pct:.1f}%)", va="center", ha="left",
                   fontsize=7.65, fontweight="bold", color=col)

    # Analytic tail r_max >= 700 badge in open lower-right area of (b1)
    sl_exp = int(math.floor(math.log10(min_slack)))
    sl_mant = min_slack / (10.0 ** sl_exp)
    tail_box = (
        r"$\mathbf{r_{\max} \geq 700\ Analytic\ Tail}$" + "\n"
        + rf"Bound $\approx {tail_val:.2f} \geq 38.5$" + "\n"
        + rf"Max depth $= {max_depth}$; min slack $\approx +{sl_mant:.2f}\!\times\!10^{{{sl_exp}}}$" + "\n"
        + r"Pure-kernel Lean: 16,088 leaves / 32 shards"
    )
    ax_b1.text(
        0.988, 0.06, tail_box, transform=ax_b1.transAxes,
        fontsize=6.65, color="#8A5200", ha="right", va="bottom",
        bbox=dict(boxstyle="round,pad=0.24", fc="#FFFDF5", ec=PALETTE["amber"], lw=0.8, alpha=0.96),
        zorder=7,
    )
    ax_b1.set_xlabel(r"Source 5-radius leaves (log scale; $107{,}964 \to 16{,}088$ in-kernel)", fontsize=8.5)
    ax_b1.set_title(r"(b) 5-Radius Tree (Pure-Kernel Lean) & Coarsened Riccati", loc="left", pad=8)

    # Bottom (b2): Tier-3 (rank U, rank V) histogram + 109-segment Lean 4 Riccati callout
    rank_rows = [
        (r"$(0, 0)$", c_00, PALETTE["navy"]),
        (r"$(0, 1)$", c_01, PALETTE["teal"]),
        (r"$(1, 1)$", c_11, PALETTE["purple"]),
        (r"Other (15)", c_other, PALETTE["steel"]),
    ]
    y_rk = np.arange(len(rank_rows))[::-1]
    rk_pcts = [100.0 * r[1] / p12_total for r in rank_rows]
    rk_cols = [r[2] for r in rank_rows]

    ax_b2.barh(y_rk, rk_pcts, height=0.58, color=rk_cols, edgecolor="white", lw=0.6, zorder=4)
    ax_b2.set_xlim(0.0, 118.0)
    ax_b2.set_ylim(-0.65, 3.65)
    ax_b2.set_yticks(y_rk)
    ax_b2.set_yticklabels([r[0] for r in rank_rows], fontsize=8.1)
    ax_b2.set_xticks([0, 20, 40, 60, 80, 100])
    ax_b2.set_xticklabels(["0%", "20%", "40%", "60%", "80%", "100%"])

    for yp, pct, (_, cnt, col) in zip(y_rk, rk_pcts, rank_rows):
        ax_b2.text(pct + 1.5, yp, f"{pct:.1f}% ({cnt:,})", va="center", ha="left",
                   fontsize=7.4, fontweight="bold", color=col)

    # Structured 109-segment Lean 4 Riccati summary box in wide-open lower-right space!
    ric_box = (
        rf"$\mathbf{{Lean\ 4\ Coarsened\ Riccati\ ({total_lean_segs}\ segs.)}}$" + "\n"
        + rf"$1s$: ${rad_taus[0]:.2f}$ ({lean_segs[0][1]})  $|$  $2s$: ${rad_taus[1]:.3f}$ ({lean_segs[1][1]})" + "\n"
        + rf"$3s$: ${rad_taus[2]:.2f}$ ({lean_segs[2][1]})  $|$  $2p$: ${rad_taus[3]:.3f}$ ({lean_segs[3][1]})"
    )
    ax_b2.text(
        0.988, 0.06, ric_box, transform=ax_b2.transAxes,
        fontsize=6.9, color=PALETTE["charcoal"], ha="right", va="bottom",
        bbox=dict(boxstyle="round,pad=0.28", fc="#F3F6FA", ec=PALETTE["navy"], lw=0.85, alpha=0.97),
        zorder=8,
    )
    ax_b2.set_xlabel(r"Share of Tier-3 ($P_1{+}P_2$) leaves by Gram rank $(\mathrm{rk}\,U, \mathrm{rk}\,V)$",
                     fontsize=8.6)

    info = save_figure(fig, "fig5_lithium_dianion_p2_certificate")
    info["panel_a_final_params"] = eval_rows
    info["panel_b_summary"] = {
        "leaves": total_leaves,
        "max_depth": max_depth,
        "tiers": tiers,
        "lean_riccati_segments": dict(lean_segs),
        "lean_riccati_total": total_lean_segs,
    }
    return info



# ===========================================================================
# FIGURE 6: Finite-charge certificate (1 <= Z <= 118) and exact small-Z scorecard
# ===========================================================================
def _parse_witness_rows(src: str, block_name: str) -> dict[int, int]:
    """Parse one Row table (pairRows / ballRows) from RealHPS7FiniteWitness.lean.

    The closing bracket shares a line with the last row, so the table is read row by
    row until the first line that is not a `⟨z, n, ...⟩` literal.
    """
    block = src.split(f"def {block_name} : List Row := [", 1)[1]
    table: dict[int, int] = {}
    started = False
    for line in block.splitlines():
        m = re.match(r"\s*⟨(\d+),(\d+),", line)
        if not m:
            if not started and not line.strip():
                continue
            break
        started = True
        table[int(m.group(1))] = int(m.group(2))
    zs = sorted(table)
    assert zs == list(range(1, 119)), (
        f"{block_name} must cover 1..118, got {zs[:3]}..{zs[-3:]}")
    return table


def _read_hps7_witness_table() -> dict[int, int]:
    """First excluded electron count per nuclear charge: the uniform-ball (`excluded true Z`) table.

    `RealHPS7FiniteWitness` carries two 118-row tables that do NOT coincide:
      * `pairRows` (`excluded false Z`, pair-tangent, Z^{1/3} coefficient 6067139/1000000):
        Z=73 -> 99, Z=118 -> 151;
      * `ballRows` (`excluded true Z`, uniform-ball / Virial, coefficient 1084899/200000):
        Z=73 -> 98, Z=118 -> 149.
    The headline instances `real_ionization_bound_Z73_le_97` and
    `real_ionization_bound_Z118_le_148` discharge `real_ionization_bound_finite_table` at
    `useBall := true`, so the plotted row is the uniform-ball table.

    Three Z^{1/3} coefficients must not be conflated: 6285333/1000000 (6.285333) is the
    all-Z calibrated bound `RealHPS7Calibrated` / `HPS7Witness.fixed`; 6067139/1000000
    (6.067139) belongs to `pairRows`; 1084899/200000 (5.424495) belongs to `ballRows`.
    """
    src = (LEAN_ROOT / "Unconditional" / "RealHPS7FiniteWitness.lean").read_text(encoding="utf-8")
    ball = _parse_witness_rows(src, "ballRows")
    pair = _parse_witness_rows(src, "pairRows")
    assert ball[73] == 98 and ball[118] == 149, "uniform-ball table must give Z=73 -> 98, Z=118 -> 149"
    assert pair[73] == 99 and pair[118] == 151, "pair-tangent table must give Z=73 -> 99, Z=118 -> 151"
    assert ball[1] == 3 and ball[35] == 53, "uniform-ball table must give Z=1 -> 3, Z=35 -> 53"
    return ball


def generate_fig6() -> dict:
    table = _read_hps7_witness_table()
    v2_src = (LEAN_ROOT / "Unconditional" / "RealHPS7Calibrated.lean").read_text(encoding="utf-8")
    st = v2_src.split("real_fermion_ionization_s445_v2", 1)[1].split(":= by", 1)[0]
    pairs = [(int(a), int(b)) for a, b in re.findall(r"\((\d+)\s*:\s*ℝ\)\s*/\s*(\d+)", st)]
    assert (200000, 189667) in pairs and (6285333, 1000000) in pairs

    Z = np.arange(1, 119)
    excl = np.array([table[int(z)] for z in Z], dtype=float)   # first excluded N
    nc_upper = excl - 1.0                                       # certified Nc(Z) <= excl - 1
    v2 = (200000.0 / 189667.0) * Z + (6285333.0 / 1000000.0) * (Z ** (1.0 / 3.0))
    vir = (200000.0 / 189667.0) * Z + (1084899.0 / 200000.0) * (Z ** (1.0 / 3.0))
    s3 = (2500.0 / 2297.0) * Z + 3.91 * (Z ** (1.0 / 3.0))   # 1-channel cosine-SOS (s=3)
    lieb = 2.0 * Z + 1.0
    sub = Z + 180.0 * (Z ** (8.0 / 9.0))
    # Two distinct comparisons of the kernel table against the s=3 curve, both computed from
    # the plotted arrays so the panel text cannot drift from the drawn data:
    #   * real-valued curve: nc_upper vs s3            (strict: nc_upper < s3)
    #   * integer bound:     nc_upper vs floor(s3)     (strict: nc_upper < floor(s3))
    # The integer reading is the one that matches the headline pair 148 vs 147 at Z=118.
    s3_int = np.floor(s3)
    tighter_real = [int(z) for z in Z[nc_upper < s3]]
    tighter_int = [int(z) for z in Z[nc_upper < s3_int]]

    def _z_ranges(zs: list[int]) -> str:
        """Compress a sorted charge list into '1-8,10,12' form for the panel annotation."""
        if not zs:
            return "none"
        parts, start, prev = [], zs[0], zs[0]
        for z in zs[1:] + [None]:
            if z is not None and z == prev + 1:
                prev = z
                continue
            parts.append(f"{start}" if start == prev else f"{start}-{prev}")
            if z is not None:
                start = prev = z
        return ",".join(parts)

    fig = plt.figure(figsize=(13.8, 5.6))
    gs = GridSpec(1, 2, figure=fig, width_ratios=[1.32, 1.0], wspace=0.30)

    # --- Panel (a): the explicit table versus the analytic bounds ---
    ax = fig.add_subplot(gs[0])
    style_axes(ax)
    ax.plot(Z, lieb, color="#9AA5B4", ls=":", lw=1.5, label=r"Lieb (1984): $2Z+1$", zorder=2)
    ax.plot(Z, v2, color=PALETTE["crimson"], lw=2.0,
            label=r"$4$-ch $s=4.45$ (uncond.): $\frac{200000}{189667}Z+6.2853\,Z^{1/3}$", zorder=3)
    ax.plot(Z, vir, color="#8E1B2A", lw=1.7, ls=(0, (5, 2)),
            label=r"Virial (uncond.): leading term $+5.4245\,Z^{1/3}$", zorder=3)
    ax.plot(Z, s3, color="#3B6EA5", lw=1.5, ls="--",
            label=r"1-ch cosine-SOS ($s=3$): $\frac{2500}{2297}Z+3.91\,Z^{1/3}$", zorder=3)
    ax.step(Z, nc_upper, where="mid", color=PALETTE["navy"], lw=1.9,
            label=r"Kernel table: $\mathrm{excluded}\ \mathrm{true}\ Z-1$ ($1\leq Z\leq 118$)", zorder=5)
    ax.plot([73, 118], [nc_upper[72], nc_upper[117]], "o", ms=6.0,
            color=PALETTE["amber"], mec="white", mew=0.8, zorder=6,
            label=r"$N_c(73)\leq 97$, $N_c(118)\leq 148$")
    ax.plot(Z, Z + 1, color=PALETTE["charcoal"], lw=1.0, alpha=0.55, zorder=1,
            label=r"dianion line $Z+1$")
    ax.set_xlabel(r"nuclear charge $Z$")
    ax.set_ylabel(r"electron count")
    ax.set_title(r"(a) Explicit finite-charge certificate", fontsize=10.0, pad=7)
    ax.set_xlim(0, 119)
    ax.set_ylim(0, 200)
    ax.text(0.985, 0.035,
            "vs real $s{=}3$ curve: table strictly tighter at %d/%d (Z $\\in$ %s)"
            % (len(tighter_real), len(Z), _z_ranges(tighter_real))
            + "\n" + "$s{=}3$ at least as tight at the other %d charges"
            % (len(Z) - len(tighter_real))
            + "\n" + "vs integer $\\lfloor s{=}3\\rfloor$: table strictly tighter at %d/%d (Z $\\in$ %s)"
            % (len(tighter_int), len(Z), _z_ranges(tighter_int))
            + "\n" + "integer $s{=}3$ at least as tight at the other %d ($Z{=}8$: $16$ vs $\\lfloor 16.527\\rfloor{=}16$; $Z{=}118$: $148$ vs $147$)"
            % (len(Z) - len(tighter_int)),
            transform=ax.transAxes, fontsize=6.1, color="#3A4150", va="bottom", ha="right")
    ax.legend(loc="upper left", fontsize=6.4, framealpha=0.96)

    # --- Panel (b): exact small-Z scorecard ---
    axb = fig.add_subplot(gs[1])
    style_axes(axb)
    Zs = np.arange(1, 11)
    exact = {2: 2, 3: 4}
    bounds = {1: 2, 4: 6, 5: 8, 6: 9, 7: 10, 8: 11, 9: 12, 10: 14}
    empirical = {1: 2, 2: 2, 3: 4, 4: 4, 5: 6, 6: 7, 7: 7, 8: 9, 9: 10, 10: 10}
    for z in Zs:
        if z in exact:
            axb.bar(z, exact[z], width=0.62, color=PALETTE["crimson"], alpha=0.92,
                    edgecolor="white", linewidth=0.6, zorder=4)
            axb.text(z, exact[z] + 0.35, rf"$\mathbf{{{exact[z]}}}$", ha="center", va="bottom",
                     fontsize=9.0, color=PALETTE["crimson"], fontweight="bold")
        else:
            axb.bar(z, bounds[z], width=0.62, color=PALETTE["soft_navy"], alpha=0.95,
                    edgecolor=PALETTE["navy"], linewidth=0.7, zorder=3)
            axb.text(z, bounds[z] + 0.35, rf"$\leq {bounds[z]}$", ha="center", va="bottom",
                     fontsize=7.4, color=PALETTE["navy"])
    axb.plot(Zs, [empirical[z] for z in Zs], "D", ms=4.6, color=PALETTE["charcoal"],
             mec="white", mew=0.6, zorder=6, label=r"empirical $N_c(Z)$")
    axb.set_xticks(Zs)
    axb.set_xticklabels(["H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne"], fontsize=8.0)
    axb.set_ylabel(r"electron count")
    axb.set_title(r"(b) Exact values in the kernel: $N_c(2)=2$, $N_c(3)=4$", fontsize=10.0, pad=7)
    axb.set_ylim(0, 17)
    axb.legend(loc="upper left", fontsize=7.0, framealpha=0.96)
    axb.text(0.985, 0.985,
             r"He, Li closed in both directions (crimson);"
             "\n" r"the rest are upper bounds only; Be keeps the earlier external $\leq 6$.",
             transform=axb.transAxes, fontsize=6.1, color="#3A4150",
             va="top", ha="right")

    return save_figure(fig, "fig6_finite_z_and_scorecard")


# ===========================================================================
# FIGURE 7: Library overview (eight tracks, audited counts)
# ===========================================================================
def _read_audit_script_counts() -> dict[str, int]:
    """Headline-theorem and signature-assertion counts, read from scripts/audit_all_w4.py."""
    src = (BASE / "scripts" / "audit_all_w4.py").read_text(encoding="utf-8")
    headlines = None
    for node in ast.parse(src).body:
        if isinstance(node, ast.Assign) and any(
                isinstance(t, ast.Name) and t.id == "HEADLINES" for t in node.targets):
            headlines = sum(len(v) for v in ast.literal_eval(node.value).values())
    if headlines is None:
        raise ValueError("Could not parse HEADLINES from scripts/audit_all_w4.py")
    assertions = len(re.findall(r"^\s*example\s*:", src, re.M))
    # The signature-assertion count is read from the audit script itself, never pinned here:
    # it grows whenever a headline theorem gains a verbatim `example` probe. Only the two
    # invariants that would indicate a broken parse are enforced (a non-empty example block
    # per Stage 7 wave and the stable 52-headline set), so the figure reports whatever the
    # audit actually compiles.
    if headlines != 52:
        raise ValueError(f"unexpected headline count: headlines={headlines}")
    if assertions < 23:
        raise ValueError(f"signature-assertion parse looks broken: assertions={assertions}")
    return {"headlines": headlines, "assertions": assertions}


def _read_audit_tracks() -> tuple[list[tuple[str, int, int, int]], dict[str, int]]:
    log = (BASE / "audit_w4_full.log").read_text(encoding="utf-8")
    rows: list[tuple[str, int, int, int]] = []
    glob: dict[str, int] = {}
    for line in log.splitlines():
        m = re.match(r"^([A-Za-z][A-Za-z ]*?) ((?:\d+ ){4}\d+)$", line.strip())
        if not m:
            continue
        name = m.group(1)
        mods, decls_all, decls_uniq, thms_all, thms_uniq = (int(v) for v in m.group(2).split())
        decls, thms = decls_uniq, thms_uniq
        if name == "GLOBAL":
            glob = {"mods": mods, "decls": decls, "thms": thms}
        elif name in {"HeliumDianion", "HeliumSharp", "LithiumDianion", "Obstructions",
                      "RealHamiltonian", "SecondPeriod", "Unconditional", "Universal"}:
            rows.append((name, mods, decls, thms))
    assert glob and glob["mods"] == 485 and glob["decls"] == 42593 and glob["thms"] == 7576, glob
    assert len(rows) == 8, rows
    return rows, glob


def generate_fig7() -> dict:
    rows, glob = _read_audit_tracks()
    pretty = {
        "RealHamiltonian": "Real Hamiltonian",
        "Unconditional": "Unconditional",
        "Universal": "Universal",
        "LithiumDianion": "Lithium dianion",
        "HeliumDianion": "Helium dianion",
        "SecondPeriod": "Second period",
        "HeliumSharp": "Helium sharp",
        "Obstructions": "Obstructions",
    }
    rows = sorted(rows, key=lambda r: r[1])
    labels = [pretty[r[0]] for r in rows]
    mods = [r[1] for r in rows]
    decls = [r[2] for r in rows]
    thms = [r[3] for r in rows]

    fig = plt.figure(figsize=(13.6, 5.1))
    gs = GridSpec(1, 2, figure=fig, width_ratios=[1.12, 1.0], wspace=0.34)

    ax = fig.add_subplot(gs[0])
    style_axes(ax, hide_top_right=False)
    y = np.arange(len(labels))
    ax.barh(y, mods, height=0.62, color=PALETTE["navy"], alpha=0.90, zorder=3)
    for yi, m in zip(y, mods):
        ax.text(m + 3, yi, str(m), va="center", fontsize=7.6, color=PALETTE["navy"])
    ax.set_yticks(y)
    ax.set_yticklabels(labels, fontsize=8.0)
    ax.set_xlabel(r"compiled main modules")
    ax.set_title(r"(a) Modules per track (485 total, $+3$ prototype files)", fontsize=10.0, pad=7)
    ax.set_xlim(0, max(mods) * 1.18)

    axb = fig.add_subplot(gs[1])
    style_axes(axb, hide_top_right=False)
    metrics = [
        (r"modules", glob["mods"]),
        (r"declarations", glob["decls"]),
        (r"public theorems", glob["thms"]),
    ]
    xs = np.arange(len(metrics))
    vals = [m[1] for m in metrics]
    bars = axb.bar(xs, vals, width=0.55, color=[PALETTE["navy"], PALETTE["teal"], PALETTE["crimson"]],
                   alpha=0.92, zorder=3)
    for x, v in zip(xs, vals):
        axb.text(x, v * 1.06, f"{v:,}", ha="center", va="bottom", fontsize=8.4,
                 color=PALETTE["charcoal"], fontweight="bold")
    axb.set_yscale("log")
    axb.set_xticks(xs)
    axb.set_xticklabels([m[0] for m in metrics], fontsize=8.2)
    axb.set_ylim(1e2, max(vals) * 6)
    axb.set_title(r"(b) Audited totals, zero nonstandard axioms", fontsize=10.0, pad=7)
    counts = _read_audit_script_counts()
    axb.text(0.02, 0.96,
             f"{counts['headlines']} headline theorems, {counts['assertions']} signature assertions,"
             "\n" f"{glob['mods']} compiled main modules, {glob['decls']:,} unique declarations,"
             "\n" r"$0$ forbidden tokens, $0$ warnings under -DwarningAsError.",
             transform=axb.transAxes, fontsize=6.4, color="#3A4150", va="top")

    return save_figure(fig, "fig7_library_overview")


def main():
    parser = argparse.ArgumentParser(description="Generate all 7 publication figures.")
    parser.add_argument(
        "--all",
        action="store_true",
        help="Regenerate all 7 figures (default when --only is omitted).",
    )
    parser.add_argument(
        "--only",
        nargs="+",
        choices=["fig1", "fig2", "fig3", "fig4", "fig5", "fig6", "fig7"],
        help="Regenerate only the specified figure(s).",
    )
    args = parser.parse_args()

    generators = {
        "fig1": generate_fig1,
        "fig2": generate_fig2,
        "fig3": generate_fig3,
        "fig4": generate_fig4,
        "fig5": generate_fig5,
        "fig6": generate_fig6,
        "fig7": generate_fig7,
    }
    selected = args.only if args.only else list(generators.keys())
    results = {name: generators[name]() for name in selected}
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
