#!/usr/bin/env python3
r"""
Publication-grade vector figures for:
  Exact Zero-Gap Crystallization for the 2D Untruncated Physical (12,6) Lennard-Jones Potential.

Produces four two-panel figures (PDF vector + 300-dpi PNG preview) in paper/figures/:
  fig1_zero_gap_atomic_certificate   : modulo-36 divided remainders / asymptotic barrier;
                                       interval-certified safety ratios across (0, inf).
  fig2_magic_function_and_dual_shells: real-space tangency f_LJ <= V_LJ;
                                       dual-space nonnegativity f_LJ_hat >= 0.
  fig3_energy_landscape_and_routes   : competing structures and LP convergence;
                                       fixed-density phase diagram / Maxwell plateau.
  fig4_1d_and_2m_m_universality      : 1D exact degree-13 band-limited magic function;
                                       2D (2m,m) family positivity vs Delaunay threshold.

All magic-function evaluations reuse the verified modulo-36 atomic machinery from
scripts/17_phase1a_exact_mod36_lj_zero_gap.py (160-bit / 50-digit mpmath).
"""
import importlib.util
import json
import os
import time

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import mpmath as mp

mp.mp.dps = 50

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RESULTS = os.path.join(BASE, "results")
FIGDIR = os.path.join(BASE, "paper", "figures")
os.makedirs(FIGDIR, exist_ok=True)

# ----------------------------------------------------------------------------
# Colour-blind-safe (Okabe-Ito) palette + publication rcParams.
# ----------------------------------------------------------------------------
C_BLUE = "#0072B2"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_ORANGE = "#E69F00"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
INK = "#1a1a1a"
MUTED = "#555555"
GRID = "#d7d7d7"
SHELL = "#b8b8b8"

plt.rcParams.update({
    "figure.dpi": 120,
    "savefig.dpi": 300,
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 11,
    "axes.edgecolor": INK,
    "axes.linewidth": 0.9,
    "axes.labelcolor": INK,
    "xtick.color": INK,
    "ytick.color": INK,
    "text.color": INK,
    "legend.fontsize": 9.2,
    "legend.frameon": True,
    "legend.framealpha": 0.92,
    "legend.edgecolor": GRID,
    "lines.linewidth": 2.0,
    "lines.solid_capstyle": "round",
    "axes.grid": True,
    "grid.color": GRID,
    "grid.linewidth": 0.7,
    "grid.alpha": 0.9,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.03,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

I_NODES = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
NODES36 = I_NODES + [36]


def load_json(name):
    with open(os.path.join(RESULTS, name)) as f:
        return json.load(f)


def build_magic_evaluator():
    """Reconstruct the solved modulo-36 atomic magic function from script 17.

    Returns callables/constants used throughout the figures:
      evalLJ(s) -> (J1, J2, J_R, J_H)  with J_R, J_H the e^{pi h s}-divided remainders,
      f_LJ(s)   -> V_long(s) + F_1(s)  (real-space magic function, argument s=(r/a*)^2),
      V_long, P_val, constants a_star, |C1|, h.
    """
    spec = importlib.util.spec_from_file_location(
        "m17", os.path.join(BASE, "scripts", "17_phase1a_exact_mod36_lj_zero_gap.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)

    const = m.compute_lj_constants()
    Cp, Cn = const["C_pos"], const["C_neg"]
    H, h = m.H, m.h
    P_poly = m.compute_P_coeffs()
    Q_map, D_map = {}, {}
    for a in m.I_RES:
        Q_map[a], D_map[a] = m.compute_Q_D(a)
    V_atoms, Mc, Md = m.build_folded_atoms(P_poly)

    R = mp.matrix(20, 20)
    for i, n in enumerate(m.F_NODES):
        cc = m.R_operator_column(Mc[n], H, H, m.F_NODES, Q_map, D_map)
        cd = m.R_operator_column(Md[n], H, H, m.F_NODES, Q_map, D_map)
        for r in range(20):
            R[r, 2 * i] = cc[r]
            R[r, 2 * i + 1] = cd[r]
    R0 = mp.matrix(20, 3)
    cc0 = m.R_operator_column(Mc[0], H, H, m.F_NODES, Q_map, D_map)
    cd0 = m.R_operator_column(Md[0], H, H, m.F_NODES, Q_map, D_map)
    cV = m.R_operator_column(V_atoms, h, H, m.F_NODES, Q_map, D_map)
    for r in range(20):
        R0[r, 0] = cc0[r]
        R0[r, 1] = cd0[r]
        R0[r, 2] = cV[r]
    inv_ImR = (mp.eye(20) - R) ** -1
    inv_IpR = (mp.eye(20) + R) ** -1

    r1sq = 1 / m.b
    pref = mp.pi * mp.exp(mp.pi * h) / Q_map[1]
    A_c = pref * mp.quad(lambda be: (Cp * be**5 - Cn * be**2) * (be / m.b - h)
                         * mp.exp(-mp.pi * r1sq * be), [1, mp.inf])
    B_c = pref * mp.quad(lambda be: ((Cp * be**-5 - Cn * be**-2) / be) * (be / m.b - h)
                         * mp.exp(-mp.pi * r1sq * be), [1, mp.inf])
    c10 = (A_c - B_c) * mp.mpf(11) / 25
    C1 = -(A_c + B_c) * mp.mpf(3) / 500
    C2 = -C1

    Y1, Y2 = mp.matrix(20, 1), mp.matrix(20, 1)
    for i, n in enumerate(m.F_NODES):
        ns = mp.mpf(n)
        Qn, Dn = Q_map[n % 36], D_map[n % 36]
        eH = mp.exp(mp.pi * H * ns)
        Vs, Vsp = m.V_short_and_deriv(ns, Cp, Cn)
        Z1, Z1p = eH * Vs, eH * (Vsp + mp.pi * H * Vs)
        Y1[2 * i], Y1[2 * i + 1] = Z1 / Qn, (Z1p - Dn * Z1) / Qn
        Ws, Wsp = m.W_short_and_deriv(ns, Cp, Cn)
        Z2, Z2p = -eH * Ws, -eH * (Wsp + mp.pi * H * Ws)
        Y2[2 * i], Y2[2 * i + 1] = Z2 / Qn, (Z2p - Dn * Z2) / Qn

    g1 = mp.matrix([c10, mp.mpf(0), C1])
    g2 = mp.matrix([c10, mp.mpf(0), C2])
    up = inv_ImR * (R0 * (g1 + g2) + (Y1 + Y2))
    um = inv_IpR * (R0 * (g2 - g1) + (Y1 - Y2))
    a1 = mp.mpf("0.5") * (up + um)
    a2 = mp.mpf("0.5") * (up - um)

    def combine(av, c0):
        at = [c0 * Mc[0][j] for j in range(16)]
        for i, n in enumerate(m.F_NODES):
            cn, dn = av[2 * i], av[2 * i + 1]
            for j in range(16):
                at[j] += cn * Mc[n][j] + dn * Md[n][j]
        return at

    a1H, a2H = combine(a1, c10), combine(a2, c10)
    a1h = [C1 * V_atoms[j] for j in range(16)]
    a2h = [C2 * V_atoms[j] for j in range(16)]

    def evalLJ(s):
        s = mp.mpf(s)
        d1H, h1H = m.eval_atomic_direct_and_hat(s, a1H, H, h)
        d2H, h2H = m.eval_atomic_direct_and_hat(s, a2H, H, h)
        d1h, h1h = m.eval_atomic_direct_and_hat(s, a1h, h, h)
        d2h, h2h = m.eval_atomic_direct_and_hat(s, a2h, h, h)
        J1 = (d1H + d1h) + (h2H + h2h)
        J2 = (d2H + d2h) + (h1H + h1h)
        eh = mp.exp(mp.pi * h * s)
        Ws, _ = m.W_short_and_deriv(s, Cp, Cn)
        JH = eh * Ws + J2
        if s == 0:
            return J1, J2, None, JH
        Vs, _ = m.V_short_and_deriv(s, Cp, Cn)
        return J1, J2, eh * Vs - J1, JH

    def f_LJ(s):
        """Real-space magic function f_LJ = V_long(s) + F_1(s), s=(r/a*)^2."""
        s = mp.mpf(s)
        J1, _, _, _ = evalLJ(s)
        Vl, _ = m.V_long_and_deriv(s, Cp, Cn)
        return Vl + J1 * mp.exp(-mp.pi * h * s)

    return {
        "evalLJ": evalLJ, "f_LJ": f_LJ, "P_val": m.P_val,
        "a_star": const["a_star"], "e_tri": const["e_tri"],
        "absC1": -C1, "h": h,
    }


# ----------------------------------------------------------------------------
# 1D exact degree-13 band-limited magic function (mirrors script 09).
# ----------------------------------------------------------------------------
def build_1d():
    z6, z12 = mp.zeta(6), mp.zeta(12)
    a1 = mp.power(z12 / z6, mp.mpf(1) / 6)
    eZ = -(z6 ** 2) / z12
    c0 = -2 * eZ
    A12, A6 = mp.power(a1, -12), 2 * mp.power(a1, -6)

    def V(x):
        return A12 * x**-12 - A6 * x**-6

    def Vp(x):
        return -12 * A12 * x**-13 + 6 * A6 * x**-7

    def cos_sum(two_m, k):
        mm = two_m // 2
        return ((-1) ** (mm - 1)) * (2 * mp.pi) ** two_m / (2 * mp.factorial(two_m)) * mp.bernpoly(two_m, k)

    def sin_sum(two_m1, k):
        mm = (two_m1 - 1) // 2
        return ((-1) ** (mm - 1)) * (2 * mp.pi) ** two_m1 / (2 * mp.factorial(two_m1)) * mp.bernpoly(two_m1, k)

    def F_hat_1d(k):
        c_part = c0 + 2 * (A12 * cos_sum(12, k) - A6 * cos_sum(6, k))
        s_part = -12 * A12 * sin_sum(13, k) + 6 * A6 * sin_sum(7, k)
        return (1 - k) * c_part - (1 / mp.pi) * s_part

    def R_1d(x):
        # Exact closed form proved unconditionally in Lean (LJ1DExactZeroGap.F1D_gap_exact):
        # V_LJ(a_1^* |x|) - F_1D(x) = sin^2(pi x) * u^4 * gapAmplitude(u), u = 1 / (2 pi x).
        u = 1 / (2 * mp.pi * x)
        u2 = u * u
        amp = (mp.mpf(2882880) / 477481) * (
            142 + u2 * (8105 + u2 * (346080 + u2 * (10810800 + u2 * (216216000 + u2 * 2594592000))))
        )
        return (mp.sin(mp.pi * x) ** 2) * (u2 * u2) * amp

    # Exact fourth-order asymptotic constant |C4| = 25585560 / (477481 * pi^2) = 5.429240584...
    C4 = mp.mpf(25585560) / (477481 * mp.pi**2)
    return {"F_hat_1d": F_hat_1d, "R_1d": R_1d, "C4": C4}


def _panel_tag(ax, text):
    ax.text(-0.085, 1.045, text, transform=ax.transAxes, fontsize=13,
            fontweight="bold", va="bottom", ha="left")


def save_figure(fig, stem):
    pdf = os.path.join(FIGDIR, stem + ".pdf")
    png = os.path.join(FIGDIR, stem + ".png")
    fig.savefig(pdf)
    fig.savefig(png, dpi=300)
    plt.close(fig)
    return pdf, png


# ----------------------------------------------------------------------------
# FIGURE 1 : zero-gap atomic certificate.
# ----------------------------------------------------------------------------
def figure1(E):
    evalLJ, P_val, absC1 = E["evalLJ"], E["P_val"], float(E["absC1"])
    fig, (axa, axb) = plt.subplots(1, 2, figsize=(11, 4.3), constrained_layout=True)

    # --- (a) divided remainders J_R, J_H and asymptotic barrier |C1| P(s) ---
    s_grid = np.linspace(0.02, 36.0, 760)
    JR, JH, BAR = [], [], []
    for sv in s_grid:
        _, _, jr, jh = evalLJ(sv)
        JR.append(float(jr))
        JH.append(float(jh))
        BAR.append(absC1 * float(P_val(mp.mpf(sv))))
    floor = 1e-4
    JR = np.clip(np.array(JR), floor * 0.3, None)
    JH = np.clip(np.array(JH), floor * 0.3, None)
    BAR = np.clip(np.array(BAR), floor * 0.3, None)

    for nd in NODES36:
        axa.axvline(nd, color=SHELL, lw=0.7, ls=(0, (1, 2)), zorder=0)
    axa.plot(s_grid, BAR, color=C_GREEN, lw=1.7, ls=(0, (4, 2)),
             label=r"asymptotic barrier $|C_1|\,P(s)=0.11660\,P(s)$", zorder=6)
    axa.plot(s_grid, JR, color=C_BLUE, lw=2.0,
             label=r"finite-block primal $\widetilde{J}_R(s)$", zorder=4)
    axa.plot(s_grid, JH, color=C_VERM, lw=1.7, alpha=0.95,
             label=r"finite-block dual $\widetilde{J}_H(s)$", zorder=3)
    axa.axvspan(14.5, 36, color=C_GREEN, alpha=0.06, zorder=0)
    axa.annotate(r"convergence to $|C_1|\,P(s)$ for $s\geq 14.5$",
                 xy=(24, 4.0), xytext=(16.5, 42), fontsize=8.6, color=MUTED,
                 ha="left", arrowprops=dict(arrowstyle="->", color=MUTED, lw=0.9))
    axa.set_yscale("log")
    axa.set_xlim(0, 36)
    axa.set_ylim(1e-4, 1e2)
    axa.set_xlabel(r"radial variable $s=(r/a^{\!*})^2$  (A$_2$ squared shell index)")
    axa.set_ylabel(r"divided remainder / barrier")
    axa.set_xticks([0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31, 36])
    axa.tick_params(axis="x", labelsize=7.4)
    axa.set_title("Modulo-36 divided remainders and asymptotic barrier", pad=8)
    axa.legend(loc="lower right", handlelength=2.4)
    _panel_tag(axa, "(a)")

    # --- (b) interval-certified safety ratios across (0, inf) ---
    cert = load_json("19_phase1a_rigorous_iv_certificate.json")
    regions = [(0.012, 0.04, cert["origin_004"]["ratio"], "origin")]
    for hc in cert["half_cells"]:
        lo, hi = hc["seg"].strip("[]").split(",")
        regions.append((float(lo), float(hi), hc["ratio"], "cell"))
    regions.append((14.5, 23.0, cert["tail_145_23"]["ratio"], "tail"))
    regions.append((23.0, 44.0, cert["tail_23_inf"]["ratio"], "inftail"))
    gmin = cert["global_min_safety_ratio"]

    axb.axhline(1.0, color=C_VERM, lw=1.6, ls=(0, (5, 2)), zorder=2,
                label=r"unity threshold $1.0\times$ (positivity boundary)")
    axb.axhline(gmin, color=MUTED, lw=1.0, ls=(0, (1, 2)), zorder=2)
    for lo, hi, ratio, kind in regions:
        is_min = abs(ratio - gmin) < 1e-6
        col = C_ORANGE if is_min else C_BLUE
        axb.plot([lo, hi], [ratio, ratio], "-", color=col, lw=3.2, zorder=5,
                 solid_capstyle="butt")
    # vertical connectors between successive region levels (step look)
    for k in range(len(regions) - 1):
        x = regions[k + 1][0]
        y0, y1 = regions[k][2], regions[k + 1][2]
        col = C_BLUE
        axb.vlines(x, min(y0, y1), max(y0, y1), color=col, lw=0.8, alpha=0.5, zorder=3)
    axb.annotate(r"unbounded tail $[23,\infty)$: $5.74\times$", xy=(30, 5.74),
                 xytext=(1.6, 48), fontsize=8.4, color=C_BLUE, ha="left",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.85),
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=0.9))
    axb.annotate(r"$\to\infty$", xy=(43, 5.74), xytext=(28, 12.5), fontsize=8.8,
                 color=C_BLUE, ha="left",
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=1.0))
    axb.annotate(r"origin slope $(0,0.04]$: $157.9\times$", xy=(0.03, 157.91),
                 xytext=(0.055, 62), fontsize=8.4, color=C_BLUE, ha="left",
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=0.9))
    axb.annotate(r"global minimum $1.593\times$ on $[14.5,23)$", xy=(18.5, gmin),
                 xytext=(0.055, 1.95), fontsize=8.4, color=C_ORANGE, ha="left",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.85),
                 arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.0))
    axb.set_xscale("log")
    axb.set_yscale("log")
    axb.set_xlim(0.012, 44)
    axb.set_ylim(0.8, 700)
    axb.set_xlabel(r"radial variable $s=(r/a^{\!*})^2$")
    axb.set_ylabel(r"certified safety ratio  (lower bound $/$ tail bound)")
    axb.set_title("55-digit (186-bit) interval-certified safety ratios across $(0,\\infty)$", pad=8)
    axb.legend(loc="upper center", handlelength=2.4)
    _panel_tag(axb, "(b)")

    return save_figure(fig, "fig1_zero_gap_atomic_certificate")


# ----------------------------------------------------------------------------
# FIGURE 2 : magic function and dual shells.
# ----------------------------------------------------------------------------
def figure2(E):
    evalLJ, f_LJ = E["evalLJ"], E["f_LJ"]
    ast = float(E["a_star"])
    hval = E["h"]
    fig, (axa, axb) = plt.subplots(1, 2, figsize=(11, 4.3), constrained_layout=True)

    # --- (a) real-space tangency f_LJ(r) <= V_LJ(r) ---
    r = np.linspace(0.85, 3.2, 520)
    VLJ = r**-12.0 - 2.0 * r**-6.0
    fLJ = np.array([float(f_LJ((rr / ast) ** 2)) for rr in r])
    shells_q = [1, 3, 4, 7, 9]
    for q in shells_q:
        axa.axvline(ast * np.sqrt(q), color=SHELL, lw=0.7, ls=(0, (1, 2)), zorder=0)
    axa.plot(r, VLJ, color=C_BLUE, lw=2.2,
             label=r"$(12,6)$ potential $V_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}$", zorder=4)
    axa.plot(r, fLJ, color=C_VERM, lw=1.8, ls=(0, (5, 2)),
             label=r"magic minorant $f_{\mathrm{LJ}}(r)=V_{\mathrm{long}}+\mathcal{F}_1$", zorder=5)
    axa.axhline(0, color=MUTED, lw=0.8, alpha=0.6)
    axa.set_xlim(0.85, 3.2)
    axa.set_ylim(-1.15, 1.6)
    axa.set_xlabel(r"interparticle distance $r$  (units of $r_{\min}=2^{1/6}\sigma$)")
    axa.set_ylabel(r"pair energy")
    axa.set_title(r"Real-space tangency $f_{\mathrm{LJ}}(r)\leq V_{\mathrm{LJ}}(r)$", pad=8)
    axa.legend(loc="lower right", handlelength=2.4)
    axa.text(1.06, -1.12, r"$a^{\!*}A_2$ shells $q=1,3,4,7,9$", fontsize=8.0,
             color=MUTED, ha="left", va="bottom")
    _panel_tag(axa, "(a)")

    # inset: nonnegative remainder with double zeros at shells
    axai = axa.inset_axes([0.33, 0.47, 0.46, 0.47])
    ri = np.linspace(0.9, 3.15, 420)
    rem = []
    for rr in ri:
        s = mp.mpf(rr) ** 2 / mp.mpf(ast) ** 2
        _, _, jr, _ = evalLJ(s)
        rem.append(float(jr * mp.exp(-mp.pi * hval * s)))
    rem = np.clip(np.array(rem), 1e-12, None)
    for q in shells_q:
        axai.axvline(ast * np.sqrt(q), color=SHELL, lw=0.6, ls=(0, (1, 2)))
    axai.plot(ri, rem, color=C_GREEN, lw=1.5)
    axai.set_yscale("log")
    axai.set_ylim(1e-10, 2e0)
    axai.set_xlim(0.9, 3.15)
    axai.tick_params(labelsize=6.8)
    axai.set_title(r"$V_{\mathrm{LJ}}(r)-f_{\mathrm{LJ}}(r)\geq 0$", fontsize=8.0, pad=2)
    axai.grid(True, which="both", alpha=0.4)

    # --- (b) dual-space nonnegativity f_LJ_hat(k) >= 0 ---
    k = np.linspace(0.0, 4.5, 520)
    fhat = []
    for kk in k:
        s = mp.mpf(kk) ** 2
        _, _, _, jh = evalLJ(s)
        fhat.append(float(jh * mp.exp(-mp.pi * hval * s)))
    fhat = np.array(fhat)
    dual_q = [1, 3, 4, 7, 9, 12, 13, 16]
    for q in dual_q:
        axb.axvline(np.sqrt(q), color=SHELL, lw=0.7, ls=(0, (1, 2)), zorder=0)
    axb.axhline(0, color=MUTED, lw=0.9, zorder=1)
    axb.plot(k, fhat, color=C_PURPLE, lw=2.1,
             label=r"$\widehat{f_{\mathrm{LJ}}}(k)\geq 0$", zorder=4)
    axb.plot([0], [fhat[0]], "o", color=C_PURPLE, ms=7, mec="white", mew=1.0, zorder=6)
    axb.annotate(r"$\widehat{f_{\mathrm{LJ}}}(0)=0$ (exact)" "\n" r"(positive curvature in $k$)",
                 xy=(0.0, 0.0), xytext=(0.82, 1.55), fontsize=8.4, color=MUTED, ha="left",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.85),
                 arrowprops=dict(arrowstyle="->", color=MUTED, lw=0.9))
    axb.set_xlim(0, 4.5)
    axb.set_ylim(-0.6, max(fhat) * 1.12)
    axb.set_xlabel(r"dual radius $k=\sqrt{s}$  (units of first dual shell $k_1=1/(ba^{\!*})=1.1661$)")
    axb.set_ylabel(r"radial Fourier transform $\widehat{f_{\mathrm{LJ}}}(k)$")
    axb.set_title(r"Dual-space nonnegativity $\widehat{f_{\mathrm{LJ}}}(k)\geq 0$", pad=8)
    axb.legend(loc="upper left", handlelength=2.0)
    _panel_tag(axb, "(b)")

    # inset: log-scale dual double zeros up to q=16
    axbi = axb.inset_axes([0.46, 0.5, 0.5, 0.44])
    ki = np.linspace(0.05, 4.2, 460)
    fhi = []
    for kk in ki:
        s = mp.mpf(kk) ** 2
        _, _, _, jh = evalLJ(s)
        fhi.append(float(jh * mp.exp(-mp.pi * hval * s)))
    fhi = np.clip(np.array(fhi), 1e-11, None)
    for q in dual_q:
        axbi.axvline(np.sqrt(q), color=SHELL, lw=0.6, ls=(0, (1, 2)))
    axbi.plot(ki, fhi, color=C_PURPLE, lw=1.4)
    axbi.set_yscale("log")
    axbi.set_ylim(1e-9, 1e1)
    axbi.set_xlim(0.05, 4.2)
    axbi.tick_params(labelsize=6.8)
    axbi.set_title(r"double zeros on $(a^{\!*}A_2)^{\!*}$ shells", fontsize=8.0, pad=2)
    axbi.grid(True, which="both", alpha=0.4)

    return save_figure(fig, "fig2_magic_function_and_dual_shells")


# ----------------------------------------------------------------------------
# FIGURE 3 : energy landscape and routes.
# ----------------------------------------------------------------------------
def figure3(E):
    base = load_json("01_baselines_and_defects.json")["competitors_2D"]
    fig, (axa, axb) = plt.subplots(1, 2, figsize=(11, 4.3), constrained_layout=True)
    axa.grid(axis="x")

    # --- (a) competing structures (energy excess above triangular optimum) ---
    comp = [
        ("triangular $A_2$ (optimum)", base["triangular_A2"]["gap_to_A2"], C_GREEN),
        (r"elongated-tri. $3^3\!.4^2$", base["elongated_tri_3342"]["gap_to_A2"], C_BLUE),
        (r"snub-square $3^2\!.4.3.4$", base["snub_square_32434"]["gap_to_A2"], C_BLUE),
        (r"square $\mathbb{Z}^2$", base["square_Z2"]["gap_to_A2"], C_BLUE),
        ("kagome", base["kagome"]["gap_to_A2"], C_BLUE),
        ("honeycomb", base["honeycomb"]["gap_to_A2"], C_BLUE),
    ]
    comp_sorted = sorted(comp, key=lambda t: t[1])
    labels = [c[0] for c in comp_sorted]
    gaps = [c[1] for c in comp_sorted]
    cols = [c[2] for c in comp_sorted]
    ypos = np.arange(len(comp_sorted))[::-1]
    axa.barh(ypos, gaps, color=cols, height=0.62, zorder=3, edgecolor="white", linewidth=0.8)
    for yp, g in zip(ypos, gaps):
        if g < 1e-9:
            axa.text(0.02, yp, "  $0$ (certified)", va="center", ha="left",
                     fontsize=8.6, color=C_GREEN, fontweight="bold")
        else:
            axa.text(g + 0.03, yp, f"$+{g:.3f}$", va="center", ha="left", fontsize=8.8, color=INK)
    axa.set_yticks(ypos)
    axa.set_yticklabels(labels, fontsize=9.2)
    axa.set_xlim(0, 1.78)
    axa.set_xlabel(r"energy excess above $e_{\mathrm{tri}}=-3.38212$  (per particle)")
    axa.set_title("Competing 2D periodic structures and defects", pad=8)
    _panel_tag(axa, "(a)")

    # inset: finite-basis LP gap convergence down to the exact atomic certificate
    axai = axa.inset_axes([0.46, 0.5, 0.5, 0.44])
    runs = load_json("05_certified_2d_lj_magic_function.json")["runs"]
    nlag = [r["n_lag"] for r in runs]
    lpgap = [r["gap_e_tri_minus_LB"] for r in runs]
    atomic_gap = abs(float(load_json("17_phase1a_exact_mod36_lj_zero_gap.json")["gap_finite_block"]))
    axai.plot(nlag, lpgap, "o-", color=C_ORANGE, lw=1.6, ms=5, mec="white", mew=0.8,
              label="Laguerre LP gap")
    axai.plot([64], [atomic_gap], "D", color=C_GREEN, ms=7, mec="white", mew=0.8,
              label="atomic certificate")
    axai.annotate("exact $0$\n(modulo-36)", xy=(64, atomic_gap), xytext=(46, 1e-13),
                  fontsize=7.0, color=C_GREEN, ha="center",
                  arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=0.8))
    axai.set_yscale("log")
    axai.set_ylim(1e-20, 1e-3)
    axai.set_xlim(20, 68)
    axai.set_xlabel(r"basis size $n_{\mathrm{lag}}$", fontsize=7.6)
    axai.set_ylabel(r"$e_{\mathrm{tri}}-$LB", fontsize=7.6)
    axai.tick_params(labelsize=6.8)
    axai.set_title("finite-basis LP convergence", fontsize=8.0, pad=2)
    axai.legend(loc="lower left", fontsize=6.4, handlelength=1.6)
    axai.grid(True, which="both", alpha=0.4)

    # --- (b) fixed-density phase diagram and Maxwell coexistence plateau ---
    curve = load_json("04_fourier_lp_minorant.json")["2D_12_6_rho_curve"]
    rho = np.array([c["rho"] for c in curve])
    eA2 = np.array([c["e_A2_rho"] for c in curve])
    lpb = np.array([c["lp_bound"] for c in curve])
    rho_star = load_json("01_baselines_and_defects.json")["2D_A2_exact"]["rho_star"]
    e_tri = float(E["e_tri"])

    axb.plot(rho, eA2, "o-", color=C_BLUE, lw=2.0, ms=4.5, mec="white", mew=0.7,
             label=r"$A_2$ solid branch $e_{A_2}(\rho)$", zorder=4)
    axb.plot(rho, lpb, "s--", color=C_VERM, lw=1.8, ms=4.2, mec="white", mew=0.7,
             label=r"finite-basis Fourier LP output (numerical)", zorder=5)
    axb.axhline(e_tri, color=C_GREEN, lw=1.3, ls=(0, (4, 2)), zorder=2)
    axb.axvspan(rho[0], rho_star, color=C_GREEN, alpha=0.07, zorder=0)
    axb.axvline(rho_star, color=MUTED, lw=1.0, ls=(0, (1, 2)), zorder=2)
    axb.plot([rho_star], [e_tri], "*", color=C_GREEN, ms=15, mec=INK, mew=0.6, zorder=7)
    axb.annotate(r"$\rho^{\!*}=1.1777,\ e_{\mathrm{tri}}=-3.38212$",
                 xy=(rho_star, e_tri), xytext=(0.84, -1.15), fontsize=8.4, color=INK, ha="left",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88),
                 arrowprops=dict(arrowstyle="->", color=MUTED, lw=0.9))
    axb.text(0.815, e_tri - 0.3, r"gas$-$solid coexistence plateau ($\rho<\rho^{\!*}$)",
             fontsize=8.4, color=C_GREEN, ha="left", va="top")
    axb.set_xlim(0.8, 1.55)
    axb.set_ylim(-3.9, 1.3)
    axb.set_xlabel(r"number density $\rho$")
    axb.set_ylabel(r"ground-state energy per particle")
    axb.set_title("Fixed-density phase diagram and Maxwell plateau", pad=8)
    axb.legend(loc="upper left", handlelength=2.4)
    _panel_tag(axb, "(b)")

    return save_figure(fig, "fig3_energy_landscape_and_routes")


# ----------------------------------------------------------------------------
# FIGURE 4 : 1D exact magic function and (2m,m) universality.
# ----------------------------------------------------------------------------
def figure4(D):
    F_hat_1d, R_1d, C4 = D["F_hat_1d"], D["R_1d"], float(D["C4"])
    fig, (axa, axb) = plt.subplots(1, 2, figsize=(11, 4.3), constrained_layout=True)

    # --- (a) 1D exact degree-13 Bernoulli-polynomial magic function ---
    kk = np.linspace(0.0, 1.0, 400)
    fh = np.array([float(F_hat_1d(mp.mpf(x))) for x in kk])
    axa.axhline(0, color=MUTED, lw=0.9)
    axa.fill_between(kk, 0, fh, color=C_BLUE, alpha=0.12, zorder=2)
    axa.plot(kk, fh, color=C_BLUE, lw=2.3,
             label=r"$\widehat{F}_{\mathrm{1D}}(k)=k^2(1-k)^3\,Q_8(k)$", zorder=4)
    axa.plot([0, 1], [0, 0], "o", color=C_BLUE, ms=7, mec="white", mew=1.0, zorder=6)
    axa.set_xlim(-0.02, 1.08)
    axa.set_ylim(-0.04 * max(fh), max(fh) * 1.48)
    axa.set_xlabel(r"dual variable $k$")
    axa.set_ylabel(r"$\widehat{F}_{\mathrm{1D}}(k)$")
    axa.set_title("1D exact degree-13 band-limited magic function", pad=8)
    axa.text(0.68, max(fh) * 0.42, "strictly $>0$ on $(0,1)$,\n" r"$\equiv 0$ for $|k|\geq 1$",
             fontsize=8.6, color=MUTED, ha="left", va="center")
    axa.legend(loc="lower center", handlelength=2.0)
    _panel_tag(axa, "(a)")

    # inset: remainder R_1D(x) and its sin^2 / x^4 envelope
    axai = axa.inset_axes([0.52, 0.54, 0.45, 0.41])
    xs = np.arange(0.5, 6.001, 0.015)
    xs = xs[np.abs(xs - np.round(xs)) > 1e-6]
    rr = np.array([float(R_1d(mp.mpf(x))) for x in xs])
    rr = np.clip(rr, 1e-9, None)
    env = C4 * np.sin(np.pi * xs) ** 2 / (np.pi ** 2 * xs ** 4)
    env = np.clip(env, 1e-9, None)
    axai.plot(xs, rr, color=C_GREEN, lw=1.4, label=r"$R_{\mathrm{1D}}(x)$")
    axai.plot(xs, env, color=C_VERM, lw=1.2, ls=(0, (4, 2)),
              label=r"$\dfrac{|C_4|\sin^2\!\pi x}{\pi^2 x^4}$")
    axai.set_yscale("log")
    axai.set_xlim(0.5, 6)
    axai.set_ylim(1e-7, 2e0)
    axai.tick_params(labelsize=6.8)
    axai.set_title(r"$R_{\mathrm{1D}}(x)=V_{\mathrm{LJ}}(a_1^{\!*}x)-F_{\mathrm{1D}}(x)$",
                   fontsize=7.6, pad=2)
    axai.legend(loc="upper right", fontsize=6.6, handlelength=1.6)
    axai.grid(True, which="both", alpha=0.4)

    # --- (b) (2m,m) family positivity vs Theil's Delaunay threshold ---
    fam = load_json("20_phase1a_2m_m_family.json")["family"]
    m_c2 = [r["m"] for r in fam]
    c2 = [r["C2"] for r in fam]
    theil = load_json("02_theil_delaunay_analysis.json")["pressure_compensated_triangle"]
    th_map = {r["m"]: r["f_flat_112_excess"] for r in theil}
    m_th = [6, 7, 8, 10]
    th = [th_map[m] for m in m_th]

    axb.axhline(0, color=INK, lw=1.1, zorder=3)
    axb.axhspan(-0.16, 0, color=C_VERM, alpha=0.06, zorder=0)
    axb.plot(m_c2, c2, "o-", color=C_GREEN, lw=2.1, ms=7, mec="white", mew=0.8,
             label=r"finite-block atomic barrier $C_2(m)>0$", zorder=5)
    axb.plot(m_th, th, "s--", color=C_PURPLE, lw=1.9, ms=6.5, mec="white", mew=0.8,
             label=r"Theil Delaunay excess $\Delta f_{\mu^{\!*}}(1,1,2)$", zorder=5)
    axb.plot([6], [th_map[6]], "X", color=C_VERM, ms=12, mec=INK, mew=0.6, zorder=6)
    axb.annotate(r"Theil fails at $m=6$:  $-0.1027<0$", xy=(6, th_map[6]),
                 xytext=(6.1, -0.085), fontsize=8.6, color=C_VERM, ha="left",
                 arrowprops=dict(arrowstyle="->", color=C_VERM, lw=0.9))
    axb.annotate("positive finite-block\n" r"barrier down to $m=4$", xy=(4, c2[0]),
                 xytext=(4.15, 0.26), fontsize=8.4, color=C_GREEN, ha="left",
                 arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=0.9))
    axb.set_xlim(3.5, 10.5)
    axb.set_ylim(-0.16, 0.54)
    axb.set_xticks([4, 5, 6, 7, 8, 10])
    axb.set_xlabel(r"potential family index $m$  (exponents $(2m,m)$)")
    axb.set_ylabel(r"positivity margin")
    axb.set_title(r"$(2m,m)$ finite-block barrier $C_2(m)$ vs Delaunay excess", pad=8)
    axb.legend(loc="upper left", handlelength=2.2)
    _panel_tag(axb, "(b)")

    return save_figure(fig, "fig4_1d_and_2m_m_universality")


def main():
    t0 = time.time()
    print("Reconstructing modulo-36 atomic magic-function evaluator ...", flush=True)
    E = build_magic_evaluator()
    print("Building 1D exact magic function ...", flush=True)
    D = build_1d()
    print(f"  1D envelope constant |C_4| = {float(D['C4']):.6f}", flush=True)

    outputs = []
    for name, fn, arg in [("figure1", figure1, E), ("figure2", figure2, E),
                          ("figure3", figure3, E), ("figure4", figure4, D)]:
        print(f"Rendering {name} ...", flush=True)
        pdf, png = fn(arg)
        outputs.append((pdf, png))

    print(f"\nDone in {time.time() - t0:.1f}s. Generated figures:", flush=True)
    for pdf, png in outputs:
        for p in (pdf, png):
            sz = os.path.getsize(p)
            print(f"  {os.path.relpath(p, BASE):58s}  {sz/1024:8.1f} KiB", flush=True)


if __name__ == "__main__":
    main()
