#!/usr/bin/env python3
"""
Generate 9 publication-grade vector PDF figures for the manuscript
strictly from verified experimental JSON logs (exp1, exp2, exp5, exp6, exp7, exp8, exp9, exp10, exp11, exp12).

Pure CPU, Python -B, zero GPU/Slurm.
Supports `--only fig9` (or any fig1..fig9) with lazy JSON loading.
"""
import argparse
import json
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import LogLocator, NullFormatter

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LOG_DIR = os.path.join(BASE, "logs")
FIG_DIR = os.path.join(BASE, "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)

# Clean publication matplotlib style
plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.6,
    "lines.markersize": 5.2,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "mathtext.fontset": "cm",
})

# Colorblind-safe academic palette
C_BLUE = "#0072B2"
C_RED = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_ORANGE = "#E69F00"
C_DARK = "#222222"
C_GRAY = "#666666"


def load_json(name: str):
    with open(os.path.join(LOG_DIR, name), "r", encoding="utf-8") as f:
        return json.load(f)


def make_fig1(exp1):
    """
    Figure 1 (2 panels):
      (a) 3D Torus T^3 Weyl Essential Spectrum Band [2 min rho, 2 max rho] vs S_v spectrum
          and cutoff convergence of ||A_v^{-1}|| (M = 5, 7, 9 -> 125, 343, 729 3D plane waves).
      (b) 14-order-of-magnitude min rho -> 0 blow-up law: ||A_v^{-1}|| and ||S_v^{-1}|| vs (2 min rho)^{-1}.
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.7))

    # Panel (a): M=9 (729 plane waves) Weyl band comparison across all 4 3D configs
    p1 = [r for r in exp1["part1_weyl_and_convergence"] if r["M"] == 9]
    labels = ["Smooth\n($N=1$)", "Smooth\n($N=4$)", "Coulomb\n($N=1$)", "Coulomb\n($N=4$)"]
    x = np.arange(len(p1))

    for i, r in enumerate(p1):
        # Shaded Weyl essential spectrum band [2 min rho, 2 max rho]
        ax1.fill_between(
            [i - 0.28, i + 0.28],
            [r["two_rho_min"], r["two_rho_min"]],
            [r["two_rho_max"], r["two_rho_max"]],
            color=C_BLUE,
            alpha=0.22,
            edgecolor=C_BLUE,
            linewidth=1.0,
            label=r"Weyl band $[2\min\rho,\, 2\max\rho]$" if i == 0 else None,
        )
        # IQR / 10%-90% quantile bar of S_v
        ax1.plot(
            [i, i],
            [r["S_q10"], r["S_q90"]],
            color=C_DARK,
            linewidth=3.2,
            solid_capstyle="round",
            label=r"10%–90% quantiles of $\sigma(S_v)$" if i == 0 else None,
        )
        # Full range min to max
        ax1.plot(
            [i, i],
            [r["S_lambda_min"], r["S_lambda_max"]],
            color=C_DARK,
            linewidth=0.9,
            linestyle="-",
        )
        ax1.scatter(
            [i], [r["S_q50"]], color="white", edgecolor=C_DARK, s=28, zorder=5,
            label=r"Median $\lambda_{50}(S_v)$" if i == 0 else None,
        )
        ax1.scatter(
            [i], [r["S_lambda_min"]], color=C_RED, marker="v", s=34, zorder=6,
            label=r"Bottom $\lambda_{\min}(S_v) \leq 2\min\rho$" if i == 0 else None,
        )
        ax1.scatter(
            [i], [r["S_lambda_max"]], color=C_ORANGE, marker="^", s=30, zorder=6,
            label=r"Top $\lambda_{\max}(S_v)$" if i == 0 else None,
        )
        pct = 100.0 * r["frac_in_weyl_band"]
        ax1.text(
            i, r["two_rho_min"] * 0.42, f"{pct:.1f}%*", ha="center", va="top",
            fontsize=8.0, color=C_BLUE, fontweight="bold"
        )

    ax1.set_yscale("log")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_ylabel(r"Spectrum of $S_v = (-\frac{1}{2}\Delta)^{1/2}(-\chi_v)(-\frac{1}{2}\Delta)^{1/2}$")
    ax1.set_ylim(2e-5, 45.0)
    ax1.set_title(r"(a) 3D Weyl Essential Spectrum on $\mathbb{T}^3$ ($N_{\mathrm{PW}}=729$)")
    ax1.text(3.38, 2.6e-5, r"*5%-padded ext. band", ha="right", va="bottom", fontsize=6.7, color=C_BLUE)
    ax1.grid(True, which="major", axis="y", linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.3)

    # Panel (b): 14-order-of-magnitude blow-up law
    p2 = exp1["part2_r3_tail_blowup"]
    inv_2rmin = np.array([1.0 / r["two_rho_min"] for r in p2])
    inv_A = np.array([r["inv_A_norm"] for r in p2])
    inv_S = np.array([r["inv_S_norm"] for r in p2])
    strengths = [r["strength"] for r in p2]

    xref = np.logspace(1.8, 16.8, 200)
    ax2.loglog(xref, xref, "--", color=C_GRAY, linewidth=1.1, label=r"Exact Weyl bound $(2\min\rho)^{-1}$")
    ax2.loglog(inv_2rmin, inv_A, "o-", color=C_RED, label=r"$\|A_v^{-1}\|_{L^2_0 \to L^2_0}$")
    ax2.loglog(inv_2rmin, inv_S, "s--", color=C_BLUE, alpha=0.85, label=r"$\|S_v^{-1}\|_{L^2_0 \to L^2_0} = \lambda_{\min}(S_v)^{-1}$")

    # Shade resolved vs basis-floor regime
    ax2.axvspan(1e1, 3e6, color=C_GREEN, alpha=0.07)
    ax2.text(1.8e2, 4e13, "Resolved regime\n" + r"($1.02\times$–$1.47\times$ bound)", fontsize=7.6, color=C_GREEN)
    ax2.text(3e8, 2e13, "Finite-$M$ basis\nresolution floor", fontsize=7.6, color=C_GRAY)

    for xv, yv, s in zip(inv_2rmin, inv_A, strengths):
        if s in (0.5, 4.0, 16.0):
            if s == 16.0:
                tx, ty = xv * 0.04, yv * 0.25
            elif s == 4.0:
                tx, ty = xv * 0.18, yv * 5.0
            else:
                tx, ty = xv * 0.55, yv * 8.0
            ax2.annotate(f"$V_0={s:.1f}$", xy=(xv, yv), xytext=(tx, ty),
                         fontsize=7.6, color=C_DARK,
                         arrowprops=dict(arrowstyle="->", lw=0.6, color=C_GRAY))

    ax2.set_xlabel(r"Inverse Weyl band bottom $(2\min_{\mathbb{T}^3}\rho_v)^{-1}$")
    ax2.set_ylabel(r"Stability constant $\|A_v^{-1}\|,\; \|S_v^{-1}\|$")
    ax2.set_xlim(5e1, 6e16)
    ax2.set_ylim(5e1, 6e16)
    ax2.set_title(r"(b) 14-Decade $\min\rho \to 0$ Instability Scaling ($\mathbb{R}^3$ Mechanism)")
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.5)

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig1_weyl_band_and_blowup.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def make_fig2(exp1, exp5, exp7):
    """
    Figure 2 (2 panels):
      (a) Full-CI 3D Interacting 2e Coulomb on T^3 (exp5): ||(A_v^lambda)^{-1}|| & (2 min rho)^{-1}
          vs coupling lambda = 0, 1.0, 2.5 across cutoffs E_cut = 2, 3, 4 (100% Weyl containment).
      (b) Nonlinear 3D Coulomb Newton Inversion (exp1 Part 3) + H^2_0-Moreau-Yosida O(eps) rate (exp7 Part B).
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.7))

    # Panel (a): Interacting 3D Coulomb Full-CI
    rows5 = exp5["interacting_3d_coulomb_2e"]
    lams = [0.0, 1.0, 2.5]
    colors = {2: C_ORANGE, 3: C_BLUE, 4: C_RED}
    markers = {2: "^", 3: "s", 4: "o"}
    for ecut in [2, 3, 4]:
        sub = [r for r in rows5 if r["E_cut"] == ecut]
        sub.sort(key=lambda r: r["lambda_ee"])
        xs = [r["lambda_ee"] for r in sub]
        ys = [r["inv_A_norm"] for r in sub]
        dim = sub[0]["dim_2e_singlet"]
        ax1.plot(xs, ys, marker=markers[ecut], color=colors[ecut],
                 label=rf"$\|(A_v^\lambda)^{{-1}}\|$ ($E_{{\rm cut}}={ecut}$, $\dim={dim}$)")
    # Also plot Weyl lower bound (2 min rho)^{-1} for E_cut = 4
    sub4 = sorted([r for r in rows5 if r["E_cut"] == 4], key=lambda r: r["lambda_ee"])
    ax1.plot([r["lambda_ee"] for r in sub4], [1.0 / r["two_rho_min"] for r in sub4],
             "k--", linewidth=1.2, label=r"Weyl lower bound $(2\min\rho)^{-1}$ ($E_{\rm cut}=4$)")

    ax1.annotate(
        "$2.31\\times$ sharper stability\n($n_{\\mathrm{nat}}: 2.00 \\to 1.89$, 100% ext. band)",
        xy=(2.5, 128.3), xytext=(1.05, 225.0),
        fontsize=7.6, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#FFF8EB", edgecolor=C_ORANGE, lw=0.7),
        arrowprops=dict(arrowstyle="->", color=C_RED, lw=0.9),
    )
    ax1.set_xlabel(r"3D Coulomb repulsion coupling $\lambda$")
    ax1.set_ylabel(r"Stability constant $\|(A_v^\lambda)^{-1}\|_{L^2_0 \to L^2_0}$")
    ax1.set_xticks(lams)
    ax1.set_ylim(90, 345)
    ax1.set_title(r"(a) Full-CI 3D Interacting Coulomb ($N=2$ Singlet on $\mathbb{T}^3$)")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.3)

    # Panel (b): H^2_0-Moreau-Yosida O(eps) convergence on 3D Coulomb T^3 (exp7 Part B)
    my = exp7["partB_moreau_yosida_h2_t3"]
    eps = np.array([r["eps"] for r in my["trials"]])
    err_v = np.array([r["err_v_L2"] for r in my["trials"]])
    bound = np.array([r["theo_upper_bound"] for r in my["trials"]])
    slope = my["fitted_slope"]

    ax2.loglog(eps, err_v, "o-", color=C_BLUE, label=r"Actual $\|v_\varepsilon - v[\rho]\|_{L^2_0(\mathbb{T}^3)}$")
    ax2.loglog(eps, bound, "--", color=C_RED, label=r"Theorem 6C bound $\varepsilon L(v_0)\|T^{-1}v[\rho]\|_{L^2_0}$")

    # Inset or secondary reference slope-1 line
    eps_ref = np.logspace(-9, -6, 50)
    ax2.loglog(eps_ref, 24460.0 * eps_ref, ":", color=C_GREEN, linewidth=1.3,
               label=rf"Fitted slope $= {slope:.3f}$ ($\varepsilon \leq 10^{{-6}}$)")

    # Add inset showing nonlinear Newton HK ratios from exp1 Part 3
    inset = ax2.inset_axes([0.52, 0.14, 0.44, 0.34], facecolor="white")
    p3 = exp1["part3_nonlinear_3d_inversion"]
    amps = [r["amp"] for r in p3]
    ratios = [r["empirical_ratio_L2_over_H2semi"] for r in p3]
    lin_b = p3[0]["linearized_bound_invA"]
    inset.semilogx(amps, ratios, "s-", color=C_PURPLE, markersize=4.0, lw=1.2)
    inset.axhline(lin_b, color=C_RED, linestyle="--", lw=1.0)
    inset.set_title(r"Nonlinear 3D Coulomb HK", fontsize=7.0, pad=2)
    inset.set_xlabel(r"$\|\delta\rho\|$ amp.", fontsize=6.6, labelpad=1)
    inset.set_ylabel(r"Empirical ratio", fontsize=6.6, labelpad=1)
    inset.tick_params(labelsize=6.3)
    inset.set_ylim(80, 315)
    inset.text(1.5e-5, lin_b + 12, rf"$\|A_{{v_0}}^{{-1}}\|={lin_b:.0f}$", fontsize=6.4, color=C_RED)

    ax2.set_xlabel(r"$H^2_0$-Moreau–Yosida parameter $\varepsilon$")
    ax2.set_ylabel(r"Potential error $\|v_\varepsilon - v[\rho]\|_{L^2_0}$")
    ax2.set_title(r"(b) $H^2_0$-Moreau–Yosida $O(\varepsilon)$ Rate & Nonlinear Inversion")
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.1)

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig2_interacting_3d_coulomb_and_my.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def make_fig3(exp6):
    """
    Figure 3 (2 panels) — Real Physical Open R^3 Breakthrough (Theorems 4A & 4B):
      (a) Unweighted lambda_min(S_unw) collapsing exponentially to 0 vs rho_0-weighted Bakry-Emery
          lambda_min(S^{lambda, rho_0}) remaining bounded > 0 across R_max for H, He, Be, Ne, and Full-CI He.
      (b) Full sorted spectrum of S^{lambda, rho_0} collapsing to the exact single essential spectrum
          point sigma_ess = {2} on open R^3!
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.7))

    ks = exp6["part1_r3_ks_atoms"]
    he_int = exp6["part2_r3_interacting_he"]

    # Panel (a): Compare unweighted S_min (positive floor at 1e-18 for log display) vs weighted S_min
    def plot_atom_curve(rows, label, color, marker):
        rows = sorted(rows, key=lambda r: r["R_max"])
        R = [r["R_max"] for r in rows]
        s_wt = [r["weighted_S_min"] for r in rows]
        s_unw = [max(abs(r["unweighted_S_min"]), 1e-18) for r in rows]
        ax1.semilogy(R, s_wt, marker=marker, linestyle="-", color=color, label=rf"{label} ($\rho_0$-wt)")
        ax1.semilogy(R, s_unw, marker=marker, linestyle=":", color=color, alpha=0.55)

    plot_atom_curve([r for r in ks if r["label"] == "H_1s"], r"H ($1s$)", C_DARK, "o")
    plot_atom_curve([r for r in ks if r["label"] == "Be_KS_1s2_2s2"], r"Be ($1s^2 2s^2$)", C_BLUE, "s")
    plot_atom_curve([r for r in ks if r["label"] == "Ne_KS_1s2_2s2_2p6"], r"Ne ($1s^2 2s^2 2p^6$)", C_GREEN, "^")
    plot_atom_curve([r for r in he_int if abs(r["lambda_ee"] - 1.0) < 1e-9], r"He Full-CI ($\lambda=1$)", C_RED, "D")

    ax1.axhline(2.0, color=C_GRAY, linestyle="--", linewidth=0.9, alpha=0.7)
    ax1.text(8.8, 3.8, r"$\sigma_{\mathrm{ess}}(\mathcal{S}^{\lambda,\rho_0})=\{2\}$ under (H1)–(H3)", fontsize=7.2, color=C_DARK)
    ax1.text(5.2, 6e-7, r"Unweighted $\lambda_{\min}(S_{\mathrm{unw}}) \to 0$" + "\n" + r"(dotted; $0 \in \sigma_{\mathrm{ess}}$)",
             fontsize=7.4, color=C_GRAY,
             bbox=dict(boxstyle="round,pad=0.2", facecolor="white", edgecolor="#cccccc", lw=0.6))
    ax1.set_xlabel(r"Open-$\mathbb{R}^3$ domain cutoff radius $R_{\max}$ (bohr)")
    ax1.set_ylabel(r"Smallest eigenvalue $\lambda_{\min}$")
    ax1.set_ylim(1e-19, 30.0)
    ax1.set_title(r"(a) Open-$\mathbb{R}^3$ Stabilization: Unweighted vs. $\rho_0$-Weighted")
    ax1.grid(True, which="major", linestyle=":", alpha=0.45)
    ax1.legend(loc="center right", frameon=True, framealpha=0.92, fontsize=7.2)

    # Panel (b): Sorted eigenvalue distribution of S^{lambda, rho_0} collapsing to {2}
    def get_eigs(rows, key, val):
        for r in rows:
            if r.get(key) == val and "s_rho_eigs_sorted" in r:
                return np.array(r["s_rho_eigs_sorted"])
        return None

    e_H = get_eigs(ks, "label", "H_1s")
    e_Be = get_eigs(ks, "label", "Be_KS_1s2_2s2")
    e_Ne = get_eigs(ks, "label", "Ne_KS_1s2_2s2_2p6")
    e_He = get_eigs(he_int, "lambda_ee", 1.0)

    for arr, lab, col, ls in [
        (e_H, r"H $1s$ (100% at $2.000000$)", C_DARK, "--"),
        (e_He, r"He Full-CI $\lambda=1$ (97.1% in $2\pm 0.05$)", C_RED, "-"),
        (e_Be, r"Be $1s^2 2s^2$ (95.0% in $2\pm 0.05$)", C_BLUE, "-"),
        (e_Ne, r"Ne $1s^2 2s^2 2p^6$ (96.4% in $2\pm 0.05$)", C_GREEN, "-"),
    ]:
        t = np.linspace(0.0, 1.0, len(arr))
        ax2.plot(t, arr, linestyle=ls, color=col, label=lab)

    ax2.axhline(2.0, color=C_GRAY, linestyle=":", linewidth=1.0)
    ax2.text(0.45, 3.45, r"(Ne top outlier $16.81$ clipped)", fontsize=7.0, color=C_GRAY)
    ax2.set_xlabel(r"Normalized eigenvalue index $j / N_{\mathrm{modes}}$")
    ax2.set_ylabel(r"Eigenvalue $\lambda_j(\mathcal{S}^{\lambda, \rho_0})$")
    ax2.set_ylim(-0.05, 3.8)
    ax2.set_title(r"(b) Finite-Grid Weighted Spectrum (Accumulation at $2$)")
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.2)

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig3_open_r3_bakry_emery_collapse.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def make_fig4(exp2, exp7):
    """
    Figure 4 (2 panels):
      (a) Exact boundary of Theorem B: 3-fold p-shell degeneracy limit (Delta E -> 0 => ||chi_v|| ~ 1/Delta E,
          cond(A_v) -> 2.12e8) on T^3 (exp2 Part A).
      (b) Global non-perturbative Bregman-W2 stability on open R^3 (exp7 Part A): D_HK vs exact
          Benamou-Brenier / Wasserstein-2 upper bound across O(1) perturbations.
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.7))

    # Panel (a): 3-fold p-shell degeneracy limit
    pA = exp2["partA_3d_degeneracy_limit"]
    gaps = np.array([r["gap"] for r in pA])
    chi_max = np.array([r["chi_max"] for r in pA])
    cond_A = np.array([r["cond_A"] for r in pA])

    ax1.loglog(gaps, chi_max, "o-", color=C_BLUE, label=r"$\|\chi_v\|_{L^2 \to L^2} \asymp 0.0168/\Delta E$")
    g_ref = np.logspace(np.log10(gaps.min()), np.log10(gaps.max()), 100)
    ax1.loglog(g_ref, 0.0168 / g_ref, "--", color=C_GRAY, lw=1.0, label=r"Reference line $0.0168 / \Delta E$")

    ax1_r = ax1.twinx()
    ax1_r.loglog(gaps, cond_A, "s-", color=C_RED, label=r"$\mathrm{cond}(A_v)$")
    ax1_r.set_ylabel(r"Condition number $\mathrm{cond}(A_v)$", color=C_RED)
    ax1_r.tick_params(axis="y", labelcolor=C_RED)

    ax1.set_xlabel(r"3D $p$-shell spectral gap $\Delta E = E_2 - E_1$")
    ax1.set_ylabel(r"Response norm $\|\chi_v\|$", color=C_BLUE)
    ax1.tick_params(axis="y", labelcolor=C_BLUE)
    ax1.invert_xaxis()
    ax1.set_title(r"(a) Boundary of $\mathcal{U}_{\rm nd}^+$: 3D $p$-Shell Degeneracy ($\Delta E \to 0$)")
    ax1.grid(True, which="major", linestyle=":", alpha=0.45)

    lines1, labs1 = ax1.get_legend_handles_labels()
    lines2, labs2 = ax1_r.get_legend_handles_labels()
    ax1.legend(lines1 + lines2, labs1 + labs2, loc="upper left", frameon=True, framealpha=0.92, fontsize=7.2)

    # Panel (b): Global non-perturbative Bregman-W2 bound on open R^3
    p7 = exp7["partA_global_bregman_w2_r3"]
    dv_l2 = np.array([r["dv_L2_zero_mean_Omega"] for r in p7])
    d_hk = np.array([r["D_HK_bregman"] for r in p7])
    ot_b = np.array([r["OT_W2_upper_bound"] for r in p7])
    w2 = np.array([r["W2_prob"] for r in p7])

    ax2.loglog(dv_l2, d_hk, "o-", color=C_BLUE, label=r"Bregman divergence $D_{\mathrm{HK}}(v_0, v_1)$")
    ax2.loglog(dv_l2, ot_b, "s--", color=C_RED, label=r"Wasserstein OT bound $N\|\nabla\Delta v\|_\infty W_2$")
    ax2.loglog(dv_l2, w2, "^:", color=C_GREEN, label=r"Radial $W_2(\rho_0/N, \rho_1/N)$")

    ax2.text(
        0.10, 1.3e-5,
        r"$D_{\mathrm{HK}} = \langle\Psi_1,(H_0-E_0)\Psi_1\rangle + \langle\Psi_0,(H_1-E_1)\Psi_0\rangle$" + "\n"
        + r"RR rel. err. $4.6\!\times\!10^{-14}$–$5.2\!\times\!10^{-9}$; $D_{\mathrm{HK}}/\mathrm{OT}\in[0.55,0.61]$",
        fontsize=6.3, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F4FAFF", edgecolor=C_BLUE, lw=0.6),
    )
    ax2.set_xlabel(r"Global potential norm $\|v_1 - v_0 - \overline{\Delta v}\|_{L^2(\Omega)}$")
    ax2.set_ylabel(r"Divergence / Wasserstein-$W_2$ metric")
    ax2.set_title(r"(b) Global Bregman–$W_2$ Stability on Open $\mathbb{R}^3$ (Thm. 6)")
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.2)

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig4_degeneracy_and_global_bregman_w2.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def make_fig5(exp8):
    """
    Figure 5 (3 panels) — Stage 3 Open-R^3 Resolution & Global 3D T^3 Continuation:
      (a) Nodal-plane counterexample (Thms. 4C–4D): exponential growth of F_0(0, y) vs
          box half-width L_y while gamma_{rho_0} and lambda_min(S) stay strictly constant,
          with inset verifying exact delta^{-1/2} delta-sheet Rayleigh blow-up.
      (b) Full-space R^3 nonlinear weighted Lipschitz ratios (Thm. 5C) across
          unconstrained Delta I_1 != 0 perturbations for Be-KS and interacting Full-CI He.
      (c) Global 3D T^3 harmonic-map continuation (Thms. 7A–7B) across a 113x increase in
          density contrast with bounded ||v||_{L^2_0}, ||F||_{H^1}, and machine residuals.
    """
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(11.6, 3.65))

    # Panel (a): Nodal-plane counterexample
    pa = exp8["part_a_diatomic_nodal_counterexample"]
    d2 = pa["nonseparable_2d_diatomic_4e"]
    Ly = np.array([r["Ly"] for r in d2])
    f0_max = np.array([r["F0_nodal_max_interior"] for r in d2])
    gamma = np.array([r["gamma_rho0"] for r in d2])
    smin = np.array([r["S_min"] for r in d2])

    ax1.semilogy(Ly, f0_max, "o-", color=C_RED, label=r"$\max F_0(0, y)$ (nodal plane)")
    ax1.semilogy(Ly, gamma, "s-", color=C_BLUE, label=r"Poincaré gap $\gamma_{\rho_0} \approx 0.917$")
    ax1.semilogy(Ly, smin, "^--", color=C_GREEN, label=r"Coercivity $\lambda_{\min}(\mathcal{S}) \approx 0.137$")

    # Inset: 1D asymptotic delta-sheet scaling delta^{-1/2}
    inset = ax1.inset_axes([0.16, 0.63, 0.42, 0.29], facecolor="white")
    d1 = pa["asymptotic_1d_delta_sheet_scaling"]
    deltas = np.array([r["delta"] for r in d1])
    ratios = np.array([r["ratio_res_over_norm_f_sq"] for r in d1])
    inset.loglog(deltas, ratios, "o-", color=C_PURPLE, markersize=3.8, lw=1.2)
    d_ref = np.logspace(-4.1, -0.9, 60)
    inset.loglog(d_ref, 2.1 * d_ref ** (-0.5), ":", color=C_DARK, lw=1.0)
    inset.invert_xaxis()
    inset.set_title(r"$\delta$-sheet $\propto \delta^{-1/2}$", fontsize=6.6, pad=1.5)
    inset.set_xlabel(r"$\delta$", fontsize=6.2, labelpad=0.5)
    inset.set_ylabel(r"Rayleigh", fontsize=6.2, labelpad=0.5)
    inset.tick_params(labelsize=5.8)
    inset.grid(True, which="major", linestyle=":", alpha=0.35)

    ax1.set_xlabel(r"Transverse half-width $L_y$")
    ax1.set_ylabel(r"Nodal $F_0$, $\gamma_{\rho_0}$, and $\lambda_{\min}(\mathcal{S})$")
    ax1.set_xticks(Ly)
    ax1.set_ylim(0.012, 12000.0)
    ax1.set_title(r"(a) Nodal Blow-Up vs. Coercivity (Thms. 4C–4D)")
    ax1.grid(True, which="major", linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=6.8)

    # Panel (b): Full-space R^3 nonlinear weighted Lipschitz stability (Thm. 5C)
    pb = exp8["part_b_full_r3_nonlinear_weighted_stability"]
    be = pb["Be_KS_full_space_nonlinear"]
    he = pb["Interacting_He_full_space_nonlinear"]

    be_amp = np.array([r["amp"] for r in be["sweep"]])
    be_rat = np.array([r["ratio_Hm1_over_H1"] for r in be["sweep"]])
    he_amp = np.array([r["amp"] for r in he["sweep"]])
    he_rat = np.array([r["ratio_Hm1_over_H1"] for r in he["sweep"]])

    ax2.loglog(be_amp, be_rat, "o-", color=C_BLUE, label=r"Be-KS ratio ($1.44$–$1.51$)")
    ax2.axhline(1.0 / be["lam_min_S"], color=C_BLUE, linestyle="--", lw=1.0,
                label=rf"Be-KS $\lambda_{{\min}}^{{-1}}={1.0/be['lam_min_S']:.1f}$")
    ax2.loglog(he_amp, he_rat, "D-", color=C_RED, label=r"He Full-CI ($\lambda{=}1$) ratio")
    ax2.axhline(1.0 / he["lam_min_S"], color=C_RED, linestyle="--", lw=1.0,
                label=rf"He $\lambda_{{\min}}^{{-1}}={1.0/he['lam_min_S']:.3f}$")
    ax2.axhline(2.0 / he["lam_min_S"], color=C_ORANGE, linestyle=":", lw=1.1,
                label=rf"He $2\lambda_{{\min}}^{{-1}}={2.0/he['lam_min_S']:.2f}$ ($\epsilon\to 0$ lim.)")

    ax2.set_xlabel(r"Full-space amplitude $\epsilon$ ($\Delta I_1 \neq 0$)")
    ax2.set_ylabel(r"$\|u - \bar{u}_{\rho_0}\|_{H^{-1}_0(\rho_0)} / \|(\rho_1-\rho_0)/\rho_0\|_{H^1_0(\rho_0)}$")
    ax2.set_ylim(0.35, 160.0)
    ax2.set_title(r"(b) Open-$\mathbb{R}^3$ Nonlinear Stability (Thm. 5C)")
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    ax2.legend(loc="center left", bbox_to_anchor=(0.01, 0.57), frameon=True, framealpha=0.92, fontsize=6.6)

    # Panel (c): Global 3D T^3 harmonic-map continuation (Thms. 7A–7B)
    pc = exp8["part_c_global_t3_harmonic_map_continuation"]["path"]
    ts = np.array([r["t"] for r in pc])
    nv = np.array([r["norm_v_L2"] for r in pc])
    nf = np.array([r["norm_F_H1"] for r in pc])
    ct = np.array([r["contrast"] for r in pc])

    l1, = ax3.plot(ts, nv, "o-", color=C_BLUE, label=r"$\|v_t\|_{L^2_0(\mathbb{T}^3)}$")
    l2, = ax3.plot(ts, nf, "^-", color=C_GREEN, label=r"$\|F_t\|_{H^1(\mathbb{T}^3)}$")
    ax3.set_xlabel(r"Continuation parameter $t \in [0, 1]$")
    ax3.set_ylabel(r"Global norms $\|v_t\|_{L^2_0},\; \|F_t\|_{H^1}$", color=C_DARK)
    ax3.set_ylim(8.0, 36.0)
    ax3.grid(True, linestyle=":", alpha=0.45)

    ax3_r = ax3.twinx()
    l3, = ax3_r.semilogy(ts, ct, "s--", color=C_RED, label=r"Contrast $\max\rho_t / \min\rho_t$")
    ax3_r.set_ylabel(r"Density contrast $\max\rho_t/\min\rho_t$", color=C_RED)
    ax3_r.tick_params(axis="y", labelcolor=C_RED)
    ax3_r.set_ylim(1.5e5, 9e7)

    ax3.text(
        0.34, 9.0,
        r"Max $L^2$ res. $6.11\!\times\!10^{-12}$" + "\n"
        + r"$\Delta E \in [0.123, 0.196]$; margin $> 255$",
        fontsize=6.4, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F4FAFF", edgecolor=C_BLUE, lw=0.6),
    )
    ax3.set_title(r"(c) Global 3D $\mathbb{T}^3$ Continuation (Thms. 7A–7B)")
    ax3.legend([l1, l2, l3], [l1.get_label(), l2.get_label(), l3.get_label()],
               loc="upper left", frameon=True, framealpha=0.92, fontsize=6.7)

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig5_nodal_and_global_vrep.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def make_fig6(exp9):
    """
    Figure 6 (3 panels) — Stage 4 Interacting Many-Body Breakthroughs:
      (a) 3D T^3 interacting N=2 singlet singular 3D Coulomb canonical Gibbs inversion
          beta -> infinity (Thms. 8A–8B): ||v_beta - v_*||_2 plunges 26 decades while
          0 <= excess_energy <= S/beta holds throughout.
      (b) Explicit 6-fold degenerate shell (Thm. 8C): all 20 eigenvalues of the
          traceless orbital-product Gram matrix on Sym_0(6) are strictly positive,
          with Slater-Condon purification error 1.04e-17.
      (c) Open-R^3 interacting Full-CI He (lambda=1) unconditional Theorem 4E bounds:
          X_12 dual ratio, polarization ratio, and omega-weighted H^{-1} ratio stay
          strictly below 1 across all perturbations including Z = 2 -> 3.
    """
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(11.6, 3.65))

    # Panel (a): Canonical Gibbs beta -> infinity on 3D interacting Coulomb T^3
    pa = exp9["part_a_interacting_t3_thermal_and_global"]
    th = pa["thermal"]
    betas = np.array([r["beta"] for r in th])
    err_v = np.array([r["err_v_L2"] for r in th])
    exc_e = np.array([r["excess_energy"] for r in th])
    ent_b = np.array([r["entropy_over_beta"] for r in th])

    ax1.semilogy(betas, err_v, "o-", color=C_BLUE, label=r"$\|v_\beta - v_*\|_{L^2_0(\mathbb{T}^3)}$")
    ax1.semilogy(betas, exc_e, "s-", color=C_RED, label=r"$\operatorname{Tr}((H-E_0)\Gamma_\beta)$")
    ax1.semilogy(betas, ent_b, "^:", color=C_GREEN, alpha=0.9, label=r"Entropy bound $S(\Gamma_\beta)/\beta$")

    ax1.text(
        4.0, 2e-26,
        r"$N{=}2$ singlet $G_{\mathbb{T}^3}$ ($\lambda{=}1$)" + "\n"
        + r"Cont. $8.4\!\times\!10^3\!\to\!6.5\!\times\!10^4$" + "\n"
        + r"Res. $\leq 7.31\!\times\!10^{-16}$, $n_{\mathrm{nat}}\!<\!1.991$",
        fontsize=6.3, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F4FAFF", edgecolor=C_BLUE, lw=0.6),
    )
    ax1.set_xlabel(r"Inverse temperature $\beta$")
    ax1.set_ylabel(r"Potential error / excess energy")
    ax1.set_ylim(1e-29, 1e4)
    ax1.set_title(r"(a) 3D Coulomb Gibbs $\beta\to\infty$ (Thms. 8A–8B)")
    ax1.grid(True, which="major", linestyle=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=6.6)

    # Panel (b): 20-dimensional Gram spectrum of 6-fold degenerate shell (Thm. 8C)
    pb = exp9["part_b_sixfold_shell_transversality"]
    geigs = np.array(pb["gram_eigenvalues"])
    idx = np.arange(1, len(geigs) + 1)

    ax2.semilogy(idx, geigs, "o-", color=C_PURPLE, markersize=4.8)
    ax2.axhline(pb["gram_min_eig"], color=C_RED, linestyle="--", lw=0.9,
                label=r"$\lambda_{\min}(G) = 3.66\!\times\!10^{-9} > 0$")
    ax2.text(
        5.5, 2.5e-8,
        r"$v(x)=\frac{1}{32}\sum\cos(5x_i)$" + "\n"
        + r"6-fold split $5.6\!\times\!10^{-17}$, gap $0.500$" + "\n"
        + r"Purification $\|\Delta\rho\|_\infty = 1.04\!\times\!10^{-17}$",
        fontsize=6.3, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFF8FB", edgecolor=C_PURPLE, lw=0.6),
    )
    ax2.set_xlabel(r"Sorted $\operatorname{Sym}_0(6)$ Gram index $j$")
    ax2.set_ylabel(r"Eigenvalue $\lambda_j(G)$")
    ax2.set_xticks([1, 5, 10, 15, 20])
    ax2.set_ylim(5e-10, 5e-2)
    ax2.set_title(r"(b) 6-Fold Shell Transversality (Thm. 8C)")
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    ax2.legend(loc="center right", frameon=True, framealpha=0.92, fontsize=6.8)

    # Panel (c): Open-R^3 unconditional Theorem 4E bounds on Full-CI He (lambda=1)
    pc = exp9["part_c_open_r3_unconditional_X12_and_omega"]["sweep"]
    x_pos = np.arange(len(pc))
    x_labs = [r"$10^{-3}$", r"$10^{-2}$", r"$0.05$", r"$0.1$", r"$0.2$", r"$0.5$", r"$Z{:}2{\to}3$"]
    dual_r = np.array([r["dual_bound_ratio"] for r in pc])
    pol_r = np.array([r["polarization_ratio"] for r in pc])
    om_r = np.array([r["omega_bound_ratio"] for r in pc])

    ax3.semilogy(x_pos, pol_r, "D-", color=C_RED, label=r"Polarization ($\leq 1$)")
    ax3.semilogy(x_pos, dual_r, "o-", color=C_BLUE, label=r"$X_{12}^2/(M D_{\mathrm{HK}})$ ($\leq 1$)")
    ax3.semilogy(x_pos, om_r, "^-", color=C_GREEN, label=r"$\omega$-weighted $H^{-1}$ ($\leq 1$)")
    ax3.axhline(1.0, color=C_DARK, linestyle="--", lw=1.0, label=r"Thm. 4E bound $= 1$")

    ax3.text(
        0.05, 0.029,
        r"He Full-CI ($\lambda{=}1$, $666$ pairs)" + "\n"
        + r"$\sigma(-\chi/X_\Psi)\!\subset\![4.13, 9.25]\!\subset\![1.26, 17.25]$",
        fontsize=6.2, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F4FAFF", edgecolor=C_BLUE, lw=0.6),
    )
    ax3.set_xticks(x_pos)
    ax3.set_xticklabels(x_labs, fontsize=7.6)
    ax3.set_xlabel(r"Full-space perturbation ($\epsilon$ or nuclear jump)")
    ax3.set_ylabel(r"Dimensionless bound ratio")
    ax3.set_ylim(0.0045, 2.0)
    ax3.set_title(r"(c) Open-$\mathbb{R}^3$ Unconditional Bounds (Thm. 4E)")
    ax3.grid(True, which="major", linestyle=":", alpha=0.45)
    ax3.legend(loc="center", bbox_to_anchor=(0.50, 0.70), ncol=2,
               columnspacing=0.75, handletextpad=0.4, frameon=True, framealpha=0.94, fontsize=6.0)

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig6_interacting_global_and_r3.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def make_fig7(exp10):
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(11.8, 3.65))

    # Panel (a): 6-site octahedron extended Hubbard splitting vs exact O(U^2/t) formula
    pa = exp10["part_a_octahedron_hubbard_exact"]["sweep"]
    a0 = [r for r in pa if abs(r["alpha"]) < 1e-12]
    a5 = [r for r in pa if abs(r["alpha"] - 0.5) < 1e-12]
    u0 = np.array([r["U_over_t"] for r in a0])
    g0 = np.array([r["gap_T1g_over_t"] for r in a0])
    u5 = np.array([r["U_over_t"] for r in a5])
    g5 = np.array([r["gap_T1g_over_t"] for r in a5])
    u_grid = np.logspace(-1.05, 0.75, 100)

    ax1.loglog(u0, g0, "o", color=C_BLUE, markersize=5.2, label=r"Exact ED ($\alpha{=}0$, pure Hubbard)")
    ax1.loglog(u_grid, u_grid**2 / 54.0, "--", color=C_BLUE, lw=1.0, alpha=0.85,
               label=r"$(U/t)^2/54$ (2nd-order)")
    ax1.loglog(u5, g5, "s", color=C_RED, markersize=5.0, label=r"Exact ED ($\alpha{=}0.5$, Coulomb)")
    ax1.loglog(u_grid, ((1.0 - 0.5 / np.sqrt(2.0))**2) * u_grid**2 / 54.0, ":", color=C_RED, lw=1.1,
               label=r"$(1-\alpha/\sqrt{2})^2(U/t)^2/54$")
    ax1.text(
        0.105, 0.032,
        r"$N{=}4$ octahedron (495 dets)" + "\n"
        + r"Ground: $T_{2g}$ singlet ($S{=}0, d_0{=}3$)" + "\n"
        + r"$\min_{\mathrm{rk}\leq 2}\|C - I_3/3\|_F = 1/\sqrt{6}$",
        fontsize=6.1, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F4FAFF", edgecolor=C_BLUE, lw=0.6),
    )
    ax1.set_xlabel(r"Interaction ratio $U / t$")
    ax1.set_ylabel(r"Singlet–triplet gap $(E_{T_{1g}} - E_{T_{2g}})/t$")
    ax1.set_xlim(0.085, 6.2)
    ax1.set_ylim(4e-5, 0.45)
    ax1.set_title(r"(a) Octahedron $T_{2g}$ Splitting (Lem. 8D.B)")
    ax1.grid(True, which="major", linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=5.8)

    # Panel (b): Continuum N=4 3D Coulomb fixed-potential crossing & purification breaking
    pc_block = exp10["part_c_continuum_n4_octahedron_coulomb"]
    pc = pc_block["lambda_sweep"]
    lam_c = pc_block["fixed_potential_T1g_T2g_crossing"]["lambda_c_estimate"]
    lams = np.array([r["lambda"] for r in pc])
    dists = np.array([r["distance_L2"] for r in pc])
    signed_gaps = np.array([r["E_T1g_minus_E_T2g"] for r in pc])
    mask_t1g = np.array([r["ground_irrep"] == "T1g" for r in pc])
    mask_t2g = np.array([r["ground_irrep"] == "T2g" for r in pc])

    ax2_r = ax2.twinx()
    ax2.axvline(lam_c, color=C_PURPLE, linestyle=":", lw=1.0, alpha=0.85)
    ax2_r.axhline(0.0, color=C_RED, linestyle=":", lw=0.75, alpha=0.55)
    l0 = ax2.plot([0.0], [0.0], "o", color=C_GREEN, markersize=6.4, markeredgecolor=C_DARK,
                  zorder=5, label=r"$\lambda{=}0$: Slater–Condon ($=0$)")
    lt1 = ax2.plot(lams[mask_t1g], dists[mask_t1g], "^", color=C_ORANGE, markersize=5.0,
                   markeredgecolor=C_DARK, zorder=5, label=r"$T_{1g}$ triplet ($d{\leq}2h$, dist$=0$)")
    l1 = ax2.plot(lams[mask_t2g], dists[mask_t2g], "o-", color=C_BLUE, lw=1.35, markersize=4.4,
                  zorder=4, label=r"$T_{2g}$ singlet ($d{>}2h$, dist$>0$)")
    first_t2g = np.where(mask_t2g)[0][0]
    ax2.plot([lam_c, lams[first_t2g]], [0.0, dists[first_t2g]], "--", color=C_BLUE, lw=0.85, alpha=0.65)
    l2 = ax2_r.plot(lams, signed_gaps, "s--", color=C_RED, lw=1.15, markersize=3.8,
                    label=r"$E_{T_{1g}} - E_{T_{2g}}$ (signed)")

    ax2.set_xlabel(r"3D Coulomb coupling $\lambda$ ($w = G_{\mathbb{T}^3}$)")
    ax2.set_ylabel(r"Pure-state distance $\min_\Psi \|\rho_\Psi - \rho_{C_*}\|_{L^2}$", color=C_BLUE)
    ax2_r.set_ylabel(r"Signed splitting $E_{T_{1g}} - E_{T_{2g}}$", color=C_RED)
    ax2.tick_params(axis="y", colors=C_BLUE)
    ax2_r.tick_params(axis="y", colors=C_RED)
    ax2.set_xlim(-0.06, 1.07)
    ax2.set_ylim(-0.0028, 0.0390)
    ax2_r.set_ylim(-0.0018, 0.0175)
    ax2.set_title(r"(b) $N{=}4$ Crossing & Purification (Thm. 8D)")
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    lines = l0 + lt1 + l1 + l2
    labels = [ln.get_label() for ln in lines]
    ax2.legend(lines, labels, loc="lower right", bbox_to_anchor=(0.985, 0.025),
               frameon=True, framealpha=0.94, fontsize=5.35)
    ax2.text(
        0.135, 0.0322,
        r"$A{=}9, K{=}8, M{=}13$ ($6{,}084$ dets)" + "\n"
        + r"$\lambda_c \simeq 0.0996$: $T_{1g}$ ($S{=}1$) $\to$ $T_{2g}$ ($S{=}0$)",
        fontsize=5.7, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#FFF8FB", edgecolor=C_PURPLE, lw=0.6),
    )

    # Panel (c): Heat-kernel variational scaling (Thm. 8D(2))
    pd = exp10["part_d_heat_kernel_variational_certificate"]
    rows = [pd["smaller_time_with_positive_margin"]] + list(pd["heat_times"])
    s_vals = np.array([r["s"] for r in rows])
    rhs_vals = np.array([r["RHS_upper_bound"] for r in rows])
    ds_vals = np.array([r["excess_energy_D_s"] for r in rows])
    d_lb = pd["distance_L1_lower_bound"]
    d_opt = pd["distance_L1_optimization"]["witness_L1_check_grid128"]

    ax3.loglog(s_vals, rhs_vals, "o-", color=C_BLUE, markersize=4.8,
               label=r"$\mathrm{RHS}_{\mathrm{ub}}(s) \sim s^{1/2}$")
    ax3.loglog(s_vals, ds_vals, "^-", color=C_GREEN, markersize=4.6,
               label=r"Excess energy $D_s \sim s$")
    ax3.axhline(d_lb, color=C_RED, linestyle="--", lw=1.0,
                label=r"Hölder $\delta_{L^1,\mathrm{lb}} = 1.09\!\times\!10^{-3}$")
    ax3.axhline(d_opt, color=C_PURPLE, linestyle=":", lw=1.0,
                label=r"Rank-2 $L^1$ est. $= 0.104$")

    ax3.text(
        1.5e-8, 5.5e-11,
        r"$s{=}10^{-12}$: margin $+4.19\!\times\!10^{-4} > 0$" + "\n"
        + r"$N{=}3$ ($\lambda{=}1$): $d_{1/2}{=}6$, gap $0.445$" + "\n"
        + r"Pure-state $L^2$ dist. $1.72\!\times\!10^{-5}$",
        fontsize=5.8, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#F4FAFF", edgecolor=C_BLUE, lw=0.6),
    )
    ax3.set_xlabel(r"Periodic heat-kernel time $s$")
    ax3.set_ylabel(r"Variational bound / energy / $L^1$ gap")
    ax3.set_xlim(3e-13, 1.5e-2)
    ax3.set_ylim(2e-11, 2e2)
    ax3.set_title(r"(c) Heat-Kernel Scaling (Thm. 8D(2))")
    ax3.grid(True, which="major", linestyle=":", alpha=0.45)
    ax3.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=5.7)

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig7_interacting_pure_vs_ensemble.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def make_fig8(exp11):
    """
    Figure 8 (3 panels) — Stage 6 Open-R^3 Global v-Representability (Theorems 9A-9C):
      (a) Theorem 9A: Zhislin-penalized (eta = 0.2 eps) vs unpenalized (eta = 0) open-R^3
          Moreau-Yosida L^1 error (distinguishing continuum eps_c^cont = 2/(3 pi^2) ~ 0.06755
          from discrete Dirichlet grid eps_c^grid = 0.06748, plus honest non-monotone algebraic
          step eps = 0.5 -> 0.1), with inset showing the potential path dichotomy on the
          sampled finite grid (eta = 0.2 eps reaching 0.0150 vs fixed eta = 0.05 rebounding).
      (b) Theorem 9B: Radial s-wave interacting He (N=2, q=2, lambda=1) exact LPS gap
          v_LPS - v = v_Pauli + v_cond + v_resp > 0 (max identity error 6.27e-13) and
          asymptotic 1/r tail (r*(v_LPS - v) = 1.000000003).
      (c) Theorem 9C: Whole-space Boys-function octahedron finite-basis sweep (N=4, q=2)
          showing lambda=0 purification, T_1g -> T_2g crossing at lambda_c = 0.113044,
          vertical right-limit jump to 0.02298 at lambda_c+, and dense right-side samples
          reaching 0.02341 at lambda=1.
    """
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(11.8, 3.65))

    # Panel (a): Open-R^3 Zhislin-penalized vs unpenalized Moreau-Yosida (Thm. 9A)
    pa = exp11["A_MY"]
    eps_c = pa["continuum_critical_epsilon"]
    eps_c_grid = pa["grid_critical_epsilon"]
    unp = pa["unpenalized"]
    alg = pa["penalized"]["algebraic"]["rows"]
    gau = pa["penalized"]["gaussian"]["rows"]

    ax1.loglog([r["epsilon"] for r in unp], [r["L1_error"] for r in unp],
               "^--", color=C_GRAY, markersize=4.8, lw=1.2,
               label=r"Unpenalized $\eta{=}0$ (alg.)")
    ax1.loglog([r["epsilon"] for r in alg], [r["L1_error"] for r in alg],
               "o-", color=C_BLUE, markersize=4.6, lw=1.45,
               label=r"Zhislin $\eta{=}0.2\varepsilon$ (alg.)")
    ax1.loglog([r["epsilon"] for r in gau], [r["L1_error"] for r in gau],
               "s-", color=C_RED, markersize=4.4, lw=1.45,
               label=r"Zhislin $\eta{=}0.2\varepsilon$ (Gauss.)")
    ax1.axvline(eps_c_grid, color=C_PURPLE, linestyle=":", lw=1.0, alpha=0.9)
    ax1.text(eps_c * 1.55, 0.085,
             r"$\varepsilon_c^{\mathrm{cont}}{=}0.06755$" + "\n"
             + r"$\varepsilon_c^{\mathrm{grid}}{=}0.06748$" + "\n(vacuum, " + r"$\eta{=}0$)",
             fontsize=5.5, color=C_PURPLE, va="center")

    # Inset: potential error on sampled finite grid (vanishing vs fixed eta)
    inset = ax1.inset_axes([0.10, 0.58, 0.40, 0.34], facecolor="white")
    vp = pa["potential_paths"]["vanishing_eta"]
    fp = pa["potential_paths"]["fixed_eta"]
    inset.loglog([r["epsilon"] for r in vp], [r["u_minus_v_L2"] for r in vp],
                 "o-", color=C_GREEN, markersize=2.6, lw=1.05, label=r"$\eta{=}0.2\varepsilon$")
    inset.loglog([r["epsilon"] for r in fp], [r["u_minus_v_L2"] for r in fp],
                 "D--", color=C_ORANGE, markersize=2.4, lw=1.05, label=r"$\eta{=}0.05$")
    inset.set_title(r"$\|u_{\varepsilon,\eta}-v_*\|_{L^2}$", fontsize=6.1, pad=1.5)
    inset.tick_params(labelsize=5.3)
    inset.set_ylim(8e-3, 5.0)
    inset.grid(True, which="major", linestyle=":", alpha=0.35)
    inset.legend(loc="lower right", frameon=True, framealpha=0.9, fontsize=4.9,
                 handlelength=1.3, borderpad=0.18, labelspacing=0.15)

    ax1.set_xlabel(r"Moreau–Yosida parameter $\varepsilon$")
    ax1.set_ylabel(r"Density error $\|d_{\varepsilon,\eta} - \rho\|_{L^1(\mathbb{R}^3)}$")
    ax1.set_xlim(4e-6, 2e2)
    ax1.set_ylim(7e-4, 45.0)
    ax1.set_title(r"(a) Open-$\mathbb{R}^3$ Zhislin MY (Thm. 9A)")
    ax1.grid(True, which="major", linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=5.8)

    # Panel (b): Radial s-wave interacting He LPS nonnegative decomposition (Thm. 9B)
    fine = exp11["B_LPS"]["radial_s_wave"]["fine"]
    r = np.array(fine["r"])
    v_lps = np.array(fine["v_LPS"])
    gap = v_lps - (-2.0 / r)
    pauli = np.array(fine["pauli"])
    cond = np.array(fine["conditional_interaction"])
    resp = np.array(fine["response"])

    ax2.semilogy(r, gap, "-", color=C_BLUE, lw=1.8, label=r"$v_{\mathrm{LPS}} - v > 0$")
    ax2.semilogy(r, cond, "--", color=C_RED, lw=1.35, label=r"Conditional $v_{\mathrm{cond}}$")
    ax2.semilogy(r, resp, "-.", color=C_GREEN, lw=1.3, label=r"Response $v_{\mathrm{resp}}$")
    ax2.semilogy(r, pauli, ":", color=C_PURPLE, lw=1.5, label=r"Pauli $v_{\mathrm{Pauli}}$")
    r_tail = r[r >= 2.0]
    ax2.semilogy(r_tail, 1.0 / r_tail, "--", color=C_DARK, lw=0.85, alpha=0.65,
                 label=r"Asymptotic $1/r$")

    ax2.text(
        0.35, 3.5e-11,
        r"He $s$-wave ($\lambda{=}1$, $h{=}0.025$)" + "\n"
        + r"$I_1{=}0.8782$, $\min(v_{\mathrm{LPS}}{-}v){=}0.0835$" + "\n"
        + r"Id. err. $6.27\!\times\!10^{-13}$; $r\cdot\mathrm{gap}\!\to\!1.000$",
        fontsize=5.8, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#F4FAFF", edgecolor=C_BLUE, lw=0.6),
    )
    ax2.set_xlabel(r"Radius $r$ (bohr)")
    ax2.set_ylabel(r"LPS gap and components (Ha)")
    ax2.set_xlim(0.0, 12.2)
    ax2.set_ylim(5e-12, 8.0)
    ax2.set_title(r"(b) He LPS Decomposition (Thm. 9B)")
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    ax2.legend(loc="lower left", bbox_to_anchor=(0.01, 0.25), frameon=True,
               framealpha=0.93, fontsize=5.8, labelspacing=0.22)

    # Panel (c): Whole-space Boys-function octahedron crossing & pure-state L^2 gap (Thm. 9C)
    octa = exp11["C_Galerkin"]["octahedron"]
    c1 = octa["C1_N4_q2"]
    lam_c = octa["T1g_T2g_crossing_lambda"]
    right_jump = octa["crossing_T2g_right_limit_distance_L2"]
    lams = np.array([r["lambda"] for r in c1])
    dists = np.array([r["distance_L2"] for r in c1])
    signed_lams = np.array([r["lambda"] for r in c1 if "E_T1g_minus_E_T2g" in r])
    signed_gaps = np.array([r["E_T1g_minus_E_T2g"] for r in c1 if "E_T1g_minus_E_T2g" in r])
    mask_t1g = np.array([r["ground_irrep"] == "T1g" for r in c1])
    mask_t2g = np.array([r["ground_irrep"] == "T2g" for r in c1])

    ax3_r = ax3.twinx()
    ax3.axvline(lam_c, color=C_PURPLE, linestyle=":", lw=1.0, alpha=0.85)
    ax3_r.axhline(0.0, color=C_RED, linestyle=":", lw=0.75, alpha=0.55)
    l0 = ax3.plot([0.0], [0.0], "o", color=C_GREEN, markersize=6.2, markeredgecolor=C_DARK,
                  zorder=5, label=r"$\lambda{=}0$: purified ($=0$)")
    lt1 = ax3.plot(lams[mask_t1g], dists[mask_t1g], "^", color=C_ORANGE, markersize=5.2,
                   markeredgecolor=C_DARK, zorder=5, label=r"$T_{1g}$ triplet ($d{\leq}2h$, $=0$)")
    l1 = ax3.plot(lams[mask_t2g], dists[mask_t2g], "o-", color=C_BLUE, lw=1.45, markersize=4.2,
                  zorder=4, label=r"$T_{2g}$ singlet ($d{>}2h$, $>0$)")
    ax3.plot([lam_c, lam_c], [0.0, right_jump], ":", color=C_BLUE, lw=1.25, alpha=0.85)
    l2 = ax3_r.plot(np.concatenate([[0.0], signed_lams]), np.concatenate([[0.0], signed_gaps]),
                    "s--", color=C_RED, lw=1.15, markersize=3.6,
                    label=r"$E_{T_{1g}} - E_{T_{2g}}$ (signed)")

    ax3.set_xlabel(r"Open-$\mathbb{R}^3$ Coulomb coupling $\lambda$ ($1/|x-y|$)")
    ax3.set_ylabel(r"Pure-state distance $\min_\Psi \|\rho_\Psi - \rho_*\|_{L^2(\mathbb{R}^3)}$", color=C_BLUE)
    ax3_r.set_ylabel(r"Signed splitting $E_{T_{1g}} - E_{T_{2g}}$", color=C_RED)
    ax3.tick_params(axis="y", colors=C_BLUE)
    ax3_r.tick_params(axis="y", colors=C_RED)
    ax3.set_xlim(-0.06, 1.07)
    ax3.set_ylim(-0.0025, 0.0365)
    ax3_r.set_ylim(-0.0022, 0.0240)
    ax3.set_title(r"(c) Open-$\mathbb{R}^3$ $N{=}4$ Crossing (Thm. 9C)")
    ax3.grid(True, which="major", linestyle=":", alpha=0.45)
    lines = l0 + lt1 + l1 + l2
    labels = [ln.get_label() for ln in lines]
    ax3.legend(lines, labels, loc="lower right", bbox_to_anchor=(0.985, 0.025),
               frameon=True, framealpha=0.94, fontsize=5.35)
    ax3.text(
        0.04, 0.0278,
        r"Boys-fn. octahedron ($\lambda_c{=}0.11304$, co-deg.)" + "\n"
        + r"Jump $0 \to 0.02298$ ($0.02341$ at $\lambda{=}1, I_1{=}4.61$)" + "\n"
        + r"Also $q{=}1,N{=}2$: $0.0233$; $K_6$ $q{=}2,N{=}3$: $0.0141$",
        fontsize=5.35, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#FFF8FB", edgecolor=C_PURPLE, lw=0.6),
    )

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig8_open_r3_global_vrep.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def make_fig9(exp12):
    """
    Figure 9 (3 panels — Stage 7):
      (a) Unconditional sublevel-set measure power-law scaling (Thm. 10A):
          Hydrogen 2p_z (cusp + nodal plane) and projected interacting S=1 triplet (with O(h) diagonal separation).
      (b) Nodal-plane unit-ball persistence (Thm. 10B):
          Embedded N=3 eigenstate 2p_z ^ 3p_z ^ 4p_z along nodal plane (R,0,0) vs axis (0,0,R).
      (c) Exact positive-branch DtN monotonicity and complete Hydrogen 2s exclusion (Thm. 11B(4)):
          D(E) and M_rad(E) for E < inf sigma(H_ext^D) with rational witness -177/992.
    """
    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(11.4, 3.55))

    # Panel (a): Sublevel-set measure power law (Thm. 10A)
    h2p = exp12["A1_Almgren"]["hydrogen"]
    eps_h = np.array(h2p["epsilon"])
    meas_h = np.array(h2p["measure"])
    alpha_h = h2p["fit"]["alpha_emp"]

    trip = exp12["A1_Almgren"]["triplet"]
    eps_t = np.array(trip["epsilon"])
    g_coarse, g_fine = trip["grids"][0], trip["grids"][1]
    meas_t_sub = np.array(g_fine["measure_subcell"])
    meas_t_raw = np.array(g_fine["measure_raw"])
    diag_coarse = g_coarse["diagonal_measure"]
    diag_fine = g_fine["diagonal_measure"]
    diag_ratio = trip["diagonal_coarse_over_fine"]
    diag_order = trip["diagonal_order"]
    n_fine = g_fine["n"]
    alpha_t = g_fine["fit_subcell"]["alpha_emp"]

    ax1.loglog(eps_h, meas_h, "o-", color=C_BLUE, lw=1.55, markersize=3.8,
               label=rf"H $2p_z$ ($B_4$, $\alpha_{{\rm emp}}={alpha_h:.3f}$)")
    ax1.loglog(eps_t, meas_t_sub, "s-", color=C_RED, lw=1.55, markersize=3.6,
               label=rf"Proj. $S{{=}}1$ triplet ($\alpha_{{\rm emp}}={alpha_t:.3f}$)")
    ax1.loglog(eps_t, meas_t_raw, "^:", color=C_ORANGE, lw=1.1, markersize=3.2, alpha=0.85,
               label=rf"Triplet raw ($n{{=}}{n_fine}$, diag. $O(h)$)")
    ax1.axhline(diag_fine, color=C_ORANGE, linestyle="--", lw=0.85, alpha=0.75)

    # Reference slope-1 guide
    eps_ref = np.array([1e-6, 1e-3])
    ax1.loglog(eps_ref, 4.2e3 * eps_ref, "--", color=C_DARK, lw=0.95, alpha=0.65,
               label=r"Slope $\alpha = 1$ guide")

    ax1.text(
        1.1e-7, 3.2e1,
        rf"Diag. $r_1{{=}}r_2$: ${diag_coarse:.2f} \to {diag_fine:.2f}$" + "\n"
        + rf"(${diag_ratio:.2f}\times$ on $h/2$; order ${diag_order:.3f}$)",
        fontsize=6.0, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#FFF9F0", edgecolor=C_ORANGE, lw=0.6),
    )
    ax1.set_xlabel(r"Threshold $\varepsilon$")
    ax1.set_ylabel(r"Sublevel measure $|\{|\Psi| \leq \varepsilon\}|$")
    ax1.set_xlim(6e-8, 2e-2)
    ax1.set_ylim(1.5e-4, 1.5e3)
    ax1.set_title(r"(a) Sublevel Measure Power Law (Thm. 10A)")
    ax1.grid(True, which="major", linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=5.8, labelspacing=0.22)

    # Panel (b): Nodal-plane unit-ball persistence (Thm. 10B)
    samples = exp12["B_unit_ball"]["samples"]
    R_vals = np.array([r["R"] for r in samples])
    m_plane = np.array([r["mass_nodal_plane"] for r in samples])
    m_axis = np.array([r["mass_axis"] for r in samples])
    rates = exp12["B_unit_ball"]["decay_rates"]
    far_rate = rates[-1]["nodal_plane_rate_after_power_removal"]
    m_plane_20 = [r["mass_nodal_plane"] for r in samples if r["R"] == 20][0]
    m20_exp = int(np.floor(np.log10(m_plane_20)))
    m20_man = m_plane_20 / (10.0 ** m20_exp)

    ax2.semilogy(R_vals, m_axis, "o-", color=C_BLUE, lw=1.6, markersize=4.2,
                 label=r"Off-nodal axis $x=(0,0,R)$")
    ax2.semilogy(R_vals, m_plane, "s-", color=C_RED, lw=1.6, markersize=4.2,
                 label=r"Nodal plane $x=(R,0,0)$ ($\rho\equiv 0$)")

    # Reference exp(-R/2) guide shifted cleanly above the nodal-plane curve
    R_guide = np.linspace(6.0, 20.0, 50)
    ax2.semilogy(R_guide, 2.5e-4 * np.exp(-0.5 * (R_guide - 6.0)), "--", color=C_DARK,
                 lw=1.0, alpha=0.7, label=r"Asymptotic $\propto e^{-R/2}$ guide")

    ax2.text(
        0.5, 2.0e-8,
        r"$N{=}3$ embedded $2p_z\!\wedge\!3p_z\!\wedge\!4p_z$" + "\n"
        + r"$\rho(R,0,0) \equiv 0$ pointwise" + "\n"
        + rf"$R{{=}}20$: $\int_{{B_1}}\rho = {m20_man:.2f}\!\times\!10^{{{m20_exp}}}$" + "\n"
        + rf"Far-field rate: ${far_rate:.5f} \to 0.5$",
        fontsize=5.8, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#FFF6F4", edgecolor=C_RED, lw=0.6),
    )
    ax2.set_xlabel(r"Distance $R$ (bohr)")
    ax2.set_ylabel(r"Unit-ball mass $\int_{B_1(x)} \rho(y)\,dy$")
    ax2.set_xlim(-0.8, 21.0)
    ax2.set_ylim(9e-9, 0.14)
    ax2.set_title(r"(b) Nodal-Plane Unit-Ball Mass (Thm. 10B)")
    ax2.grid(True, which="major", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=5.8, labelspacing=0.24)

    # Panel (c): Positive-branch DtN monotonicity & complete 2s exclusion (Thm. 11B(4))
    dtn = exp12["C2_open_vrep"]["positive_branch_DtN"]
    br = dtn["branch"]
    E_arr = np.array([r["E"] for r in br])
    D_arr = np.array([r["D"] for r in br])
    M_arr = np.array([r["M_rad"] for r in br])
    E_ext = dtn["discrete_thresholds"][-1]["E_ext_D"]
    E_wit = dtn["variational_witness"]["rayleigh"]
    E_2s = dtn["E_2s"]
    E_1s = dtn["E_1s"]
    comp = {c["label"]: c for c in dtn["comparison"]}
    D_1s = comp["1s"]["slope"]
    M_1s = comp["1s"]["M_rad"]
    D_2s = comp["2s"]["slope"]
    M_2s = comp["2s"]["M_rad"]

    ax3_r = ax3.twinx()
    ax3.axvspan(E_ext, -0.08, color="#F2E6EA", alpha=0.75, zorder=0)
    ax3.axvline(E_ext, color=C_PURPLE, linestyle="-", lw=1.1, zorder=2)
    ax3.axvline(E_wit, color=C_ORANGE, linestyle=":", lw=1.0, zorder=2)
    ax3.axvline(E_1s, color=C_GRAY, linestyle="--", lw=0.85, alpha=0.75, zorder=1)
    ax3.axvline(E_2s, color=C_DARK, linestyle="-.", lw=0.95, alpha=0.8, zorder=2)

    l1 = ax3.plot(E_arr, D_arr, "-", color=C_BLUE, lw=1.65, zorder=4,
                  label=r"$D(E)=\partial_r\phi_E(1)$ (left)")
    ax3.axhline(D_2s, color=C_BLUE, linestyle="--", lw=0.85, alpha=0.7)
    ax3.scatter([E_1s], [D_1s], color=C_BLUE, edgecolor="white", s=34, zorder=6)
    ax3.scatter([E_2s], [D_2s], color=C_BLUE, marker="x", s=44, lw=1.5, zorder=6)

    l2 = ax3_r.semilogy(E_arr, M_arr, "--", color=C_RED, lw=1.55, zorder=4,
                        label=r"$M_{\rm rad}(E)$ (right, log)")
    ax3_r.axhline(M_2s, color=C_RED, linestyle=":", lw=0.9, alpha=0.75)
    ax3_r.scatter([E_1s], [M_1s], color=C_RED, edgecolor="white", s=34, zorder=6)
    ax3_r.scatter([E_2s], [M_2s], color=C_RED, marker="x", s=44, lw=1.5, zorder=6)

    ax3.text(-0.46, D_2s - 0.35, r"$D_{2s}{=}-\frac{3}{2}$", fontsize=5.8, color=C_BLUE, va="top")
    ax3_r.text(-0.46, M_2s * 1.28, r"$M_{\rm rad}(2s){=}21$", fontsize=5.8, color=C_RED, va="bottom")
    ax3.text(E_1s + 0.012, 3.8, r"$E_{1s}{=}-\frac{1}{2}$", fontsize=5.7, color=C_GRAY,
             ha="left", va="center")
    ax3.text(E_2s + 0.008, 17.6, r"$E_{2s}$", fontsize=5.8, color=C_DARK, ha="left", va="top")

    ax3.text(
        -0.785, 8.6,
        rf"$\inf\sigma(H_{{\rm ext}}^D) \approx {E_ext:.4f}$" + "\n"
        + r"$\leq -\frac{177}{992} < -\frac{1}{8}{=}E_{2s}$" + "\n"
        + r"$D'{=}2M_{\rm rad}{>}0,\; M_{\rm rad}'{>}0$",
        fontsize=5.55, color=C_DARK,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#F4FAFF", edgecolor=C_PURPLE, lw=0.6),
    )

    ax3.set_xlabel(r"Energy parameter $E$ (Ha)")
    ax3.set_ylabel(r"Boundary slope $D(E)$", color=C_BLUE)
    ax3_r.set_ylabel(r"Unit-boundary $M_{\rm rad}(E)$", color=C_RED)
    ax3.tick_params(axis="y", colors=C_BLUE)
    ax3_r.tick_params(axis="y", colors=C_RED)
    ax3.set_xlim(-0.81, -0.08)
    ax3.set_ylim(-3.2, 18.8)
    ax3_r.set_ylim(0.45, 3.2e3)
    ax3.set_title(r"(c) Positive-Branch DtN & $2s$ Exclusion (Thm. 11B)")
    ax3.grid(True, which="major", linestyle=":", alpha=0.45)

    lines = l1 + l2
    labels = [ln.get_label() for ln in lines]
    ax3.legend(lines, labels, loc="upper left", bbox_to_anchor=(0.01, 0.99),
               frameon=True, framealpha=0.93, fontsize=5.65, labelspacing=0.22)

    fig.tight_layout()
    out_pdf = os.path.join(FIG_DIR, "fig9_stage7_carleman_and_open_vrep.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def main():
    parser = argparse.ArgumentParser(description="Generate paper figures from verified JSON logs.")
    parser.add_argument(
        "--only",
        choices=[f"fig{i}" for i in range(1, 10)],
        default=None,
        help="Generate only the specified figure with lazy JSON loading.",
    )
    args = parser.parse_args()

    cache = {}

    def get(name: str):
        if name not in cache:
            cache[name] = load_json(name)
        return cache[name]

    builders = {
        "fig1": lambda: make_fig1(get("exp1_3d_hk_fredholm.json")),
        "fig2": lambda: make_fig2(
            get("exp1_3d_hk_fredholm.json"),
            get("exp5_interacting_3d_coulomb.json"),
            get("exp7_bregman_w2_my.json"),
        ),
        "fig3": lambda: make_fig3(get("exp6_r3_weighted_hk.json")),
        "fig4": lambda: make_fig4(
            get("exp2_3d_obstructions.json"),
            get("exp7_bregman_w2_my.json"),
        ),
        "fig5": lambda: make_fig5(get("exp8_stage3_nodal_and_global.json")),
        "fig6": lambda: make_fig6(get("exp9_stage4_interacting_global.json")),
        "fig7": lambda: make_fig7(get("exp10_stage5_interacting_pure_vs_ensemble.json")),
        "fig8": lambda: make_fig8(get("exp11_stage6_open_r3_vrep.json")),
        "fig9": lambda: make_fig9(get("exp12_stage7_unconditional_carleman_and_open_vrep.json")),
    }

    targets = [args.only] if args.only else [f"fig{i}" for i in range(1, 10)]
    for name in targets:
        p = builders[name]()
        print(f"Generated {p} ({os.path.getsize(p)} bytes)")


if __name__ == "__main__":
    main()
