"""
generate_figures.py --
Generate 4 publication-grade vector PDF figures for the manuscript:
  1. fig1_majorant_annulus.pdf:
       Left: Quartic majorant phi(r) showing unique r_min < r_* < r_max, spurious-free annulus,
             and collapse onto critical fold phi(r_*) = 0.
       Right: Exact 2x critical coupling & 4x spurious-free radius domination vs Rohwedder-Schneider
              across coupling ratio 2 M_2 beta_0 in [0, 1].
  2. fig2_real_molecules_suite.pdf:
       2x2 multi-electron ab initio benchmark panel:
         (a) STO-3G Rectangular H4 (R2 = 2.6..5.0 a0)
         (b) STO-3G Full 26D Oblique-Trapezoid H4 (quartic CCSD, Hy = 2.1..3.5 a0)
         (c) STO-3G BeH2 C2v Insertion Path CAS(4e,4o) (quartic CCSD, z = 0..4.0 a0)
         (d) STO-3G N2 Triple-Bond Dissociation CAS(6e,6o) (6e/12SO, R = 1.85..2.50 a0)
       highlighting the shaded RS-FAIL / Kantorovich-PASS certification window in every system!
  3. fig3_saddle_node_complex.pdf:
       Left: Exact 2-pair 4e (H4/BeH2) symmetric fold bifurcation & zero-slack Kantorovich collapse
             (Delta -> Delta_crit = 0.5657: x_phys = -r_min and x_spur = -r_max collide and turn complex!).
       Right: All real and complex-amplitude roots in the displayed energy window from the exact
              7D spin-flip-even rational Cramer resolvent for stretched linear STO-3G H4 (R = 1.5..4.5 a0).
  4. fig4_ccd_breakdown_phase.pdf:
       Panel (a): complete (d, n) CCD quadruple-excitation regime map (linear, global complete
             intersections with exact CC degree, the reducible boundary cell (4,12), the hole-fixed
             range d = 4, v >= 9, and the universal syzygy quadrant bounded by v = 6).
       Panel (b): Jacobian singular value spectrum on Z(5,10) (rank 25/25) vs Z(5,11) (rank 70/75;
             the corank-five cliff is driven by the five exterior-contraction syzygies).
"""
from __future__ import annotations
import json
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from cutA_ccd_4e_5e import build_ccd_quad_structure
from cutB_stretched_h4_and_beh2 import exact_ccd_all_roots_from_coords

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


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85))
    fig.subplots_adjust(wspace=0.28)

    # Panel A: Quartic majorant phi(r) at BeH2 z=2.62 (M2=1.30, M3=0.97, M4=0.40) for subcritical, critical, supercritical beta0
    M2, M3, M4 = 1.30, 0.97, 0.40
    r = np.linspace(0.0, 1.30, 400)
    # Find r_star: M2*r + (M3/2)*r^2 + (M4/6)*r^3 = 1
    r_star = min(float(x.real) for x in np.roots([M4/6, M3/2, M2, -1.0]) if abs(x.imag) < 1e-9 and x.real > 0)
    beta_crit = r_star - 0.5*M2*r_star**2 - (M3/6)*r_star**3 - (M4/24)*r_star**4
    b_sub = 0.6304 * beta_crit
    b_sup = 1.25 * beta_crit

    def phi(rv, b):
        return b - rv + 0.5*M2*rv**2 + (M3/6)*rv**3 + (M4/24)*rv**4

    y_sub = phi(r, b_sub)
    y_crit = phi(r, beta_crit)
    y_sup = phi(r, b_sup)

    roots_sub = sorted(float(x.real) for x in np.roots([M4/24, M3/6, M2/2, -1.0, b_sub]) if abs(x.imag) < 1e-9 and x.real > 0)
    r_min, r_max = roots_sub[0], roots_sub[1]

    ax1.axhline(0, color="#444444", lw=0.8, ls="--")
    ax1.axvspan(r_min, r_max, color="#cfe8f3", alpha=0.55, label=r"Spurious-free annulus $(r_{\min}, r_{\max})$")
    ax1.plot(r, y_sub, color="#0b5394", lw=2.0, label=r"Subcritical ($\phi(r_*) < 0$)")
    ax1.plot(r, y_crit, color="#d95f02", lw=1.8, ls="-.", label=r"Critical fold ($\phi(r_*) = 0$)")
    ax1.plot(r, y_sup, color="#b2182b", lw=1.5, ls=":", label=r"Supercritical ($\phi(r_*) > 0$)")
    ax1.scatter([r_min, r_max], [0, 0], color="#0b5394", s=34, zorder=5)
    ax1.scatter([r_star], [0], color="#d95f02", marker="D", s=36, zorder=5)
    ax1.annotate(r"$r_{\min}$", xy=(r_min, 0), xytext=(r_min - 0.08, 0.09), fontsize=9.5, color="#0b5394")
    ax1.annotate(r"$r_*$", xy=(r_star, 0), xytext=(r_star - 0.025, -0.08), fontsize=9.5, color="#d95f02")
    ax1.annotate(r"$r_{\max}$", xy=(r_max, 0), xytext=(r_max + 0.02, 0.09), fontsize=9.5, color="#0b5394")
    ax1.set_xlim(0, 1.25)
    ax1.set_ylim(-0.22, 0.36)
    ax1.set_xlabel(r"Amplitude norm radius $r = \|t\|$")
    ax1.set_ylabel(r"Quartic majorant $\phi(r) = \psi(r) - r$")
    ax1.set_title(r"(a) Quartic Majorant & Annulus Collapse ($\mathrm{BeH}_2$)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax1.grid(alpha=0.22, lw=0.5)

    # Panel B: Exact 2x critical coupling and 4x spurious-free radius vs Rohwedder-Schneider (quadratic truncation)
    eta = np.linspace(0.001, 0.9999, 500)  # eta = 2 * M2 * beta0 in (0, 1)
    rmin_dimless = 1.0 - np.sqrt(1.0 - eta)
    rmax_dimless = 1.0 + np.sqrt(1.0 - eta)
    eta_rs = eta[eta < 0.5]
    R_rs_max = 0.5 * (1.0 - np.sqrt(1.0 - 2.0 * eta_rs))  # RS existence ball upper? Actually R_RS <= 1/(2 M2) -> M2*R <= 0.5

    ax2.axvspan(0.5, 1.0, color="#fdebd0", alpha=0.55, label=r"RS fails / Theorem 2.5 passes ($2\times$ coupling)")
    ax2.fill_between(eta, rmin_dimless, rmax_dimless, color="#cfe8f3", alpha=0.55, label=r"Spurious-free open annulus $(r_{\min}, r_{\max})$")
    ax2.plot(eta, rmax_dimless, color="#0b5394", lw=2.0, label=r"$M_2 r_{\max} = 1 + \sqrt{1 - 2M_2\beta_0} \to 2$")
    ax2.plot(eta, rmin_dimless, color="#1b7837", lw=2.0, label=r"$M_2 r_{\min} = 1 - \sqrt{1 - 2M_2\beta_0}$")
    ax2.axhline(0.5, color="#b2182b", lw=1.6, ls="--", label=r"RS margin-optimal radius $M_2 R_{\mathrm{RS}} = \frac{1}{2}$")
    ax2.axvline(0.5, color="#b2182b", lw=1.1, ls=":")
    ax2.annotate(r"$4\times$ wider than $R_{\mathrm{RS}}$" "\n" r"($2/M_2$ vs $1/(2M_2)$)",
                 xy=(0.04, 1.97), xytext=(0.06, 1.05),
                 arrowprops=dict(arrowstyle="->", color="#0b5394", lw=1.0), fontsize=8.1, color="#0b5394")
    ax2.annotate(r"Quadratic fold" "\n" r"$2M_2\beta_0 = 1$",
                 xy=(1.0, 1.0), xytext=(0.66, 0.25),
                 arrowprops=dict(arrowstyle="->", color="#d95f02", lw=1.0), fontsize=8.5, color="#d95f02")
    ax2.set_xlim(0, 1.03)
    ax2.set_ylim(0, 2.15)
    ax2.set_xlabel(r"Dimensionless coupling $\eta = 2 M_2 \beta_0$")
    ax2.set_ylabel(r"Normalized radius $M_2 r$")
    ax2.set_title(r"(b) $2\times$ Coupling & $4\times$ Radius Domination over RS")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.5)
    ax2.grid(alpha=0.22, lw=0.5)

    out = FIG_DIR / "fig1_majorant_annulus.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    with open(DATA_DIR / "w46_real_molecules.json", encoding="utf-8") as f:
        data = json.load(f)

    fig, axes = plt.subplots(2, 2, figsize=(9.6, 7.0))
    fig.subplots_adjust(hspace=0.34, wspace=0.26)

    panels = [
        (axes[0, 0], data["h4_rect"], "R2", r"Rectangular separation $R_2\ (a_0)$",
         r"(a) STO-3G Rectangular $\mathrm{H}_4$ ($D_{2h}$, 10D CCD=CCSD)", True),
        (axes[0, 1], data["h4_trap"], "Hy", r"Trapezoidal height $H_y\ (a_0)$",
         r"(b) STO-3G Oblique-Trapezoid $\mathrm{H}_4$ (26-var Quartic CCSD)", True),
        (axes[1, 0], data["beh2_insertion"], "z", r"Insertion coordinate $z\ (a_0)$",
         r"(c) STO-3G $\mathrm{BeH}_2$ $C_{2v}$ Insertion (CAS(4e,4o) Quartic CCSD)", False),
        (axes[1, 1], [r for r in data["n2_cas66"] if r["R"] <= 2.40], "R", r"Bond length $R(\mathrm{N\!-\!N})\ (a_0)$",
         r"(d) STO-3G $\mathrm{N}_2$ Triple-Bond CAS(6e,6o) (51D CCSD=CCD)", False),
    ]

    for ax, rows, xkey, xlabel, title, invert_x in panels:
        xs = np.array([r[xkey] for r in rows], dtype=float)
        rs = np.array([r["rs_ratio"] for r in rows], dtype=float)
        kt = np.array([r["kant_ratio"] for r in rows], dtype=float)

        # Shade region where RS > 1 and Kant < 1
        win = (rs > 1.0) & (kt < 1.0)
        if np.any(win):
            # Highlight each certified advantage point with vertical light green band
            ax.fill_between(xs, 0, np.maximum(rs, 1.0), where=win, interpolate=True,
                            color="#d9f0d3", alpha=0.65, label="RS-type fails / Thm. 2.5 certifies")

        ax.axhline(1.0, color="#333333", lw=1.0, ls="--", label="Certification threshold (= 1)")
        ax.plot(xs, rs, "s--", color="#b2182b", lw=1.6, ms=5.0, label=r"RS-type margin ($\beta_0/\beta_{\mathrm{RS}}$)")
        ax.plot(xs, kt, "o-", color="#0b5394", lw=2.0, ms=5.2, label=r"Theorem 2.5 ($\beta_0/\beta_{\mathrm{K}}$)")

        # Mark certified points (Kant < 1 and RS > 1) with stars
        if np.any(win):
            ax.scatter(xs[win], kt[win], color="#1b7837", marker="*", s=95, zorder=6, label="Certified advantage points")

        ax.set_xlabel(xlabel)
        ax.set_ylabel(r"Coupling ratio ($\!<\!1$: certified)")
        ax.set_title(title, fontsize=9.8)
        if xkey == "z":
            ax.set_ylim(0, 3.2)
            ax.annotate("Avoided crossing ($z=3.0$)\nRS=13.9120, Kt=7.0397", xy=(2.75, 2.95), xytext=(0.22, 2.42),
                        arrowprops=dict(arrowstyle="->", color="#555555", lw=0.9), fontsize=7.6)
        elif xkey == "R":
            ax.set_ylim(0, 3.2)
            ax.axvline(2.068, color="#1b7837", lw=0.9, ls=":")
            ax.annotate(r"$R_{\mathrm{eq}}=2.068\,a_0$", xy=(2.068, 0.82), xytext=(1.92, 0.22),
                        arrowprops=dict(arrowstyle="->", color="#1b7837", lw=0.9), fontsize=8.0, color="#1b7837")
        else:
            ax.set_ylim(0, min(3.6, float(np.max(rs)) * 1.1))
        if invert_x:
            ax.invert_xaxis()
        ax.grid(alpha=0.22, lw=0.5)
        if ax is axes[0, 0]:
            ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.4)

    out = FIG_DIR / "fig2_real_molecules_suite.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85))
    fig.subplots_adjust(wspace=0.30)

    # Panel A: Exact 2-pair symmetric fold bifurcation & zero-slack Kantorovich collapse (v=0.20, u=0.80, c=0)
    v, u = 0.20, 0.80
    a2 = u - 2.0 * v  # 0.40
    D_crit = 2.0 * math.sqrt(v * a2)
    D_rs = 2.0 * math.sqrt(2.0 * v * a2)

    D_above = np.linspace(D_crit + 1e-6, 1.20, 400)
    disc_a = D_above**2 - 4.0 * v * a2
    x_phys = (-D_above + np.sqrt(disc_a)) / (2.0 * a2)
    x_spur = (-D_above - np.sqrt(disc_a)) / (2.0 * a2)
    # Note: |x_phys| = r_min, |x_spur| = r_max IDENTICALLY!

    D_below = np.linspace(0.25, D_crit, 200)
    re_c = -D_below / (2.0 * a2)
    im_c = np.sqrt(np.maximum(0.0, 4.0 * v * a2 - D_below**2)) / (2.0 * a2)

    ax1.axvspan(D_crit, D_rs, color="#d9f0d3", alpha=0.55, label=r"RS-type fails / Thm. 2.5 tight ($\Delta_{\mathrm{crit}} < \Delta < \Delta_{\mathrm{RS}}$)")
    ax1.axvspan(0.25, D_crit, color="#fde0dd", alpha=0.55, label=r"No real symmetric root ($\mathcal{D}_{\mathrm{sym}} < 0$)")
    ax1.plot(D_above, -x_phys, color="#0b5394", lw=2.2, label=r"$|x_{\mathrm{phys}}| = r_{\min}$ (exact match)")
    ax1.plot(D_above, -x_spur, color="#d95f02", lw=2.2, ls="--", label=r"$|x_{\mathrm{spur}}| = r_{\max}$ (exact match)")
    ax1.plot(D_below, -re_c, color="#7b3294", lw=1.8, ls="-.", label=r"$|\mathrm{Re}(x_\pm)|$ (complex pair)")
    ax1.plot(D_below, im_c, color="#7b3294", lw=1.4, ls=":", label=r"$|\mathrm{Im}(x_\pm)|$ (complex pair)")
    ax1.scatter([D_crit], [D_crit / (2 * a2)], color="#b2182b", s=55, zorder=6, label=r"Fold point ($\det J = 0$)")
    ax1.axvline(D_rs, color="#b2182b", lw=1.1, ls=":")
    ax1.set_xlim(0.25, 1.20)
    ax1.set_ylim(0.0, 2.7)
    ax1.set_xlabel(r"Orbital gap parameter $\Delta$ ($v=0.20, u=0.80, c=0$)")
    ax1.set_ylabel(r"Amplitude magnitude $|x|$ (and $\mathrm{Im}\,x$)")
    ax1.set_title(r"(a) Fold Disappearance & Zero-Slack Collapse")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.2)
    ax1.grid(alpha=0.22, lw=0.5)

    # Panel B: ALL Real & Complex-Conjugate CCD Roots in the 7D Spin-Flip-Even Resolvent of Linear STO-3G H4
    # Computed via exact 7D rational Cramer resolvent + 80-digit nroots/Newton polish + exact Cramer reconstruction!
    import mpmath as mp
    import sympy as sp
    from cutB_bifurcation_and_uniqueness import (
        sto3g_h_integrals, run_rhf as run_rhf_h4, build_spinorb_fock_and_eri, build_fci_matrix_from_integrals
    )
    from sqtools import apply_string

    mp.mp.dps = 80
    E_sym = sp.Symbol("E")
    R_vals = [1.5, 1.75, 2.0, 2.25, 2.5, 3.0, 3.5, 4.0, 4.5]
    e_fci_l = []
    e_real_pts = []
    e_cplx_re = []
    scale_q = 10 ** 10

    def poly_to_mp(poly):
        return [mp.mpf(int(c.p)) / mp.mpf(int(c.q)) for c in poly.all_coeffs()]

    def eval_poly_mp(coeffs, z_val):
        acc = mp.mpc(0)
        for c in coeffs:
            acc = acc * z_val + c
        return acc

    for R in R_vals:
        coords = np.array([[0.0, 0.0, -1.5 * R], [0.0, 0.0, -0.5 * R], [0.0, 0.0, 0.5 * R], [0.0, 0.0, 1.5 * R]])
        S, Hc, ERI, Enuc = sto3g_h_integrals(coords, np.ones(4))
        _, _, C = run_rhf_h4(S, Hc, ERI, n_occ=2)
        h_so, g_so, _, _ = build_spinorb_fock_and_eri(Hc, ERI, C)
        H_fci, basis = build_fci_matrix_from_integrals(h_so, g_so, 4)
        e_fci_l.append(float(np.linalg.eigvalsh(H_fci)[0]) + Enuc)

        ref = (0, 1, 2, 3); quad = (4, 5, 6, 7)
        idx_map = {det: k for k, det in enumerate(basis)}
        ridx, qidx = idx_map[ref], idx_map[quad]
        doubles = []
        for i in range(4):
            for j in range(i + 1, 4):
                for a in range(4, 8):
                    for b in range(a + 1, 8):
                        if (i % 2 + j % 2) != (a % 2 + b % 2): continue
                        sgn, det = apply_string([("c", a), ("c", b), ("a", j), ("a", i)], ref)
                        doubles.append((idx_map[det], sgn, (a, b), (i, j), det))
        sym_d = [d_ for d_ in doubles if abs(H_fci[d_[0], ridx]) > 1e-12 or abs(H_fci[d_[0], qidx]) > 1e-12]
        m = len(sym_d)
        det_to_k = {sym_d[k][4]: k for k in range(m)}
        P_flip = np.zeros((m, m))
        for k in range(m):
            k2 = det_to_k[tuple(sorted(p ^ 1 for p in sym_d[k][4]))]
            gk = sym_d[k][1] * H_fci[sym_d[k][0], ridx]; gk2 = sym_d[k2][1] * H_fci[sym_d[k2][0], ridx]
            bk = sym_d[k][1] * H_fci[sym_d[k][0], qidx]; bk2 = sym_d[k2][1] * H_fci[sym_d[k2][0], qidx]
            sgn_f = (1.0 if gk * gk2 > 0 else -1.0) if abs(gk) > 1e-10 else (1.0 if bk * bk2 > 0 else -1.0)
            P_flip[k2, k] = sgn_f
        even_cols = []; seen = set()
        for k in range(m):
            if k in seen: continue
            k2 = int(np.argmax(np.abs(P_flip[:, k]))); sgn_f = P_flip[k2, k]
            if k == k2:
                if sgn_f > 0: v = np.zeros(m); v[k] = 1.0; even_cols.append(v)
                seen.add(k)
            else:
                v = np.zeros(m); v[k] = 1.0 / math.sqrt(2.0); v[k2] = sgn_f / math.sqrt(2.0); even_cols.append(v)
                seen.add(k); seen.add(k2)
        U_even = np.column_stack(even_cols)
        q_pairs = []
        for k in range(m):
            _, _, (ak, bk), (ik, jk), _ = sym_d[k]
            s1 = apply_string([("c", ak), ("c", bk), ("a", jk), ("a", ik)], ref)
            for l in range(k + 1, m):
                _, _, (al, bl), (il, jl), _ = sym_d[l]
                s2 = apply_string([("c", al), ("c", bl), ("a", jl), ("a", il)], s1[1])
                if s2 is not None and s2[1] == quad: q_pairs.append((s1[0] * s2[0], k, l))
        h00_f = float(H_fci[ridx, ridx])
        g_f = np.array([sym_d[k][1] * H_fci[sym_d[k][0], ridx] for k in range(m)])
        b_f = np.array([sym_d[k][1] * H_fci[sym_d[k][0], qidx] for k in range(m)])
        A_f = np.array([[sym_d[k][1] * sym_d[l][1] * H_fci[sym_d[k][0], sym_d[l][0]] for l in range(m)] for k in range(m)])
        Sq_f = np.zeros((m, m))
        for sgn, k, l in q_pairs: Sq_f[k, l] = Sq_f[l, k] = 0.5 * sgn
        g7 = U_even.T @ g_f; b7 = U_even.T @ b_f; A7 = U_even.T @ A_f @ U_even; Sq7 = U_even.T @ Sq_f @ U_even

        to_Q = lambda x: sp.Rational(int(round(float(x) * scale_q)), scale_q)
        h00_q = to_Q(h00_f)
        A_q = [[to_Q(A7[i, j]) for j in range(7)] for i in range(7)]
        Sq_q = [[to_Q(Sq7[i, j]) if abs(Sq7[i, j]) > 1e-12 else sp.Rational(0) for j in range(7)] for i in range(7)]
        M_E = sp.Matrix(A_q) - E_sym * sp.eye(7)
        g_q = sp.Matrix([to_Q(x) for x in g7]); b_q = sp.Matrix([to_Q(x) for x in b7])
        P_p = sp.Poly(M_E.det(), E_sym, domain=sp.QQ)
        U_v = []; V_v = []
        for i in range(7):
            Mg = M_E.copy(); Mg[:, i] = g_q; Mb = M_E.copy(); Mb[:, i] = b_q
            U_v.append(sp.Poly(-Mg.det(), E_sym, domain=sp.QQ))
            V_v.append(sp.Poly(-Mb.det(), E_sym, domain=sp.QQ))
        D_p = sum((sp.Poly(g_q[i], E_sym, domain=sp.QQ) * V_v[i] for i in range(7)), sp.Poly(0, E_sym, domain=sp.QQ))
        hU_p = sum((sp.Poly(g_q[i], E_sym, domain=sp.QQ) * U_v[i] for i in range(7)), sp.Poly(0, E_sym, domain=sp.QQ))
        N_p = P_p * sp.Poly(E_sym - h00_q, E_sym, domain=sp.QQ) - hU_p
        W_v = [sp.div(D_p * U_v[i] + N_p * V_v[i], P_p, E_sym, domain=sp.QQ)[0] for i in range(7)]
        qW = sp.Poly(0, E_sym, domain=sp.QQ)
        for i in range(7):
            for j in range(7):
                if Sq_q[i][j] != 0:
                    qW += sp.Poly(Sq_q[i][j], E_sym, domain=sp.QQ) * W_v[i] * W_v[j]
        F_c = N_p * D_p - qW
        for bad in (D_p, P_p):
            while True:
                gg = sp.gcd(F_c, bad)
                if gg.degree() == 0: break
                F_c = sp.div(F_c, gg, E_sym, domain=sp.QQ)[0]

        # 80-digit mpmath root-finding and exact rational Cramer amplitude reconstruction
        F_mp = poly_to_mp(F_c)
        D_mp = poly_to_mp(D_p)
        W_mp = [poly_to_mp(W_v[i]) for i in range(7)]
        h00_mp = mp.mpf(int(h00_q.p)) / mp.mpf(int(h00_q.q))
        g_mp = [mp.mpf(int(g_q[i].p)) / mp.mpf(int(g_q[i].q)) for i in range(7)]
        b_mp = [mp.mpf(int(b_q[i].p)) / mp.mpf(int(b_q[i].q)) for i in range(7)]
        A_mp = [[mp.mpf(int(A_q[i][j].p)) / mp.mpf(int(A_q[i][j].q)) for j in range(7)] for i in range(7)]
        Sq_mp = [[mp.mpf(int(Sq_q[i][j].p)) / mp.mpf(int(Sq_q[i][j].q)) for j in range(7)] for i in range(7)]
        Enuc_mp = mp.mpf(repr(float(Enuc)))

        F_d_mp = [F_mp[k] * (len(F_mp) - 1 - k) for k in range(len(F_mp) - 1)]
        E_roots_sp = F_c.nroots(n=80, maxsteps=2000)
        E_roots = []
        for Er_sp in E_roots_sp:
            re_s, im_s = Er_sp.as_real_imag()
            Er = mp.mpc(mp.mpf(str(re_s.evalf(80))), mp.mpf(str(im_s.evalf(80))))
            for _ in range(4):
                fv = eval_poly_mp(F_mp, Er)
                dfv = eval_poly_mp(F_d_mp, Er)
                if abs(dfv) == 0:
                    break
                Er = Er - fv / dfv
            E_roots.append(Er)
        for Er in E_roots:
            D_val = eval_poly_mp(D_mp, Er)
            assert abs(D_val) > mp.mpf("1e-40"), f"Unexpected D(E)=0 root at R={R}, E={Er}"
            t7_mp = [eval_poly_mp(W_mp[i], Er) / D_val for i in range(7)]
            gt = sum(g_mp[i] * t7_mp[i] for i in range(7))
            q_val = sum(
                Sq_mp[i][j] * t7_mp[i] * t7_mp[j]
                for i in range(7) for j in range(7) if Sq_q[i][j] != 0
            )
            res_sq = mp.mpf(0)
            for i in range(7):
                At_i = sum(A_mp[i][j] * t7_mp[j] for j in range(7)) - h00_mp * t7_mp[i]
                f_i = g_mp[i] + At_i + b_mp[i] * q_val - gt * t7_mp[i]
                res_sq += abs(f_i) ** 2
            res_norm = mp.sqrt(res_sq)
            assert res_norm < mp.mpf("1e-40"), f"High-precision CC residual too large at R={R}: {res_norm}"
            Ev = h00_mp + gt + Enuc_mp
            Ev_re = float(Ev.real)
            if -2.25 <= Ev_re <= -1.15:
                max_im_t = max(abs(x.imag) for x in t7_mp)
                if max_im_t < mp.mpf("1e-12") and abs(Ev.imag) < mp.mpf("1e-12"):
                    e_real_pts.append((R, Ev_re))
                else:
                    e_cplx_re.append((R, Ev_re))
    print(f"  fig3(b) linear H4 window [-2.25, -1.15]: {len(e_real_pts)} real + {len(e_cplx_re)} complex = {len(e_real_pts) + len(e_cplx_re)} total deflated D(E)!=0 roots")

    ax2.plot(R_vals, e_fci_l, "k-", lw=2.0, label="Exact FCI ground state")
    if e_real_pts:
        rx, ry = zip(*e_real_pts)
        ax2.scatter(rx, ry, color="#0b5394", s=28, alpha=0.85, zorder=5, label="Real CCD solutions (7D even)")
    if e_cplx_re:
        cx, cy = zip(*e_cplx_re)
        ax2.scatter(cx, cy, color="#b2182b", marker="^", s=34, alpha=0.9, zorder=5, label=r"$\mathrm{Re}(E)$ of complex solution ($\mathrm{Im}\,t \neq 0$)")
    ax2.set_xlabel(r"Uniform linear $\mathrm{H}_4$ bond spacing $R\ (a_0)$")
    ax2.set_ylabel(r"Total electronic energy $E$ (Ha)")
    ax2.set_title(r"(b) STO-3G Linear $\mathrm{H}_4$: Deflated ($D(E)\neq0$) 7D Even Spectrum")
    ax2.set_ylim(-2.25, -1.15)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.6)
    ax2.grid(alpha=0.22, lw=0.5)

    out = FIG_DIR / "fig3_saddle_node_complex.pdf"
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig4():
    """Figure 4: (a) the complete $(d,n)$ regime map of quadruple-excitation CCD,
    (b) the corank cliff on $Z(5,11)$ driven by the five exterior-contraction syzygies.

    Callout layout: the three annotations sit in the empty lower-right wedge of the
    $(d,n)$ chart, stacked so that no leader line crosses another callout, a tick
    label or the dashed $v=6$ boundary; every arrow ends in a small open circle on
    the exact corner of its target cell.
    """
    C_BLUE, C_ORANGE, C_VERM, C_GREEN, C_PURPLE = (
        "#0072B2", "#E69F00", "#D55E00", "#009E73", "#CC79A7")

    regime_colors = {"linear": "#E8EEF5", "ci": C_BLUE, "boundary": C_ORANGE,
                     "hole": C_VERM, "syzygy": C_PURPLE}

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
            return "boundary" if v1 == 8 else "hole"
        if d1 == 5 and v1 == 5:
            return "ci"
        if v1 >= 6:
            return "syzygy"
        return None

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
            ax1.add_patch(plt.Rectangle((n - 0.5, d - 0.5), 1.0, 1.0,
                                        facecolor=regime_colors[reg], edgecolor="white", lw=0.9))

    # Boundary line v = 6 of the universal syzygy quadrant.  The label is boxed and
    # offset to the right of the line so that no dash strikes through the glyphs.
    dd = np.arange(5, 11, dtype=float)
    ax1.plot(dd + 6.0, dd, color="white", lw=1.15, ls=(0, (2.2, 1.8)), zorder=5)
    ax1.text(16.55, 9.52, r"$v=6$", color="#333333", fontsize=7.6, fontweight="bold",
             ha="left", va="center", zorder=9,
             bbox=dict(boxstyle="round,pad=0.16", facecolor="white",
                       edgecolor="#bbbbbb", lw=0.5, alpha=0.96))

    # Callouts into the empty lower-right wedge of the (d, n) triangle.  The three
    # blocks are stacked with disjoint vertical extents and point at cell corners.
    callouts = [
        ((12.45, 3.55), (15.62, 2.15),
         "(4,12): reducible\nglobal CI,\n" r"$\dim=98$, $100\cdot 2^{70}-1$"),
        ((11.45, 4.55), (15.62, 3.65),
         r"(5,11): reducible," "\n" r"smooth $p_{V5}$: rank 70," "\n"
         r"$\det=-18$, $\dim=80$"),
        ((12.45, 5.55), (15.62, 5.15),
         "(6,12): rank-30\nhole syzygy"),
    ]
    for xy, xytext, txt in callouts:
        ax1.annotate(txt, xy=xy, xytext=xytext, fontsize=6.6, ha="left", va="center",
                     color="#1a1a1a", zorder=9, linespacing=1.25,
                     bbox=dict(boxstyle="round,pad=0.22", facecolor="white",
                               edgecolor="#cccccc", lw=0.5, alpha=0.95),
                     arrowprops=dict(arrowstyle="-|>", color="#444444", lw=0.85,
                                     shrinkA=6, shrinkB=2, mutation_scale=7))
    ax1.scatter([c[0][0] for c in callouts], [c[0][1] for c in callouts],
                s=13, facecolor="white", edgecolor="#222222", lw=0.8, zorder=10)

    ax1.set_xlim(n_vals[0] - 0.5, n_vals[-1] + 0.5)
    ax1.set_ylim(d_vals[0] - 0.5, d_vals[-1] + 0.5)
    ax1.set_xticks(n_vals)
    ax1.set_yticks(d_vals)
    ax1.tick_params(axis="x", labelsize=7.8)
    ax1.set_xlabel(r"Total spin-orbitals $n = d + v$")
    ax1.set_ylabel(r"Occupied spin-orbitals $d$")
    ax1.set_title(r"(a) Regime Map in the $(d,n)$ Plane", pad=6)

    handles = [
        Patch(facecolor=regime_colors["linear"], edgecolor="gray", label=r"linear ($r=0$)"),
        Patch(facecolor=regime_colors["ci"], edgecolor="gray",
              label=r"global CI: $(4,8)$ 73, $(4,9)$ 1,823, $(4,10)$ 2,523,135,"),
        Patch(facecolor=regime_colors["ci"], edgecolor="gray",
              label=r"$\quad$ $(4,11)$ $3.20\times10^{12}$, $(5,10)$ $2.58\times10^{9}$"),
        Patch(facecolor=regime_colors["boundary"], edgecolor="gray",
              label=r"$(4,12)$ reducible global CI, $100\cdot 2^{70}-1$"),
        Patch(facecolor=regime_colors["hole"], edgecolor="gray",
              label=r"hole-fixed: $d=4$, $v\geq9$"),
        Patch(facecolor=regime_colors["syzygy"], edgecolor="gray",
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

    ax2.semilogy(np.arange(1, len(sv511) + 1), np.maximum(sv511, 1e-17), "s-", color=C_VERM,
                 lw=1.4, ms=3.0, label=r"$(5,11)$ sample: rank $70/75$")
    ax2.semilogy(np.arange(1, len(sv510) + 1), sv510, "o-", color=C_GREEN, lw=1.9, ms=4.2,
                 label=r"$(5,10)$ sample: rank $25/25$")
    ax2.axvline(70.5, color="#333333", lw=1.0, ls="--")
    ax2.text(69.9, 2.1, r"$r=70$", fontsize=7.2, ha="right", va="top", color="#333333")

    # Short leader from the empty gap straight down onto the cliff.
    ax2.annotate("five exterior-contraction\nsyzygies, " r"$\iota_{\xi}(t)\wedge q(t)\equiv 0$",
                 xy=(70.35, 2e-14), xytext=(69.0, 3e-11),
                 ha="right", va="center", fontsize=7.4, color=C_VERM, fontweight="bold",
                 arrowprops=dict(arrowstyle="-|>", color=C_VERM, lw=1.0,
                                 shrinkA=5, shrinkB=1, mutation_scale=7))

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


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print("ALL 4 VECTOR FIGURES GENERATED SUCCESSFULLY.")
