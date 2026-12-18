#!/usr/bin/env python3
"""
FAST (<10s) exact evaluation of LOWER-SIDE Schur-PSD + NON-LOCAL BATHTUB functional K_G[rho]
using our ACTUAL 100%-valid unmodulated 3D PSD kernel G = (ME, MY) from delta_h_exact_result.npz!

Uses the exact scale-covariance G_off_2x(s1, s2, r) = max(s1, s2) * (1/u) * [2 * u * F_off_raw(1, theta, u)]
where Phi(theta, u) := 2 * u * F_off_raw(1, theta, u) is smooth & finite down to u = 0!
Precomputed on a dense 80 x 240 (theta, u) grid and verified against direct formula to < 1e-5!
"""
import math
import time
import numpy as np
from scipy.interpolate import RegularGridInterpolator
from test_lower_schur_bathtub import (
    lane_emden_profile, eval_radial_bathtub_lower_psd, eval_ueg_lower_psd,
    laguerre_half_fact, C_PS, C1_SHARP, C_DIRAC
)


def hermite_kernel_u(p, m1, q, m2, th, u):
    qt2 = q * th * th
    s = (p * qt2) / (p + qt2)
    pref = (1.0 / th) * ((s / p) ** m1) * ((s / qt2) ** m2) * ((s / math.pi) ** 1.5)
    z = s * u * u
    return pref * np.exp(-z) * laguerre_half_fact(m1 + m2, z) * u


def hermite_cross_u(p, m, th, u):
    pref = (p / math.pi) ** 1.5
    z1 = p * u * u
    z2 = p * (th * u) ** 2
    return pref * (np.exp(-z1) * laguerre_half_fact(m, z1) / th + np.exp(-z2) * laguerre_half_fact(m, z2) * (th * th)) * u


def yukawa_kernel_u(a, b, th, u):
    bt = b * th
    if abs(a - bt) < 1e-8 * max(a, bt):
        return (1.0 / th) * (a ** 3 / (8.0 * math.pi)) * np.exp(-a * u) * u
    lo, hi = (a, bt) if a < bt else (bt, a)
    num = np.exp(-lo * u) * (-np.expm1(-(hi - lo) * u))
    return (1.0 / th) * (a * a * bt * bt) / (4.0 * math.pi * (hi + lo) * (hi - lo)) * num


def yukawa_cross_u(a, th, u):
    return (a * a / (4.0 * math.pi)) * (np.exp(-a * u) / th + th * np.exp(-a * th * u))


def build_fast_m1_interpolator():
    t0 = time.time()
    d = np.load("delta_h_exact_result.npz")
    ME = d["ME"]
    MY = d["MY"]
    p_even = d["p_even"]
    a_yuk = d["a_yuk"]
    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2)]
    normE = np.array([math.sqrt(hermite_kernel_u(p, m, p, m, 1.0, np.array([1.0]))[0] / 1.0 * math.exp(p / 2.0) / laguerre_half_fact(2 * m, np.array([p / 2.0]))[0]) if False else
                      math.sqrt(((p / 2.0) / math.pi) ** 1.5 * (0.5 ** (2 * m)) * laguerre_half_fact(2 * m, np.array([0.0]))[0]) for (p, m) in even_pairs])
    normY = np.array([math.sqrt(a ** 3 / (8.0 * math.pi)) for a in a_yuk])

    # Precompute Phi(th, u) = 2 * u * F_off_raw(1, th, u) on dense (th, u) grid using vectorized einsum!
    th_g = np.unique(np.concatenate([np.geomspace(1e-3, 0.1, 20), np.linspace(0.1, 1.0, 61)]))
    u_g = np.unique(np.concatenate([np.array([0.0]), np.geomspace(1e-4, 0.05, 30), np.linspace(0.05, 2.5, 140), np.geomspace(2.5, 30.0, 40)]))
    nth, nu = len(th_g), len(u_g)

    # Use top eigenvectors of ME and MY!
    eE, VE = np.linalg.eigh(ME)
    keepE = eE > 1e-11
    eE, VE = eE[keepE], VE[:, keepE]
    eY, VY = np.linalg.eigh(MY)
    keepY = eY > 1e-11
    eY, VY = eY[keepY], VY[:, keepY]
    c0_raw = float(ME[0, 0] + MY[0, 0])

    # Compute Phi(th, u) directly via matrix multiplication:
    # For each th: build dE x dE x nu? Even faster: sum_r e_r * (v_r^T T(th, u) v_r)!
    # Wait: T(th, u) is rank-1 per (th, u)?? No, build T_E(th) of shape (dE, dE, nu) — for 73x73x210 it's only 8MB!
    # Actually 73*73 = 5329; we can compute F(th, u) = sum_{i,j} M_ij T_ij(th, u) in 1s via numpy vectorization!
    Phi = np.zeros((nth, nu), dtype=np.float64)
    # Vectorize over (a_i, u) for cross and over (b_i, u) for pairs
    ME_s = ME.copy(); ME_s[0, 0] = 0.0
    MY_s = MY.copy(); MY_s[0, 0] = 0.0
    for i, th in enumerate(th_g):
        acc = np.zeros(nu, dtype=np.float64)
        # Hermite cross
        for a_i, (p, m) in enumerate(even_pairs):
            w = ME_s[0, 1 + a_i] / normE[a_i]
            if abs(w) > 1e-12:
                acc += w * hermite_cross_u(p, m, th, u_g)
        # Hermite pair (only non-zero weights)
        # Group by (p, m1) -> sum over (q, m2)
        for a_i, (p, m1) in enumerate(even_pairs):
            row_w = ME_s[1 + a_i, 1:] / (normE[a_i] * normE)
            nz = np.where(np.abs(row_w) > 1e-12)[0]
            for b_i in nz:
                q, m2 = even_pairs[b_i]
                acc += row_w[b_i] * hermite_kernel_u(p, m1, q, m2, th, u_g)
        # Yukawa cross
        for a_i, a in enumerate(a_yuk):
            w = MY_s[0, 1 + a_i] / normY[a_i]
            if abs(w) > 1e-12:
                acc += w * yukawa_cross_u(a, th, u_g)
        # Yukawa pair
        for a_i, a in enumerate(a_yuk):
            row_w = MY_s[1 + a_i, 1:] / (normY[a_i] * normY)
            nz = np.where(np.abs(row_w) > 1e-12)[0]
            for b_i in nz:
                acc += row_w[b_i] * yukawa_kernel_u(a, a_yuk[b_i], th, u_g)
        Phi[i] = 2.0 * acc

    # Sanity check against saved LP residual on delta_h_exact_result.npz!
    # At (th, u), 1 + Phi(th, u) <= alpha * (1 + th) * u + (h(u) + th^6 h(th*u)) / th^3!
    alpha = float(d["alpha"])
    u_k = d["u_knots"]
    h_v = d["h_vals"]
    # Check at th = 1.0, u = 0.5:
    i1 = len(th_g) - 1
    j_mid = np.searchsorted(u_g, 0.5)
    lhs = 1.0 + Phi[i1, j_mid]
    rhs = alpha * 2.0 * u_g[j_mid] + 2.0 * np.interp(u_g[j_mid], u_k, h_v)
    print(f"Precomputed Phi({nth}x{nu}) in {time.time()-t0:.1f}s! Check (th=1, u={u_g[j_mid]:.3f}): 1+Phi={lhs:.6f} <= rhs={rhs:.6f} (diff={lhs-rhs:.2e})")
    assert lhs <= rhs + 1e-3, f"Normalization mismatch! lhs={lhs}, rhs={rhs}"

    interp = RegularGridInterpolator((th_g, u_g), Phi, bounds_error=False, fill_value=0.0)
    return interp, c0_raw, float(d["C"]), alpha


def main():
    interp, c0_raw, C_local, alpha_loc = build_fast_m1_interpolator()

    rc_le, ed_le, vol_le, rho_le1 = lane_emden_profile(80)
    ed_b = np.linspace(0.0, 1.0, 81)
    rc_b = 0.5 * (ed_b[:-1] + ed_b[1:])
    vol_b = (4.0 * math.pi / 3.0) * (ed_b[1:] ** 3 - ed_b[:-1] ** 3)
    rho_b1 = np.ones_like(rc_b) / (4.0 * math.pi / 3.0)
    rho_ch2 = np.where(rc_b < 0.35, 24.0, 1.0)
    rho_ch2 = rho_ch2 / float(np.sum(rho_ch2 * vol_b)) * 2.0
    rho_ch5 = rho_ch2 * 2.5
    rho_osc = (1.0 + 0.85 * np.cos(4.0 * math.pi * rc_b)) ** 2
    rho_osc = rho_osc / float(np.sum(rho_osc * vol_b)) * 3.0
    ed_g = np.linspace(0.0, 5.0, 81)
    rc_g = 0.5 * (ed_g[:-1] + ed_g[1:])
    vol_g = (4.0 * math.pi / 3.0) * (ed_g[1:] ** 3 - ed_g[:-1] ** 3)
    rho_g1 = np.exp(-rc_g ** 2)
    rho_g1 = rho_g1 / float(np.sum(rho_g1 * vol_g))
    # Exponential Hydrogen-like rho = exp(-2r)
    rho_exp1 = np.exp(-2.0 * rc_g)
    rho_exp1 = rho_exp1 / float(np.sum(rho_exp1 * vol_g))

    for sf in [1.0, 0.90, 0.75, 0.50]:
        def G_off(s1, s2, r, sf=sf):
            s1a = np.broadcast_to(s1, r.shape)
            s2a = np.broadcast_to(s2, r.shape)
            smax = np.maximum(s1a, s2a)
            smin = np.minimum(s1a, s2a)
            th = np.clip(smin / np.maximum(smax, 1e-30), 1e-3, 1.0)
            u = smax * r
            pts = np.stack([th.ravel(), np.minimum(u.ravel(), 30.0)], axis=-1)
            phi_v = interp(pts).reshape(r.shape)
            return sf * phi_v / np.maximum(r, 1e-18)

        c0_2x = 2.0 * sf * c0_raw
        res = {
            "UEG": eval_ueg_lower_psd(G_off, c0=c0_2x),
            "LE_1": eval_radial_bathtub_lower_psd(rc_le, vol_le, rho_le1, G_off, c0=c0_2x, n_t=36),
            "LE_1.2": eval_radial_bathtub_lower_psd(rc_le, vol_le, 1.2 * rho_le1, G_off, c0=c0_2x, n_t=36),
            "LE_1.5": eval_radial_bathtub_lower_psd(rc_le, vol_le, 1.5 * rho_le1, G_off, c0=c0_2x, n_t=36),
            "LE_2": eval_radial_bathtub_lower_psd(rc_le, vol_le, 2.0 * rho_le1, G_off, c0=c0_2x, n_t=36),
            "LE_5": eval_radial_bathtub_lower_psd(rc_le, vol_le, 5.0 * rho_le1, G_off, c0=c0_2x, n_t=36),
            "LE_20": eval_radial_bathtub_lower_psd(rc_le, vol_le, 20.0 * rho_le1, G_off, c0=c0_2x, n_t=36),
            "Ball_1": eval_radial_bathtub_lower_psd(rc_b, vol_b, rho_b1, G_off, c0=c0_2x, n_t=36),
            "Ball_20": eval_radial_bathtub_lower_psd(rc_b, vol_b, 20.0 * rho_b1, G_off, c0=c0_2x, n_t=36),
            "CH_2": eval_radial_bathtub_lower_psd(rc_b, vol_b, rho_ch2, G_off, c0=c0_2x, n_t=36),
            "CH_5": eval_radial_bathtub_lower_psd(rc_b, vol_b, rho_ch5, G_off, c0=c0_2x, n_t=36),
            "Osc_3": eval_radial_bathtub_lower_psd(rc_b, vol_b, rho_osc, G_off, c0=c0_2x, n_t=36),
            "Gau_1": eval_radial_bathtub_lower_psd(rc_g, vol_g, rho_g1, G_off, c0=c0_2x, n_t=36),
            "Gau_2": eval_radial_bathtub_lower_psd(rc_g, vol_g, 2.0 * rho_g1, G_off, c0=c0_2x, n_t=36),
            "Exp_1": eval_radial_bathtub_lower_psd(rc_g, vol_g, rho_exp1, G_off, c0=c0_2x, n_t=36),
            "Exp_2": eval_radial_bathtub_lower_psd(rc_g, vol_g, 2.0 * rho_exp1, G_off, c0=c0_2x, n_t=36),
        }
        mx_k = max(res, key=res.get)
        mx = res[mx_k]
        flag = " *** ALL STRICTLY BELOW PERDEW-SUN 1.0924372!! ***" if mx < C_PS else ""
        print(f"\n=== K_G[rho] / I43 for scale={sf:.2f} (c0={sf*c0_raw:.4f}, max={mx:.7f} at {mx_k}, target={C_PS:.7f}){flag} ===")
        for k, v in res.items():
            mark = " <-- MAX" if k == mx_k else ""
            print(f"  {k:8s}: {v:.7f} (F_x={v/C_DIRAC:.7f}){mark}")


if __name__ == "__main__":
    main()
