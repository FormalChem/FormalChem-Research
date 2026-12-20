#!/usr/bin/env python3
"""
10-second exact convex dual evaluation of SYMMETRIC BATHTUB + LOWER-SIDE SCHUR-PSD:
  S_G[rho] := (1/2) c0 * I43 + inf_{mu(x)>=0} { int rho(x) mu(x) dx
              + (1/2) int int (1/|x-y| + G_off(x,y) - mu(x) - mu(y))_+ rho(x) rho(y) dx dy }
Guaranteed:
  -E_x[gamma] <= S_G[rho] <= Local-Majorant(G)[rho]  for ALL 0 <= gamma <= I and ALL rho!
Tests:
  1. G = M1 (delta_h_exact_result.npz, C_local = 1.094087)
  2. G = M2-like / scaled M1 (sf = 1.0, 0.9, 0.75, 0.5)
  3. G = M1(s) with NON-LOCAL scale? No, first test local scale a(x) = rho(x)^{1/3}!
  4. ALSO compares optimal mu*(r) against rigid local alpha * a(r)!
"""
import math
import time
import numpy as np
from scipy.optimize import minimize
from test_lower_schur_bathtub import lane_emden_profile, C_PS, C1_SHARP, C_DIRAC
from test_kf_actual_m1 import build_fast_m1_interpolator


def eval_symmetric_bathtub(rc, vol, rho, G_off, c0_2x, alpha_init=0.728, n_t=32):
    ts, wts = np.polynomial.legendre.leggauss(n_t)
    wts = 0.5 * wts
    n_r = len(rc)
    a = np.maximum(rho, 1e-30) ** (1.0 / 3.0)
    m_r = rho * vol  # mass of each shell
    I43 = float(np.sum((rho ** (4.0 / 3.0)) * vol))

    # Precompute K[i, j, m] = 1/d + G_off(a_i, a_j, d) for i, j in 0..n_r-1, m in 0..n_t-1
    r_i = rc[:, None, None]
    r_j = rc[None, :, None]
    t_m = ts[None, None, :]
    d2 = r_i**2 + r_j**2 - 2.0 * r_i * r_j * t_m
    d = np.sqrt(np.maximum(d2, 1e-18))
    a_i = np.broadcast_to(a[:, None, None], d.shape)
    a_j = np.broadcast_to(a[None, :, None], d.shape)
    K = 1.0 / d + G_off(a_i, a_j, d)
    # Pair weights W[i, j, m] = 0.5 * m_i * m_j * wt_m
    W = 0.5 * (m_r[:, None, None] * m_r[None, :, None] * wts[None, None, :])

    def obj_and_grad(mu):
        # mu: (n_r,)
        excess = K - mu[:, None, None] - mu[None, :, None]
        pos = excess > 0.0
        val = float(np.dot(m_r, mu) + np.sum(W[pos] * excess[pos]))
        # Gradient wrt mu_i: m_i - sum_{j,m: pos} (W[i,j,m] + W[j,i,m]) = m_i - 2 * sum_{j,m: pos} W[i,j,m]
        g_pos = np.where(pos, W, 0.0)
        grad = m_r - 2.0 * np.sum(g_pos, axis=(1, 2))
        return val, grad

    mu0 = alpha_init * a
    val_local, _ = obj_and_grad(mu0)
    res = minimize(obj_and_grad, mu0, jac=True, method="L-BFGS-B", bounds=[(0.0, None)] * n_r,
                   options={"ftol": 1e-13, "gtol": 1e-10, "maxiter": 300})
    c_opt = (0.5 * c0_2x * I43 + res.fun) / I43
    c_loc = (0.5 * c0_2x * I43 + val_local) / I43
    return c_opt, c_loc, res.x, a


def main():
    interp, c0_raw, C_local, alpha_loc = build_fast_m1_interpolator()

    rc_le, _, vol_le, rho_le1 = lane_emden_profile(60)
    ed_b = np.linspace(0.0, 1.0, 61)
    rc_b = 0.5 * (ed_b[:-1] + ed_b[1:])
    vol_b = (4.0 * math.pi / 3.0) * (ed_b[1:] ** 3 - ed_b[:-1] ** 3)
    rho_b1 = np.ones_like(rc_b) / (4.0 * math.pi / 3.0)
    rho_ch2 = np.where(rc_b < 0.35, 24.0, 1.0)
    rho_ch2 = rho_ch2 / float(np.sum(rho_ch2 * vol_b)) * 2.0
    rho_osc = (1.0 + 0.85 * np.cos(4.0 * math.pi * rc_b)) ** 2
    rho_osc = rho_osc / float(np.sum(rho_osc * vol_b)) * 3.0
    ed_g = np.linspace(0.0, 5.0, 61)
    rc_g = 0.5 * (ed_g[:-1] + ed_g[1:])
    vol_g = (4.0 * math.pi / 3.0) * (ed_g[1:] ** 3 - ed_g[:-1] ** 3)
    rho_g1 = np.exp(-rc_g ** 2); rho_g1 /= float(np.sum(rho_g1 * vol_g))
    rho_exp1 = np.exp(-2.0 * rc_g); rho_exp1 /= float(np.sum(rho_exp1 * vol_g))

    densities = [
        ("LE_1", rc_le, vol_le, rho_le1),
        ("LE_1.5", rc_le, vol_le, 1.5 * rho_le1),
        ("LE_2", rc_le, vol_le, 2.0 * rho_le1),
        ("LE_5", rc_le, vol_le, 5.0 * rho_le1),
        ("LE_20", rc_le, vol_le, 20.0 * rho_le1),
        ("Ball_1", rc_b, vol_b, rho_b1),
        ("Ball_5", rc_b, vol_b, 5.0 * rho_b1),
        ("Ball_50", rc_b, vol_b, 50.0 * rho_b1),
        ("CH_2", rc_b, vol_b, rho_ch2),
        ("CH_5", rc_b, vol_b, 2.5 * rho_ch2),
        ("Osc_3", rc_b, vol_b, rho_osc),
        ("Gau_1", rc_g, vol_g, rho_g1),
        ("Gau_2", rc_g, vol_g, 2.0 * rho_g1),
        ("Exp_1", rc_g, vol_g, rho_exp1),
        ("Exp_2", rc_g, vol_g, 2.0 * rho_exp1),
    ]

    for sf in [1.0, 0.85]:
        def G_off(s1, s2, r, sf=sf):
            smax = np.maximum(s1, s2)
            smin = np.minimum(s1, s2)
            th = np.clip(smin / np.maximum(smax, 1e-30), 1e-3, 1.0)
            u = smax * r
            pts = np.stack([th.ravel(), np.minimum(u.ravel(), 30.0)], axis=-1)
            phi_v = interp(pts).reshape(r.shape)
            return sf * phi_v / np.maximum(r, 1e-18)

        c0_2x = 2.0 * sf * c0_raw
        print(f"\n=== SYMMETRIC BATHTUB S_G[rho]/I43 (scale={sf:.2f}, c0={sf*c0_raw:.4f}, target={C_PS:.7f}) ===")
        mx_opt = 0.0; mx_name = ""
        for name, rc, vol, rho in densities:
            c_opt, c_loc, mu_opt, a = eval_symmetric_bathtub(rc, vol, rho, G_off, c0_2x, alpha_init=alpha_loc)
            if c_opt > mx_opt:
                mx_opt = c_opt; mx_name = name
            ratio_mu = mu_opt / np.maximum(a, 1e-12)
            print(f"  {name:8s}: S_G(opt mu)={c_opt:.7f} (F_x={c_opt/C_DIRAC:.7f}) | rigid_local={c_loc:.7f} | mu/a in [{ratio_mu.min():.3f}, {ratio_mu.max():.3f}]")
        flag = " *** ALL STRICTLY BELOW PERDEW-SUN 1.0924372!! ***" if mx_opt < C_PS else ""
        print(f"  --> MAX S_G = {mx_opt:.7f} at {mx_name}{flag}")


if __name__ == "__main__":
    main()
