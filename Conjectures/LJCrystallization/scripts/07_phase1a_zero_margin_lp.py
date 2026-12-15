#!/usr/bin/env python3
"""
Phase 1A Script 07: Zero-Margin High-Degree Self-Dual Fourier LP Convergence Audit
for 2D Untruncated (12,6) Lennard-Jones.

Uses the exact self-dual scale alpha = rho* = 2 / (sqrt(3) * a*^2) so that
  phi_n(u) = L_n(2*pi*u^2) * exp(-pi*u^2)
is an exact Fourier eigenbasis matched to Lambda_0 = a* A_2 / ell.
Includes the first 40 exact A2 shell radii and dual shell radii in the LP grid,
and checks how fast (e_tri - LB) converges as n_lag increases with ZERO artificial safety margin.
"""
import json
import math
import os
import time
import numpy as np
from scipy.optimize import linprog
from scipy.special import eval_genlaguerre, gamma, kv

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)

A_STAR = 0.9901936362873552
RHO_STAR = 2.0 / (math.sqrt(3.0) * A_STAR * A_STAR)
ELL = 1.0 / math.sqrt(RHO_STAR)
E_TRI = -3.3821234786110663


def a2_q_list(q_max=200):
    qs = set()
    lim = int(q_max ** 0.5) + 3
    for m in range(-lim, lim + 1):
        for n in range(-lim, lim + 1):
            q = m * m + m * n + n * n
            if 0 < q <= q_max:
                qs.add(q)
    return sorted(qs)


def h_norm_u(u, s, sig):
    return (1.0 + (u / sig) ** 2) ** (-0.5 * s)


def h_norm_hat_u(xi, s, sig):
    xi = np.asarray(xi, dtype=np.float64)
    nu = 0.5 * (s - 2.0)
    scale = sig ** s
    c0 = math.pi * (sig ** 2) / nu
    out = np.empty_like(xi)
    zmask = (xi == 0.0)
    out[zmask] = c0
    nz = ~zmask
    xnz = xi[nz]
    z = 2.0 * math.pi * sig * xnz
    pref = scale * 2.0 * math.pi / gamma(0.5 * s)
    out[nz] = pref * ((math.pi * xnz / sig) ** nu) * kv(nu, z)
    out[~np.isfinite(out)] = 0.0
    return out


def lg_u(u, n):
    u2 = u * u
    x = 2.0 * math.pi * u2
    out = np.zeros_like(u2, dtype=np.float64)
    mask = (math.pi * u2) < 500.0
    xm = x[mask]
    out[mask] = eval_genlaguerre(n, 0.0, xm) * np.exp(-0.5 * xm)
    return out


def build_basis(n_lag):
    basis = []
    # Smooth power-law tail terms in u-space
    for sig in [0.95, 1.35]:
        basis.append(("pow", 6.0, sig))
    for sig in [0.95, 1.35]:
        basis.append(("pow", 8.0, sig))
    for sig in [0.65, 0.78]:
        basis.append(("pow", 12.0, sig))
    for n in range(n_lag + 1):
        basis.append(("lg", n, 1.0))
    return basis


def eval_p(u, basis):
    u = np.atleast_1d(np.asarray(u, dtype=np.float64))
    M = np.empty((len(u), len(basis)), dtype=np.float64)
    for j, it in enumerate(basis):
        M[:, j] = h_norm_u(u, it[1], it[2]) if it[0] == "pow" else lg_u(u, it[1])
    return M


def eval_d(xi, basis):
    xi = np.atleast_1d(np.asarray(xi, dtype=np.float64))
    M = np.empty((len(xi), len(basis)), dtype=np.float64)
    for j, it in enumerate(basis):
        if it[0] == "pow":
            M[:, j] = h_norm_hat_u(xi, it[1], it[2])
        else:
            sign = -1.0 if (it[1] % 2 == 1) else 1.0
            M[:, j] = sign * lg_u(xi, it[1])
    return M


def solve_zero_margin(n_lag):
    basis = build_basis(n_lag)
    nb = len(basis)
    qs = a2_q_list(180)
    u_shells = np.sqrt(2.0 * np.array(qs, dtype=np.float64) / math.sqrt(3.0))

    u_grid = np.unique(np.concatenate([
        u_shells,
        np.linspace(0.50, 1.00, 40),
        np.linspace(1.00, 6.00, 500),
        np.linspace(6.00, 16.0, 200),
        np.geomspace(16.0, 80.0, 60),
    ]))
    xi_grid = np.unique(np.concatenate([
        np.array([0.0]),
        u_shells[u_shells <= 12.0],
        np.geomspace(1e-4, 0.2, 40),
        np.linspace(0.2, 7.0, 500),
        np.linspace(7.0, 15.0, 150),
    ]))

    u_ver = np.unique(np.concatenate([
        u_shells,
        np.linspace(0.45, 7.0, 20000),
        np.linspace(7.0, 30.0, 5000),
        np.geomspace(30.0, 200.0, 1000),
    ]))
    xi_ver = np.unique(np.concatenate([
        np.array([0.0]),
        u_shells[u_shells <= 15.0],
        np.geomspace(1e-6, 0.2, 500),
        np.linspace(0.2, 9.0, 20000),
        np.linspace(9.0, 20.0, 3000),
    ]))

    # Leading tail in u: V_tilde(u) = ell^{-12} u^{-12} - 2 ell^{-6} u^{-6}
    # h_norm_u(u; 6, sig) = sig^6 u^{-6} - 3 sig^8 u^{-8} + ...
    row_lead = np.zeros(nb)
    row_sub = np.zeros(nb)
    for j, it in enumerate(basis):
        if it[0] == "pow" and abs(it[1] - 6.0) < 1e-9:
            sig = it[2]
            row_lead[j] = sig ** 6
            row_sub[j] = -3.0 * (sig ** 8)
        elif it[0] == "pow" and abs(it[1] - 8.0) < 1e-9:
            row_sub[j] = it[2] ** 8

    target_lead = -2.0 * (ELL ** (-6))
    f0_vec = eval_p(np.array([0.0]), basis)[0]
    obj = 0.5 * f0_vec
    bounds = [(-1e5, 1e5)] * nb
    bounds[4] = (1e-4, 1e5)

    for it in range(10):
        A_p = eval_p(u_grid, basis)
        r_g = ELL * u_grid
        b_p = r_g ** (-12) - 2.0 * (r_g ** (-6))
        p_scale = np.maximum(1.0, u_grid) ** 6
        A_p = A_p * p_scale[:, None]
        b_p = b_p * p_scale

        A_d = -eval_d(xi_grid, basis)
        b_d = np.zeros(len(xi_grid))
        d_norm = np.max(np.abs(A_d), axis=1)
        d_scale = np.where(d_norm > 1e-18, 1.0 / np.maximum(1e-18, d_norm), 0.0)
        A_d = A_d * d_scale[:, None]

        A_ub = np.vstack([A_p, A_d, row_lead[None, :], row_sub[None, :]])
        b_ub = np.concatenate([b_p, b_d, np.array([target_lead, -1e-6])])

        res = linprog(
            obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs",
            options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10}
        )
        if not res.success:
            return {"n_lag": n_lag, "success": False, "msg": res.message}
        x = res.x

        f_v = eval_p(u_ver, basis) @ x
        r_v = ELL * u_ver
        p_diff = f_v - (r_v ** (-12) - 2.0 * (r_v ** (-6)))
        max_p = float(np.max(p_diff))

        fh_v = eval_d(xi_ver, basis) @ x
        min_d = float(np.min(fh_v))

        if max_p <= 1e-11 and min_d >= -1e-11:
            break
        add_u = u_ver[np.argsort(p_diff)[-25:]] if max_p > 1e-11 else np.array([])
        add_xi = xi_ver[np.argsort(fh_v)[:25]] if min_d < -1e-11 else np.array([])
        if len(add_u):
            u_grid = np.unique(np.concatenate([u_grid, add_u]))
        if len(add_xi):
            xi_grid = np.unique(np.concatenate([xi_grid, add_xi]))

    lb = -0.5 * float(f0_vec @ x)
    # Inspect top primal dual multipliers (res.ineqlin.marginals)
    marg = -res.ineqlin.marginals[:len(u_grid)]  # positive = active primal constraint
    # Unscale marginals: constraint was p_scale * (f - V) <= 0 => effective weight = marg * p_scale
    eff_w = marg * (np.maximum(1.0, u_grid) ** 6)
    top_idx = np.argsort(eff_w)[-20:][::-1]
    top_active = []
    for idx in top_idx:
        if eff_w[idx] > 1e-4:
            q_eff = 0.5 * math.sqrt(3.0) * (u_grid[idx] ** 2)
            top_active.append({"u": float(u_grid[idx]), "q_eff": float(q_eff), "weight": float(eff_w[idx])})

    return {
        "n_lag": n_lag,
        "success": True,
        "LB": lb,
        "gap": E_TRI - lb,
        "max_p_viol": max_p,
        "min_d_val": min_d,
        "fh0": float(eval_d(np.array([0.0]), basis)[0] @ x),
        "top_active_primal_dual_weights": top_active[:12],
    }


def main():
    t0 = time.time()
    print("=== ZERO-MARGIN SELF-DUAL LP CONVERGENCE & DUAL MULTIPLIER AUDIT ===", flush=True)
    runs = []
    for n_lag in [16, 24, 32, 40, 48, 56, 64]:
        r = solve_zero_margin(n_lag)
        runs.append(r)
        if r["success"]:
            print(f"n_lag={n_lag:2d}: LB={r['LB']:.13f} | gap={r['gap']:+.3e} | max(f-V)={r['max_p_viol']:+.2e} | min(fh)={r['min_d_val']:+.2e} | fh(0)={r['fh0']:+.2e}", flush=True)
            if n_lag in (32, 48, 64):
                qs_str = ", ".join(f"q={a['q_eff']:.3f}(w={a['weight']:.2f})" for a in r["top_active_primal_dual_weights"][:8])
                print(f"   dual active weights: {qs_str}", flush=True)
        else:
            print(f"n_lag={n_lag:2d}: FAILED ({r['msg']})", flush=True)
    out_path = os.path.join(OUT_DIR, "07_phase1a_zero_margin_lp.json")
    with open(out_path, "w") as f:
        json.dump({"runs": runs, "elapsed_sec": time.time() - t0}, f, indent=2)
    print(f"Saved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
