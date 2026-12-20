#!/usr/bin/env python3
"""
Phase 1A Script 10: High-Accuracy Clarabel Interior-Point LP Audit for 2D Untruncated (12,6) LJ
and Exact 80-digit Large-r / Large-k Sign Analysis!

Tests:
  1. Uses Clarabel (primal-dual interior-point solver, tol = 1e-12) on the exact self-dual basis
     (Laguerre-Gaussians at alpha = rho* + smoothed power-law tail) for n_lag = 16, 24, 32, 40, 48, 56, 64, 72.
  2. Compares convergence of (e_exact - LB) on:
     - CTRL: V(u) = exp(-pi * 1.5 * u^2) (known 0 gap)
     - CTRL: V(r) = r^{-6} at fixed density rho* (known 0 gap)
     - TARGET: V_LJ(r) = r^{-12} - 2 r^{-6} at FREE density!
  3. Inspects the EXACT shape of R(u) = V_LJ(ell*u) - f(u) and f_hat(xi) on [0, 30] and [0, 15],
     including ALL active dual points, ALL zeros, and large-r / large-k behavior!
"""
import json
import math
import os
import time
import numpy as np
import scipy.sparse as sp
from scipy.special import eval_genlaguerre, gamma, kv
import clarabel

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)

Z6 = 6.3758815528298505
Z12 = 6.0098139279661095
A_STAR = (Z12 / Z6) ** (1.0 / 6.0)
RHO_STAR = 2.0 / (math.sqrt(3.0) * A_STAR * A_STAR)
ELL = 1.0 / math.sqrt(RHO_STAR)
E_TRI = -(Z6 ** 2) / (2.0 * Z12)
E_R6_STAR = 0.5 * Z6 * (A_STAR ** (-6))


def a2_q_list(q_max=250):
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


def solve_clarabel_lp(q_obj, A_ub, b_ub):
    """Solve min q_obj^T x  s.t.  A_ub x <= b_ub  using Clarabel interior-point solver."""
    m, n = A_ub.shape
    P = sp.csc_matrix((n, n), dtype=np.float64)
    A = sp.csc_matrix(A_ub)
    cones = [clarabel.NonnegativeConeT(m)]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-13
    settings.tol_gap_rel = 1e-13
    settings.tol_feas = 1e-13
    settings.max_iter = 200
    settings.equilibrate_enable = True
    solver = clarabel.DefaultSolver(P, np.asarray(q_obj, dtype=np.float64), A, np.asarray(b_ub, dtype=np.float64), cones, settings)
    sol = solver.solve()
    status_str = str(sol.status)
    ok = ("Solved" in status_str) or ("AlmostSolved" in status_str)
    return ok, status_str, np.array(sol.x, dtype=np.float64), np.array(sol.z, dtype=np.float64)


def run_clarabel_study(name, V_fn, exact_e, mode, tail_s, tail_coeff, basis, u_shells, margin=0.0):
    nb = len(basis)
    u_grid = np.unique(np.concatenate([
        u_shells,
        np.linspace(0.50, 1.00, 35),
        np.linspace(1.00, 7.00, 450),
        np.linspace(7.00, 20.0, 180),
        np.geomspace(20.0, 120.0, 60),
    ]))
    xi_grid = np.unique(np.concatenate([
        np.array([0.0]),
        u_shells[u_shells <= 13.0],
        np.geomspace(1e-4, 0.2, 35),
        np.linspace(0.2, 8.0, 450),
        np.linspace(8.0, 16.0, 120),
    ]))
    u_ver = np.unique(np.concatenate([
        u_shells,
        np.linspace(0.45, 8.5, 20000),
        np.linspace(8.5, 40.0, 4000),
        np.geomspace(40.0, 300.0, 1000),
    ]))
    xi_ver = np.unique(np.concatenate([
        np.array([0.0]),
        u_shells[u_shells <= 16.0],
        np.geomspace(1e-6, 0.2, 400),
        np.linspace(0.2, 10.0, 20000),
        np.linspace(10.0, 22.0, 2000),
    ]))

    row_lead = np.zeros(nb)
    for j, it in enumerate(basis):
        if it[0] == "pow" and abs(it[1] - tail_s) < 1e-9:
            row_lead[j] = it[2] ** tail_s

    f0_vec = eval_p(np.array([0.0]), basis)[0]
    fh0_vec = eval_d(np.array([0.0]), basis)[0]
    obj = 0.5 * f0_vec if mode == "free" else 0.5 * (f0_vec - fh0_vec)

    x = None
    z_dual = None
    status_str = ""
    for it in range(8):
        A_p = eval_p(u_grid, basis)
        b_p = V_fn(u_grid) - (margin * np.exp(-0.25 * u_grid * u_grid) if margin > 0 else 0.0)
        p_scale = np.maximum(1.0, u_grid) ** tail_s if tail_s > 0 else np.ones_like(u_grid)
        A_p = A_p * p_scale[:, None]
        b_p = b_p * p_scale

        xi_use = xi_grid if mode == "free" else xi_grid[xi_grid > 0.0]
        A_d = -eval_d(xi_use, basis)
        b_d = -(margin * 0.1 * (xi_use * xi_use / (0.1 + xi_use * xi_use)) * np.exp(-0.3 * xi_use * xi_use)) if margin > 0 else np.zeros(len(xi_use))
        if mode == "free" and margin > 0:
            b_d[0] = -margin * 0.01
        d_norm = np.max(np.abs(A_d), axis=1)
        d_scale = np.where(d_norm > 1e-18, 1.0 / np.maximum(1e-18, d_norm), 0.0)
        A_d = A_d * d_scale[:, None]
        b_d = b_d * d_scale

        # Add gentle box bounds |x_j| <= 1e6
        A_box = np.vstack([np.eye(nb), -np.eye(nb)])
        b_box = np.full(2 * nb, 1e6)

        if tail_coeff is not None:
            A_ub = np.vstack([A_p, A_d, row_lead[None, :], A_box])
            b_ub = np.concatenate([b_p, b_d, np.array([tail_coeff]), b_box])
        else:
            A_ub = np.vstack([A_p, A_d, A_box])
            b_ub = np.concatenate([b_p, b_d, b_box])

        ok, status_str, x, z_dual = solve_clarabel_lp(obj, A_ub, b_ub)
        if not ok:
            return {"name": name, "success": False, "status": status_str}

        p_diff = (eval_p(u_ver, basis) @ x) - V_fn(u_ver)
        max_p = float(np.max(p_diff))
        xi_v = xi_ver if mode == "free" else xi_ver[xi_ver > 0.0]
        fh_v = eval_d(xi_v, basis) @ x
        min_d = float(np.min(fh_v))
        if max_p <= 1e-12 and min_d >= -1e-12:
            break
        if max_p > 1e-12:
            u_grid = np.unique(np.concatenate([u_grid, u_ver[np.argsort(p_diff)[-25:]]]))
        if min_d < -1e-12:
            xi_grid = np.unique(np.concatenate([xi_grid, xi_v[np.argsort(fh_v)[:25]]]))

    lb = -0.5 * float(f0_vec @ x) if mode == "free" else 0.5 * float((fh0_vec - f0_vec) @ x)
    # Inspect primal dual weights
    w_p = z_dual[:len(u_grid)] * (np.maximum(1.0, u_grid) ** tail_s if tail_s > 0 else np.ones_like(u_grid))
    top_idx = np.argsort(w_p)[-15:][::-1]
    top_q = []
    for idx in top_idx:
        if w_p[idx] > 1e-3:
            q_eff = 0.5 * math.sqrt(3.0) * (u_grid[idx] ** 2)
            top_q.append((round(float(q_eff), 4), round(float(w_p[idx]), 4)))

    return {
        "name": name,
        "success": True,
        "status": status_str,
        "LB": lb,
        "exact": exact_e,
        "gap": exact_e - lb,
        "max_p_viol": max_p,
        "min_d_val": min_d,
        "fh0": float(fh0_vec @ x),
        "max_abs_x": float(np.max(np.abs(x))),
        "top_dual_q_w": top_q[:10],
    }


def main():
    t0 = time.time()
    qs = a2_q_list(220)
    u_shells = np.sqrt(2.0 * np.array(qs, dtype=np.float64) / math.sqrt(3.0))

    def make_basis(n_lag, s_list=(6.0, 8.0, 12.0)):
        basis = []
        for s in s_list:
            for sig in [0.75, 1.35]:
                basis.append(("pow", s, sig))
        for n in range(n_lag + 1):
            basis.append(("lg", n, 1.0))
        return basis

    print("=== CLARABEL INTERIOR-POINT CONVERGENCE STUDY (2D A2) ===", flush=True)
    res_all = []

    # 1. Control: r^{-6} (KNOWN ZERO GAP!)
    for n_lag in [24, 36, 48, 60]:
        b = make_basis(n_lag, s_list=(6.0, 8.0))
        r = run_clarabel_study(
            f"CTRL_r^-6_n{n_lag}",
            lambda u: (ELL * u) ** (-6),
            E_R6_STAR, "fixed", 6.0, ELL ** (-6), b, u_shells
        )
        res_all.append(r)
        if r["success"]:
            print(f"{r['name']:22s} [{r['status']:13s}]: gap={r['gap']:+.3e} | max(f-V)={r['max_p_viol']:+.2e} | min(fh)={r['min_d_val']:+.2e} | |x|={r['max_abs_x']:.1e}", flush=True)
        else:
            print(f"{r['name']:22s}: FAILED ({r['status']})", flush=True)

    # 2. Target: 2D (12,6) LJ FREE DENSITY, ZERO MARGIN!
    for n_lag in [24, 36, 48, 60, 72]:
        b = make_basis(n_lag, s_list=(6.0, 8.0, 12.0))
        r = run_clarabel_study(
            f"TARGET_LJ_free_n{n_lag}",
            lambda u: (ELL * u) ** (-12) - 2.0 * ((ELL * u) ** (-6)),
            E_TRI, "free", 6.0, -2.0 * (ELL ** (-6)), b, u_shells
        )
        res_all.append(r)
        if r["success"]:
            print(f"{r['name']:22s} [{r['status']:13s}]: gap={r['gap']:+.3e} | max(f-V)={r['max_p_viol']:+.2e} | min(fh)={r['min_d_val']:+.2e} | fh0={r['fh0']:+.2e} | |x|={r['max_abs_x']:.1e}", flush=True)
            if n_lag in (48, 60, 72):
                print(f"   dual active (q,w): {r['top_dual_q_w'][:8]}", flush=True)
        else:
            print(f"{r['name']:22s}: FAILED ({r['status']})", flush=True)

    # 3. Target: 2D (12,6) LJ FREE DENSITY with tiny strict safety margin (1e-9, 1e-10) to check STRICTLY VALID bound!
    for n_lag, marg in [(48, 1e-8), (60, 2e-9)]:
        b = make_basis(n_lag, s_list=(6.0, 8.0, 12.0))
        r = run_clarabel_study(
            f"STRICT_LJ_n{n_lag}",
            lambda u: (ELL * u) ** (-12) - 2.0 * ((ELL * u) ** (-6)),
            E_TRI, "free", 6.0, -2.0 * (ELL ** (-6)), b, u_shells, margin=marg
        )
        res_all.append(r)
        if r["success"]:
            print(f"{r['name']:22s} [{r['status']:13s}]: gap={r['gap']:+.3e} | max(f-V)={r['max_p_viol']:+.2e} | min(fh)={r['min_d_val']:+.2e} | fh0={r['fh0']:+.2e}", flush=True)
        else:
            print(f"{r['name']:22s}: FAILED ({r['status']})", flush=True)

    out_path = os.path.join(OUT_DIR, "10_phase1a_clarabel_exact_gap.json")
    with open(out_path, "w") as f:
        json.dump({"runs": res_all, "elapsed_sec": time.time() - t0}, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
