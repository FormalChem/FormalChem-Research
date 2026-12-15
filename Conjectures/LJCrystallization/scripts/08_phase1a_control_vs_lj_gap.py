#!/usr/bin/env python3
"""
Phase 1A Script 08: Decisive Control vs Target Gap Experiment!
Compares the exact same self-dual Fourier LP basis on:
  - Control 1: V(r) = r^{-6} at fixed density rho* (KNOWN ZERO GAP by A2 universal optimality!)
  - Control 2: V(r) = r^{-12} at fixed density rho* (KNOWN ZERO GAP!)
  - Target 1:  V_LJ(r) = r^{-12} - 2 r^{-6} at free density (f_hat(0) >= 0)
  - Target 2:  V_LJ(r) = r^{-12} - 2 r^{-6} with rich power-law tail basis (s=6,8,10,12,14, multiple sigmas, no artificial lower bounds!)
  - Target 3:  1D V_LJ(r) = r^{-12} - 2 r^{-6} on Z (where Fourier interpolation IS unique!)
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

Z6 = 6.3758815528298505
Z12 = 6.0098139279661095
A_STAR = (Z12 / Z6) ** (1.0 / 6.0)
RHO_STAR = 2.0 / (math.sqrt(3.0) * A_STAR * A_STAR)
ELL = 1.0 / math.sqrt(RHO_STAR)
E_TRI = -(Z6 ** 2) / (2.0 * Z12)

E_R6_STAR = 0.5 * Z6 * (A_STAR ** (-6))
E_R12_STAR = 0.5 * Z12 * (A_STAR ** (-12))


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


def h_norm_hat_u(xi, s, sig, d=2):
    xi = np.asarray(xi, dtype=np.float64)
    nu = 0.5 * (s - d)
    scale = sig ** s
    c0 = scale * (math.pi ** (0.5 * d)) * gamma(nu) / (gamma(0.5 * s) * (sig ** (s - d)))
    out = np.empty_like(xi)
    zmask = (xi == 0.0)
    out[zmask] = c0
    nz = ~zmask
    xnz = xi[nz]
    z = 2.0 * math.pi * sig * xnz
    pref = scale * 2.0 * (math.pi ** (0.5 * d)) / gamma(0.5 * s)
    out[nz] = pref * ((math.pi * xnz / sig) ** nu) * kv(nu, z)
    out[~np.isfinite(out)] = 0.0
    return out


def lg_u(u, n, d=2):
    u2 = u * u
    x = 2.0 * math.pi * u2
    out = np.zeros_like(u2, dtype=np.float64)
    mask = (math.pi * u2) < 500.0
    xm = x[mask]
    out[mask] = eval_genlaguerre(n, 0.5 * d - 1.0, xm) * np.exp(-0.5 * xm)
    return out


def eval_p(u, basis, d=2):
    u = np.atleast_1d(np.asarray(u, dtype=np.float64))
    M = np.empty((len(u), len(basis)), dtype=np.float64)
    for j, it in enumerate(basis):
        M[:, j] = h_norm_u(u, it[1], it[2]) if it[0] == "pow" else lg_u(u, it[1], d=d)
    return M


def eval_d(xi, basis, d=2):
    xi = np.atleast_1d(np.asarray(xi, dtype=np.float64))
    M = np.empty((len(xi), len(basis)), dtype=np.float64)
    for j, it in enumerate(basis):
        if it[0] == "pow":
            M[:, j] = h_norm_hat_u(xi, it[1], it[2], d=d)
        else:
            sign = -1.0 if (it[1] % 2 == 1) else 1.0
            M[:, j] = sign * lg_u(xi, it[1], d=d)
    return M


def run_2d_experiment(name, V_fn, exact_e, mode, tail_s, tail_coeff, basis, u_shells):
    nb = len(basis)
    u_grid = np.unique(np.concatenate([
        u_shells,
        np.linspace(0.50, 1.00, 40),
        np.linspace(1.00, 6.00, 500),
        np.linspace(6.00, 18.0, 200),
        np.geomspace(18.0, 120.0, 80),
    ]))
    xi_grid = np.unique(np.concatenate([
        np.array([0.0]),
        u_shells[u_shells <= 12.0],
        np.geomspace(1e-4, 0.2, 40),
        np.linspace(0.2, 7.5, 500),
        np.linspace(7.5, 16.0, 150),
    ]))
    u_ver = np.unique(np.concatenate([
        u_shells,
        np.linspace(0.45, 7.5, 15000),
        np.linspace(7.5, 35.0, 4000),
        np.geomspace(35.0, 300.0, 1000),
    ]))
    xi_ver = np.unique(np.concatenate([
        np.array([0.0]),
        u_shells[u_shells <= 15.0],
        np.geomspace(1e-6, 0.2, 400),
        np.linspace(0.2, 9.0, 15000),
        np.linspace(9.0, 20.0, 2000),
    ]))

    # Leading tail constraint on s = tail_s
    row_lead = np.zeros(nb)
    for j, it in enumerate(basis):
        if it[0] == "pow" and abs(it[1] - tail_s) < 1e-9:
            row_lead[j] = it[2] ** tail_s

    f0_vec = eval_p(np.array([0.0]), basis)[0]
    fh0_vec = eval_d(np.array([0.0]), basis)[0]
    if mode == "free":
        obj = 0.5 * f0_vec
    else:
        # In u-coordinates, density of Lambda_0 is 1!
        obj = 0.5 * (f0_vec - fh0_vec)

    bounds = [(-1e6, 1e6)] * nb

    for it in range(10):
        A_p = eval_p(u_grid, basis)
        b_p = V_fn(u_grid)
        p_scale = np.maximum(1.0, u_grid) ** tail_s
        A_p = A_p * p_scale[:, None]
        b_p = b_p * p_scale

        xi_use = xi_grid if mode == "free" else xi_grid[xi_grid > 0.0]
        A_d = -eval_d(xi_use, basis)
        b_d = np.zeros(len(xi_use))
        d_norm = np.max(np.abs(A_d), axis=1)
        d_scale = np.where(d_norm > 1e-18, 1.0 / np.maximum(1e-18, d_norm), 0.0)
        A_d = A_d * d_scale[:, None]

        if tail_coeff is not None:
            A_ub = np.vstack([A_p, A_d, row_lead[None, :]])
            b_ub = np.concatenate([b_p, b_d, np.array([tail_coeff])])
        else:
            A_ub = np.vstack([A_p, A_d])
            b_ub = np.concatenate([b_p, b_d])

        res = linprog(
            obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs",
            options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10, "presolve": False}
        )
        if not res.success:
            return {"name": name, "success": False, "msg": res.message}
        x = res.x

        p_diff = (eval_p(u_ver, basis) @ x) - V_fn(u_ver)
        max_p = float(np.max(p_diff))
        xi_v = xi_ver if mode == "free" else xi_ver[xi_ver > 0.0]
        fh_v = eval_d(xi_v, basis) @ x
        min_d = float(np.min(fh_v))
        if max_p <= 1e-11 and min_d >= -1e-11:
            break
        if max_p > 1e-11:
            u_grid = np.unique(np.concatenate([u_grid, u_ver[np.argsort(p_diff)[-25:]]]))
        if min_d < -1e-11:
            xi_grid = np.unique(np.concatenate([xi_grid, xi_v[np.argsort(fh_v)[:25]]]))

    lb = -0.5 * float(f0_vec @ x) if mode == "free" else 0.5 * float((fh0_vec - f0_vec) @ x)
    # Check where the worst primal slack is at large u, and what dual active points exist!
    marg = -res.ineqlin.marginals[:len(u_grid)]
    eff_w = marg * (np.maximum(1.0, u_grid) ** tail_s)
    # Sum weights near integer q shells vs non-shells
    non_shell = []
    for idx in np.argsort(eff_w)[-20:][::-1]:
        if eff_w[idx] > 1e-3:
            q_eff = 0.5 * math.sqrt(3.0) * (u_grid[idx] ** 2)
            non_shell.append((round(float(q_eff), 3), round(float(eff_w[idx]), 3)))
    return {
        "name": name,
        "success": True,
        "LB": lb,
        "exact": exact_e,
        "gap": exact_e - lb,
        "max_p_viol": max_p,
        "min_d_val": min_d,
        "fh0": float(fh0_vec @ x),
        "top_dual_q_w": non_shell[:10],
    }


def run_1d_lj_test():
    """Test 1D untruncated (12,6) LJ on Z: exact equilibrium lattice spacing a1* = (zeta(12)/zeta(6))^{1/6}."""
    from scipy.special import zeta
    z6 = float(zeta(6))
    z12 = float(zeta(12))
    a1 = (z12 / z6) ** (1.0 / 6.0)
    # E_1D(a) = sum_{n>=1} ( (n a)^{-12} - 2 (n a)^{-6} ) = z12 a^{-12} - 2 z6 a^{-6}
    # At a = a1: E_1D = - z6^2 / z12
    e1_exact = -(z6 ** 2) / z12
    # Rescale u = r / a1 so lattice is Z (covolume 1, self-dual!)
    def V1(u):
        r = a1 * u
        return r ** (-12) - 2.0 * (r ** (-6))

    print(f"\n=== 1D UNTRUNCATED (12,6) LJ ON Z (exact e_Z = {e1_exact:.13f}, a1* = {a1:.10f}) ===", flush=True)
    res_1d = []
    for n_lag in [16, 24, 32, 40, 48]:
        basis = []
        for s in [6.0, 8.0, 12.0]:
            for sig in [0.75, 1.35]:
                basis.append(("pow", s, sig))
        for n in range(n_lag + 1):
            basis.append(("lg", n, 1.0))
        nb = len(basis)
        u_shells = np.arange(1, 30, dtype=np.float64)
        u_grid = np.unique(np.concatenate([u_shells, np.linspace(0.5, 8.0, 500), np.linspace(8.0, 30.0, 200), np.geomspace(30.0, 150.0, 60)]))
        xi_grid = np.unique(np.concatenate([np.array([0.0]), u_shells[u_shells <= 12.0], np.geomspace(1e-4, 0.2, 40), np.linspace(0.2, 8.0, 500), np.linspace(8.0, 18.0, 150)]))
        u_ver = np.unique(np.concatenate([u_shells, np.linspace(0.45, 10.0, 10000), np.geomspace(10.0, 200.0, 1500)]))
        xi_ver = np.unique(np.concatenate([np.array([0.0]), u_shells[u_shells <= 15.0], np.linspace(0.0, 12.0, 10000)]))

        row_lead = np.zeros(nb)
        for j, it in enumerate(basis):
            if it[0] == "pow" and abs(it[1] - 6.0) < 1e-9:
                row_lead[j] = it[2] ** 6
        f0_vec = eval_p(np.array([0.0]), basis, d=1)[0]
        obj = 0.5 * f0_vec
        bounds = [(-1e6, 1e6)] * nb

        for it in range(8):
            A_p = eval_p(u_grid, basis, d=1)
            b_p = V1(u_grid)
            p_scale = np.maximum(1.0, u_grid) ** 6
            A_p = A_p * p_scale[:, None]
            b_p = b_p * p_scale
            A_d = -eval_d(xi_grid, basis, d=1)
            b_d = np.zeros(len(xi_grid))
            d_norm = np.max(np.abs(A_d), axis=1)
            d_scale = np.where(d_norm > 1e-18, 1.0 / np.maximum(1e-18, d_norm), 0.0)
            A_d = A_d * d_scale[:, None]
            A_ub = np.vstack([A_p, A_d, row_lead[None, :]])
            b_ub = np.concatenate([b_p, b_d, np.array([-2.0 * (a1 ** (-6))])])
            res = linprog(obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs",
                          options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10})
            if not res.success:
                break
            x = res.x
            p_diff = (eval_p(u_ver, basis, d=1) @ x) - V1(u_ver)
            max_p = float(np.max(p_diff))
            fh_v = eval_d(xi_ver, basis, d=1) @ x
            min_d = float(np.min(fh_v))
            if max_p <= 1e-11 and min_d >= -1e-11:
                break
            if max_p > 1e-11:
                u_grid = np.unique(np.concatenate([u_grid, u_ver[np.argsort(p_diff)[-25:]]]))
            if min_d < -1e-11:
                xi_grid = np.unique(np.concatenate([xi_grid, xi_ver[np.argsort(fh_v)[:25]]]))
        if res.success:
            lb = -0.5 * float(f0_vec @ x)
            print(f"  1D n_lag={n_lag:2d}: LB={lb:.13f} | gap={e1_exact - lb:+.3e} | max(f-V)={max_p:+.2e} | min(fh)={min_d:+.2e}", flush=True)
            res_1d.append({"n_lag": n_lag, "LB": lb, "gap": e1_exact - lb, "max_p": max_p, "min_d": min_d})
    return res_1d


def main():
    t0 = time.time()
    qs = a2_q_list(180)
    u_shells = np.sqrt(2.0 * np.array(qs, dtype=np.float64) / math.sqrt(3.0))

    print("=== 2D CONTROL vs TARGET GAP EXPERIMENT ===", flush=True)
    results = []

    def make_rich_basis(n_lag, s_list=(6.0, 8.0, 12.0)):
        basis = []
        for s in s_list:
            for sig in [0.75, 1.35]:
                basis.append(("pow", s, sig))
        for n in range(n_lag + 1):
            basis.append(("lg", n, 1.0))
        return basis

    def report(r):
        if r.get("success"):
            print(f"{r['name']:22s}: gap={r['gap']:+.3e} | max(f-V)={r['max_p_viol']:+.2e} | min(fh)={r['min_d_val']:+.2e} | fh0={r['fh0']:+.2e}", flush=True)
        else:
            print(f"{r['name']:22s}: FAILED ({r.get('msg')})", flush=True)

    # 0. Control: Pure Gaussian V(u) = exp(-pi * 1.5 * u^2) at fixed density 1 (KNOWN ZERO GAP!)
    e_g15 = 0.0
    for q in a2_q_list(120):
        pass
    # exact Gaussian sum with multiplicities
    lim = 15
    e_g15 = 0.0
    for m in range(-lim, lim + 1):
        for n in range(-lim, lim + 1):
            q = m * m + m * n + n * n
            if q > 0:
                u2 = 2.0 * q / math.sqrt(3.0)
                e_g15 += 0.5 * math.exp(-math.pi * 1.5 * u2)
    for n_lag in [16, 24, 32, 48]:
        b = [("lg", n, 1.0) for n in range(n_lag + 1)]
        r = run_2d_experiment(
            f"CTRL_gauss15_n{n_lag}",
            lambda u: np.exp(-math.pi * 1.5 * u * u),
            e_g15, "fixed", 0.0, None, b, u_shells
        )
        results.append(r)
        report(r)

    # 1. Control: V(r) = +r^{-6} at fixed density rho* (KNOWN ZERO GAP!)
    for n_lag in [24, 36, 48, 60]:
        b = make_rich_basis(n_lag, s_list=(6.0, 8.0))
        r = run_2d_experiment(
            f"CTRL_r^-6_n{n_lag}",
            lambda u: (ELL * u) ** (-6),
            E_R6_STAR, "fixed", 6.0, ELL ** (-6), b, u_shells
        )
        results.append(r)
        report(r)

    # 2. Control: V(r) = +r^{-12} at fixed density rho* (KNOWN ZERO GAP!)
    for n_lag in [24, 36, 48]:
        b = make_rich_basis(n_lag, s_list=(12.0,))
        r = run_2d_experiment(
            f"CTRL_r^-12_n{n_lag}",
            lambda u: (ELL * u) ** (-12),
            E_R12_STAR, "fixed", 12.0, ELL ** (-12), b, u_shells
        )
        results.append(r)
        report(r)

    # 3. Target: V_LJ(r) = r^{-12} - 2 r^{-6} (free density, well-conditioned basis, NO artificial bounds!)
    for n_lag in [24, 36, 48, 60, 72]:
        b = make_rich_basis(n_lag, s_list=(6.0, 8.0, 12.0))
        r = run_2d_experiment(
            f"TARGET_LJ_free_n{n_lag}",
            lambda u: (ELL * u) ** (-12) - 2.0 * ((ELL * u) ** (-6)),
            E_TRI, "free", 6.0, -2.0 * (ELL ** (-6)), b, u_shells
        )
        results.append(r)
        report(r)
        if r.get("success") and n_lag in (48, 60, 72):
            print(f"   dual active (q, w): {r['top_dual_q_w'][:8]}", flush=True)

    # 4. Target: 2D LJ at FIXED density rho* (does removing f_hat(0)>=0 change the gap?!)
    b = make_rich_basis(48, s_list=(6.0, 8.0, 12.0))
    r_fix = run_2d_experiment(
        "TARGET_LJ_fixed_n48",
        lambda u: (ELL * u) ** (-12) - 2.0 * ((ELL * u) ** (-6)),
        E_TRI, "fixed", 6.0, -2.0 * (ELL ** (-6)), b, u_shells
    )
    results.append(r_fix)
    report(r_fix)

    # 5. 1D LJ on Z!
    r1d = run_1d_lj_test()

    out_path = os.path.join(OUT_DIR, "08_phase1a_control_vs_lj_gap.json")
    with open(out_path, "w") as f:
        json.dump({"results_2d": results, "results_1d": r1d, "elapsed_sec": time.time() - t0}, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
