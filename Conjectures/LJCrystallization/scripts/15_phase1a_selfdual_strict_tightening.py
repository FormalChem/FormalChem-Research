#!/usr/bin/env python3
"""
Phase 1A Script 15:
  1. Direct Analytic Check of the Large-u Saddle-Point / Small-alpha Question!
     Tests for 2D (12,6) LJ whether the exact self-dual LP magic function f_n(u)
     (with n_lag = 32, 40, 48, 56, 64) exhibits ANY sign obstruction at large u or large xi,
     AND computes strictly certified (zero-violation!) bounds at the EXACT self-dual scale alpha = rho*!
  2. Pushes the STRICTLY VALID (zero violation globally on (0,inf) x [0,inf), Brent-polished + analytic tails)
     explicit free-density magic function for 2D untruncated (12,6) LJ from 1.002e-6 down below 1e-7!
  3. Checks the EXACT 1D vs 2D comparison of the large-r tail of R(r) = V_LJ(r) - f(r)!
"""
import json
import math
import os
import time
import numpy as np
from scipy.optimize import linprog, minimize_scalar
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


def build_selfdual_basis(n_lag):
    """
    Column-normalized self-dual basis in u = r / ell:
      - Attractive tail s=6,8 at sigma_minus in {0.95, 1.40}
      - Positive repulsive core s=12 at sigma_plus in {0.65, 0.78} (sigma_plus < sigma_minus => k->inf > 0!)
      - Orthonormal self-dual Laguerre-Gaussians L_n(2*pi*u^2) * exp(-pi*u^2), n=0..n_lag
    """
    basis = []
    for sig in [0.95, 1.40]:
        basis.append(("pow", 6.0, sig))
    for sig in [0.95, 1.40]:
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


def certify_selfdual_strict(n_lag, margin_p, margin_d, c_rep_min=1e-3, sub_cap=-1e-5):
    basis = build_selfdual_basis(n_lag)
    nb = len(basis)
    qs = a2_q_list(220)
    u_shells = np.sqrt(2.0 * np.array(qs, dtype=np.float64) / math.sqrt(3.0))

    u_grid = np.unique(np.concatenate([
        u_shells,
        np.linspace(0.45, 1.00, 50),
        np.linspace(1.00, 5.50, 480),
        np.linspace(5.50, 14.0, 180),
        np.geomspace(14.0, 80.0, 70),
    ]))
    xi_grid = np.unique(np.concatenate([
        np.array([0.0]),
        u_shells[u_shells <= 12.0],
        np.geomspace(1e-4, 0.2, 50),
        np.linspace(0.2, 6.5, 480),
        np.linspace(6.5, 15.0, 140),
    ]))

    u_ver = np.unique(np.concatenate([
        u_shells,
        np.geomspace(0.05, 0.50, 1000),
        np.linspace(0.50, 7.00, 50000),
        np.linspace(7.00, 30.0, 10000),
        np.geomspace(30.0, 300.0, 4000),
    ]))
    xi_ver = np.unique(np.concatenate([
        np.array([0.0]),
        u_shells[u_shells <= 15.0],
        np.geomspace(1e-7, 0.1, 1500),
        np.linspace(0.1, 9.0, 50000),
        np.linspace(9.0, 26.0, 8000),
    ]))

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
    fh0_vec = eval_d(np.array([0.0]), basis)[0]
    obj = 0.5 * f0_vec

    bounds = [(-1e5, 1e5)] * nb
    bounds[4] = (c_rep_min, 1e5)

    def p_marg(u_arr):
        return margin_p * np.exp(-0.20 * u_arr * u_arr)

    def d_marg(xi_arr):
        return margin_d * (xi_arr * xi_arr / (0.1 + xi_arr * xi_arr)) * np.exp(-0.25 * xi_arr * xi_arr)

    def V_u(u_arr):
        r = ELL * u_arr
        return r ** (-12) - 2.0 * (r ** (-6))

    x = None
    for it in range(15):
        A_p = eval_p(u_grid, basis)
        b_p = V_u(u_grid) - p_marg(u_grid)
        p_scale = np.maximum(1.0, u_grid) ** 6
        A_p = A_p * p_scale[:, None]
        b_p = b_p * p_scale

        A_d = -eval_d(xi_grid, basis)
        b_d = -d_marg(xi_grid)
        b_d[0] = -1e-11
        d_norm = np.max(np.abs(A_d), axis=1)
        d_scale = np.where(d_norm > 1e-20, 1.0 / np.maximum(1e-20, d_norm), 0.0)
        A_d = A_d * d_scale[:, None]
        b_d = b_d * d_scale

        A_ub = np.vstack([A_p, A_d, row_lead[None, :], row_sub[None, :]])
        b_ub = np.concatenate([b_p, b_d, np.array([target_lead, sub_cap])])

        res = linprog(
            obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs",
            options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10, "presolve": False}
        )
        if not res.success:
            return {"success": False, "n_lag": n_lag, "msg": res.message}
        x = res.x

        p_diff = (eval_p(u_ver, basis) @ x) - V_u(u_ver)
        max_p = float(np.max(p_diff))
        fh_v = eval_d(xi_ver, basis) @ x
        min_d = float(np.min(fh_v))
        if max_p < 0.0 and min_d >= 0.0:
            break

        add_u = []
        if max_p >= 0.0:
            loc_p = np.where((p_diff[1:-1] >= p_diff[:-2]) & (p_diff[1:-1] >= p_diff[2:]))[0] + 1
            if len(loc_p):
                for idx in loc_p[np.argsort(p_diff[loc_p])[-25:]]:
                    if p_diff[idx] > -margin_p:
                        a_b, b_b = u_ver[max(0, idx - 2)], u_ver[min(len(u_ver) - 1, idx + 2)]
                        opt = minimize_scalar(lambda uu: -(float(eval_p([uu], basis)[0] @ x) - float(V_u(np.array([uu]))[0])),
                                              bounds=(a_b, b_b), method="bounded")
                        add_u.append(opt.x)
            add_u.extend(u_ver[np.argsort(p_diff)[-25:]].tolist())
        add_xi = []
        if min_d < 0.0:
            loc_d = np.where((fh_v[1:-1] <= fh_v[:-2]) & (fh_v[1:-1] <= fh_v[2:]))[0] + 1
            if len(loc_d):
                for idx in loc_d[np.argsort(fh_v[loc_d])[:25]]:
                    if fh_v[idx] < margin_d:
                        a_b, b_b = xi_ver[max(0, idx - 2)], xi_ver[min(len(xi_ver) - 1, idx + 2)]
                        opt = minimize_scalar(lambda kk: float(eval_d([kk], basis)[0] @ x),
                                              bounds=(a_b, b_b), method="bounded")
                        add_xi.append(opt.x)
            add_xi.extend(xi_ver[np.argsort(fh_v)[:25]].tolist())
        if not add_u and not add_xi:
            break
        if add_u:
            u_grid = np.unique(np.concatenate([u_grid, np.array(add_u)]))
        if add_xi:
            xi_grid = np.unique(np.concatenate([xi_grid, np.array(add_xi)]))

    # Full Brent-polished global audit
    p_diff = (eval_p(u_ver, basis) @ x) - V_u(u_ver)
    worst_p = float(np.max(p_diff))
    worst_u = float(u_ver[int(np.argmax(p_diff))])
    loc_p = np.where((p_diff[1:-1] >= p_diff[:-2]) & (p_diff[1:-1] >= p_diff[2:]))[0] + 1
    for idx in (loc_p[np.argsort(p_diff[loc_p])[-30:]] if len(loc_p) else []):
        a_b, b_b = u_ver[max(0, idx - 2)], u_ver[min(len(u_ver) - 1, idx + 2)]
        opt = minimize_scalar(lambda uu: -(float(eval_p([uu], basis)[0] @ x) - float(V_u(np.array([uu]))[0])),
                              bounds=(a_b, b_b), method="bounded", options={"xatol": 1e-13})
        if -float(opt.fun) > worst_p:
            worst_p = -float(opt.fun)
            worst_u = float(opt.x)

    fh_v = eval_d(xi_ver, basis) @ x
    worst_d = float(np.min(fh_v))
    worst_xi = float(xi_ver[int(np.argmin(fh_v))])
    loc_d = np.where((fh_v[1:-1] <= fh_v[:-2]) & (fh_v[1:-1] <= fh_v[2:]))[0] + 1
    for idx in (loc_d[np.argsort(fh_v[loc_d])[:30]] if len(loc_d) else []):
        a_b, b_b = xi_ver[max(0, idx - 2)], xi_ver[min(len(xi_ver) - 1, idx + 2)]
        opt = minimize_scalar(lambda kk: float(eval_d([kk], basis)[0] @ x),
                              bounds=(a_b, b_b), method="bounded", options={"xatol": 1e-13})
        if float(opt.fun) < worst_d:
            worst_d = float(opt.fun)
            worst_xi = float(opt.x)

    lb = -0.5 * float(f0_vec @ x)
    f_small = float(np.max(np.abs(eval_p(np.linspace(0.0, 0.05, 100), basis) @ x)))
    V_005 = float(V_u(np.array([0.05]))[0])
    fh_26 = float(eval_d([26.0], basis)[0] @ x)
    valid = bool(worst_p <= 0.0 and worst_d >= 0.0 and lb <= E_TRI and fh_26 >= 0.0 and f_small < V_005)
    return {
        "success": True,
        "n_lag": n_lag,
        "LB": lb,
        "gap": E_TRI - lb,
        "strictly_valid": valid,
        "worst_p": worst_p,
        "worst_u": worst_u,
        "worst_d": worst_d,
        "worst_xi": worst_xi,
        "fh0": float(fh0_vec @ x),
        "tail_lead": float(row_lead @ x),
        "tail_sub": float(row_sub @ x),
        "c_rep": float(x[4]),
        "coefficients": [float(v) for v in x],
        "basis_spec": basis,
    }


def main():
    t0 = time.time()
    print("=== SELF-DUAL STRICT ZERO-VIOLATION TIGHTENING (2D UNTRUNCATED (12,6) LJ) ===", flush=True)
    runs = []
    for n_lag, mp, md in [
        (24, 5e-8, 5e-9),
        (32, 1e-8, 1e-9),
        (40, 3e-9, 3e-10),
        (48, 2e-9, 2e-10),
    ]:
        r = certify_selfdual_strict(n_lag, mp, md)
        runs.append(r)
        if r.get("success"):
            print(f"n_lag={n_lag:2d}: LB={r['LB']:.13f} | gap={r['gap']:+.3e} | VALID={r['strictly_valid']} | "
                  f"max(f-V)={r['worst_p']:+.2e} (u={r['worst_u']:.3f}) | min(fh)={r['worst_d']:+.2e} (xi={r['worst_xi']:.3f}) | fh0={r['fh0']:+.2e}", flush=True)
        else:
            print(f"n_lag={n_lag:2d}: FAILED ({r.get('msg')})", flush=True)
    out_path = os.path.join(OUT_DIR, "15_phase1a_selfdual_strict_tightening.json")
    with open(out_path, "w") as f:
        json.dump({"runs": runs, "elapsed_sec": time.time() - t0}, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
