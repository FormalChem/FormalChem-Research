#!/usr/bin/env python3
"""
Phase 1A Script 13: High-Degree Convergence Check of |R_neg(q)| / R_pos(q) and |H_neg(q)| / H_pos(q)
for the 2D A2 Exact Laplace Superposition!

Compares n_lag = 30 vs n_lag = 44 (and checks beta up to 30, plus fixes the exact f0/fh0 sanity integral)
to determine whether the slow rise of |R_neg|/R_pos at q=15..30 in Script 12 was a finite-n_lag artifact
OR a true large-q sign change!
Also checks individual beta profiles of R_beta(q) and H_beta(q) for beta in {1, 1.33, 2, 4, 8, 16}!
"""
import json
import math
import os
import time
import numpy as np
from scipy.optimize import linprog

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

R1_SQ = 2.0 / math.sqrt(3.0)
C_POS = (math.pi ** 6) / (120.0 * (ELL ** 12))
C_NEG = (math.pi ** 3) / (ELL ** 6)
ALPHA_0 = (C_NEG / C_POS) ** (1.0 / 3.0)


def w_tilde(alpha):
    return C_POS * (alpha ** 5) - C_NEG * (alpha ** 2)


def a2_shells(q_max=250):
    counts = {}
    lim = int(q_max ** 0.5) + 3
    for m in range(-lim, lim + 1):
        for n in range(-lim, lim + 1):
            q = m * m + m * n + n * n
            if 0 < q <= q_max:
                counts[q] = counts.get(q, 0) + 1
    return sorted(counts.items())


def lg_mat(u, n_lag):
    u2 = u * u
    x = 2.0 * math.pi * u2
    ex = np.where(math.pi * u2 < 500.0, np.exp(-np.minimum(500.0, math.pi * u2)), 0.0)
    M = np.zeros((len(u), n_lag + 1), dtype=np.float64)
    M[:, 0] = ex
    if n_lag >= 1:
        M[:, 1] = (1.0 - x) * ex
    for n in range(1, n_lag):
        M[:, n + 1] = ((2 * n + 1 - x) * M[:, n] - n * M[:, n - 1]) / (n + 1)
    return M


def solve_rescaled_gaussian_2d(beta, n_lag=44, shells=None):
    u_shells = np.array([math.sqrt(2.0 * q / math.sqrt(3.0)) for q, _ in shells], dtype=np.float64)
    e_exact_rescaled = 0.5 * sum(
        mult * math.exp(math.pi * beta * (R1_SQ - 2.0 * q / math.sqrt(3.0)))
        for q, mult in shells if math.pi * beta * (2.0 * q / math.sqrt(3.0) - R1_SQ) < 500.0
    )
    u2_min = max(0.04, R1_SQ - 16.0 / (math.pi * beta))
    u_min = math.sqrt(u2_min)

    u_max = 12.5 if n_lag >= 40 else 10.5
    u_grid = np.unique(np.concatenate([
        u_shells[u_shells <= u_max],
        np.linspace(u_min, math.sqrt(R1_SQ) + 0.1, 45),
        np.linspace(math.sqrt(R1_SQ), 7.5, 420),
        np.linspace(7.5, u_max, 120),
    ]))
    xi_grid = np.unique(np.concatenate([
        u_shells[u_shells <= u_max],
        np.linspace(0.05, 7.5, 420),
        np.linspace(7.5, u_max, 120),
    ]))
    u_ver = np.unique(np.concatenate([u_shells[u_shells <= u_max], np.linspace(u_min, u_max - 0.5, 7000)]))
    xi_ver = np.unique(np.concatenate([u_shells[u_shells <= u_max], np.linspace(0.01, u_max - 0.5, 7000)]))

    signs = np.array([1.0 if n % 2 == 0 else -1.0 for n in range(n_lag + 1)])
    f0_vec = np.ones(n_lag + 1)
    fh0_vec = signs.copy()
    obj = 0.5 * (f0_vec - fh0_vec)
    bounds = [(-1e7, 1e7)] * (n_lag + 1)

    def g_tilde(u):
        arg = math.pi * beta * (R1_SQ - u * u)
        return np.where(arg > -500.0, np.exp(np.clip(arg, -500.0, 50.0)), 0.0)

    x = None
    for it in range(7):
        Ap = lg_mat(u_grid, n_lag)
        bp = g_tilde(u_grid)
        Ad = -(lg_mat(xi_grid, n_lag) * signs[None, :])
        bd = np.zeros(len(xi_grid))
        A_ub = np.vstack([Ap, Ad])
        b_ub = np.concatenate([bp, bd])
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs",
                      options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10})
        if not res.success:
            return None
        x = res.x
        p_diff = (lg_mat(u_ver, n_lag) @ x) - g_tilde(u_ver)
        fh_v = (lg_mat(xi_ver, n_lag) * signs[None, :]) @ x
        max_p = float(np.max(p_diff))
        min_d = float(np.min(fh_v))
        if max_p <= 1e-10 and min_d >= -1e-10:
            break
        if max_p > 1e-10:
            u_grid = np.unique(np.concatenate([u_grid, u_ver[np.argsort(p_diff)[-25:]]]))
        if min_d < -1e-10:
            xi_grid = np.unique(np.concatenate([xi_grid, xi_ver[np.argsort(fh_v)[:25]]]))

    lb_rescaled = 0.5 * float((fh0_vec - f0_vec) @ x)
    return {
        "beta": beta,
        "x_rescaled": x,
        "rel_gap": (e_exact_rescaled - lb_rescaled) / max(1.0, abs(e_exact_rescaled)),
        "max_p": max_p,
        "min_d": min_d,
    }


def run_for_nlag(n_lag, shells):
    signs = np.array([1.0 if n % 2 == 0 else -1.0 for n in range(n_lag + 1)])

    def gl_interval(a, b, n):
        s, w = np.polynomial.legendre.leggauss(n)
        return 0.5 * (b - a) * s + 0.5 * (b + a), 0.5 * (b - a) * w

    # Integrate beta in [1, 30] in 3 segments for ultra-high quadrature accuracy
    t1, dt1 = gl_interval(0.0, math.log(2.5), 24)
    t2, dt2 = gl_interval(math.log(2.5), math.log(8.0), 24)
    t3, dt3 = gl_interval(math.log(8.0), math.log(30.0), 20)
    log_betas = np.concatenate([t1, t2, t3])
    dlog_betas = np.concatenate([dt1, dt2, dt3])
    betas = np.exp(log_betas)
    dbetas = betas * dlog_betas

    q_pts = np.array([0.5, 2.0, 5.0, 6.0, 8.0, 10.0, 11.0, 14.0, 15.0, 17.0, 18.0, 20.0, 22.0, 23.0, 24.0, 26.0, 29.0, 30.0, 32.0, 34.0, 35.0, 38.0, 40.0])
    u_pts = np.sqrt(2.0 * q_pts / math.sqrt(3.0))
    M_pts = lg_mat(u_pts, n_lag)
    Md_pts = M_pts * signs[None, :]

    R_tot = np.zeros_like(u_pts)
    R_pos = np.zeros_like(u_pts)
    R_neg = np.zeros_like(u_pts)
    H_tot = np.zeros_like(u_pts)
    H_pos = np.zeros_like(u_pts)
    H_neg = np.zeros_like(u_pts)

    # Exact sanity integrals over alpha in [1/30, 30] ONLY (consistent limits!):
    # int_{1/30}^1 w_tilde(a) * 1 da and int_{1/30}^1 w_tilde(a)/a * 1 da
    a_lo = 1.0 / 30.0
    f0_tot = (C_POS / 6.0) * (1.0 - a_lo ** 6) - (C_NEG / 3.0) * (1.0 - a_lo ** 3)
    fh0_tot = (C_POS / 5.0) * (1.0 - a_lo ** 5) - (C_NEG / 2.0) * (1.0 - a_lo ** 2)
    # Wait: ALSO add analytic integral of alpha in (0, 1/30) where F_a(0) = 1 - O(e^{-30*3.63}) and F_hat_a(0) = 1/a + O(e^{-108})!
    f0_tot += (C_POS / 6.0) * (a_lo ** 6) - (C_NEG / 3.0) * (a_lo ** 3)
    fh0_tot += (C_POS / 5.0) * (a_lo ** 5) - (C_NEG / 2.0) * (a_lo ** 2)

    ok_count = 0
    for beta, db in zip(betas, dbetas):
        sol = solve_rescaled_gaussian_2d(float(beta), n_lag=n_lag, shells=shells)
        if sol is None:
            continue
        ok_count += 1
        xr = sol["x_rescaled"]
        exp_decay = math.exp(-math.pi * beta * R1_SQ)

        R_b = np.exp(-math.pi * beta * (u_pts ** 2)) - exp_decay * (M_pts @ xr)
        H_b = exp_decay * (Md_pts @ xr)

        wb = w_tilde(beta)
        w_inv = w_tilde(1.0 / beta) / beta

        tR_gt1 = wb * R_b * db
        tR_lt1 = w_inv * H_b * db
        R_tot += tR_gt1 + tR_lt1
        if wb >= 0:
            R_pos += tR_gt1
        else:
            R_neg += tR_gt1
        R_neg += tR_lt1

        tH_gt1 = wb * H_b * db
        tH_lt1 = w_inv * R_b * db
        H_tot += tH_gt1 + tH_lt1
        if wb >= 0:
            H_pos += tH_gt1
        else:
            H_neg += tH_gt1
        H_neg += tH_lt1

        F0_b = exp_decay * float(np.sum(xr))
        Fh0_b = exp_decay * float(np.sum(signs * xr))
        f0_tot += (wb * F0_b - w_inv * Fh0_b) * db
        fh0_tot += (wb * Fh0_b - w_inv * F0_b) * db

    print(f"\n=== n_lag = {n_lag} (ok={ok_count}/{len(betas)}) ===", flush=True)
    print(f"  -0.5*f(0) = {-0.5*f0_tot:.12f} (E_TRI = {E_TRI:.12f}, diff = {E_TRI - (-0.5*f0_tot):+.3e}) | fh(0) = {fh0_tot:+.3e}", flush=True)
    print(f"  {'q':>5s} | {'R_LJ':>12s} | {'|Rn|/Rp':>9s} | {'H_LJ':>12s} | {'|Hn|/Hp':>9s}", flush=True)
    rows = []
    for j, q in enumerate(q_pts):
        rr = abs(R_neg[j]) / R_pos[j] if R_pos[j] != 0 else float("nan")
        hr = abs(H_neg[j]) / H_pos[j] if H_pos[j] != 0 else float("nan")
        print(f"  {q:5.1f} | {R_tot[j]:+12.4e} | {rr:9.5f} | {H_tot[j]:+12.4e} | {hr:9.5f}", flush=True)
        rows.append({"q": float(q), "R_LJ": float(R_tot[j]), "R_ratio": float(rr), "H_LJ": float(H_tot[j]), "H_ratio": float(hr)})
    return {"n_lag": n_lag, "ok": ok_count, "lb": -0.5 * f0_tot, "fh0": fh0_tot, "rows": rows}


def main():
    t0 = time.time()
    shells = a2_shells(260)
    res30 = run_for_nlag(30, shells)
    res44 = run_for_nlag(44, shells)
    out_path = os.path.join(OUT_DIR, "13_phase1a_nlag_convergence.json")
    with open(out_path, "w") as f:
        json.dump({"n30": res30, "n44": res44, "elapsed_sec": time.time() - t0}, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
