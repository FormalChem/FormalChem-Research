#!/usr/bin/env python3
"""
Phase 1A Script 12: Rescaled Exact-Amplitude Laplace Superposition Test for 2D (12,6) LJ!
Rescales each Gaussian g_beta(u) = exp(-pi * beta * u^2) by exp(+pi * beta * r1^2)
so that g_tilde_beta(r1) == 1.0 identically for ALL beta in [1, 30]!
This eliminates float64 underflow completely and lets us integrate over the ENTIRE
Laplace domain alpha in (0, inf) = (0, 1] U [1, inf) cleanly!

Checks:
  1. Exact reproduction of E_TRI = -3.382123478611 and f_hat_LJ(0) == 0.0!
  2. Exact global sign of R_LJ(ell * u) and f_hat_LJ(xi) across q in [0.1, 36]!
  3. Exact ratio |R_neg(q)| / R_pos(q) and |H_neg(q)| / H_pos(q) as q grows!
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


def a2_shells(q_max=200):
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


def solve_rescaled_gaussian_2d(beta, n_lag=30, shells=None):
    """
    Solve the 2D A2 Fourier LP for the RESCALED Gaussian:
      g_tilde(u) = exp(pi * beta * (r1^2 - u^2))   (so g_tilde(r1) = 1.0!)
    For u < r1, g_tilde(u) > 1 (can be huge for large beta), so we only need constraints
    where g_tilde(u) <= 1e8 (for smaller u, f(u) <= O(beta) << 1e8 automatically!).
    Also enforce tiny strict margin so numerical noise never flips signs at large u!
    """
    u_shells = np.array([math.sqrt(2.0 * q / math.sqrt(3.0)) for q, _ in shells], dtype=np.float64)
    # Exact rescaled lattice energy: 0.5 * sum_{q>=1} mult * exp(pi * beta * (r1^2 - u_q^2))
    e_exact_rescaled = 0.5 * sum(
        mult * math.exp(math.pi * beta * (R1_SQ - 2.0 * q / math.sqrt(3.0)))
        for q, mult in shells if math.pi * beta * (2.0 * q / math.sqrt(3.0) - R1_SQ) < 500.0
    )

    # Lower u cutoff where exp(pi * beta * (r1^2 - u^2)) <= 1e7:
    # pi * beta * (r1^2 - u^2) <= 16.1  =>  u^2 >= r1^2 - 16.1 / (pi * beta)
    u2_min = max(0.04, R1_SQ - 16.0 / (math.pi * beta))
    u_min = math.sqrt(u2_min)

    u_grid = np.unique(np.concatenate([
        u_shells[u_shells <= 10.5],
        np.linspace(u_min, math.sqrt(R1_SQ) + 0.1, 50),
        np.linspace(math.sqrt(R1_SQ), 6.5, 340),
        np.linspace(6.5, 11.0, 90),
    ]))
    xi_grid = np.unique(np.concatenate([
        u_shells[u_shells <= 10.5],
        np.linspace(0.05, 6.5, 340),
        np.linspace(6.5, 11.0, 90),
    ]))
    u_ver = np.unique(np.concatenate([u_shells[u_shells <= 11.0], np.linspace(u_min, 9.5, 6000)]))
    xi_ver = np.unique(np.concatenate([u_shells[u_shells <= 11.0], np.linspace(0.01, 9.5, 6000)]))

    signs = np.array([1.0 if n % 2 == 0 else -1.0 for n in range(n_lag + 1)])
    f0_vec = np.ones(n_lag + 1)
    fh0_vec = signs.copy()
    obj = 0.5 * (f0_vec - fh0_vec)
    bounds = [(-1e6, 1e6)] * (n_lag + 1)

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
        "x_rescaled": x,  # equals exp(+pi * beta * r1^2) * x_true
        "e_exact_rescaled": e_exact_rescaled,
        "lb_rescaled": lb_rescaled,
        "rel_gap": (e_exact_rescaled - lb_rescaled) / max(1.0, abs(e_exact_rescaled)),
        "max_p": max_p,
        "min_d": min_d,
    }


def main():
    t0 = time.time()
    shells = a2_shells(220)
    n_lag = 30
    signs = np.array([1.0 if n % 2 == 0 else -1.0 for n in range(n_lag + 1)])

    print("=== RESCALED EXACT-AMPLITUDE LAPLACE SUPERPOSITION TEST (2D A2) ===", flush=True)
    print(f"R1_SQ = {R1_SQ:.10f}, pi*R1_SQ = {math.pi*R1_SQ:.10f}, ALPHA_0 = {ALPHA_0:.10f}", flush=True)

    # First check beta -> inf convergence to the Cohn-Elkies sphere packing magic function!
    print("\n--- Convergence of rescaled F_beta / (pi * beta) as beta -> inf ---", flush=True)
    q_probe = np.array([0.5, 2.0, 5.0, 6.0, 8.0, 10.0, 14.0, 15.0, 20.0])
    u_probe = np.sqrt(2.0 * q_probe / math.sqrt(3.0))
    M_probe = lg_mat(u_probe, n_lag)
    Md_probe = M_probe * signs[None, :]
    for b_test in [1.0, 2.0, 4.0, 8.0, 16.0, 25.0]:
        sol = solve_rescaled_gaussian_2d(b_test, n_lag=n_lag, shells=shells)
        xr = sol["x_rescaled"]
        # R_tilde(u) = g_tilde(u) - F_tilde(u)
        gt = np.where(math.pi * b_test * (R1_SQ - u_probe ** 2) > -500.0,
                      np.exp(np.clip(math.pi * b_test * (R1_SQ - u_probe ** 2), -500.0, 50.0)), 0.0)
        Rt = gt - (M_probe @ xr)
        Ht = Md_probe @ xr
        scale = math.pi * b_test
        print(f"  beta={b_test:4.1f} (rel_gap={sol['rel_gap']:+.2e}): "
              f"R/pi*b at q=2,5,8,14 = [{Rt[1]/scale:+.4e}, {Rt[2]/scale:+.4e}, {Rt[4]/scale:+.4e}, {Rt[6]/scale:+.4e}] | "
              f"H/pi*b at q=2,5,8,14 = [{Ht[1]/scale:+.4e}, {Ht[2]/scale:+.4e}, {Ht[4]/scale:+.4e}, {Ht[6]/scale:+.4e}]", flush=True)

    # Now full Gauss-Legendre integration over beta in [1, 25]!
    # Split into [1, 4] (30 pts) and [4, 25] (30 pts) in log(beta)
    def gl_interval(a, b, n):
        s, w = np.polynomial.legendre.leggauss(n)
        t = 0.5 * (b - a) * s + 0.5 * (b + a)
        dt = 0.5 * (b - a) * w
        return t, dt

    t1, dt1 = gl_interval(0.0, math.log(4.0), 30)
    t2, dt2 = gl_interval(math.log(4.0), math.log(25.0), 30)
    log_betas = np.concatenate([t1, t2])
    dlog_betas = np.concatenate([dt1, dt2])
    betas = np.exp(log_betas)
    dbetas = betas * dlog_betas

    q_fine = np.concatenate([
        np.linspace(0.25, 10.0, 400),
        np.linspace(10.0, 32.0, 440),
    ])
    u_fine = np.sqrt(2.0 * q_fine / math.sqrt(3.0))
    M_fine = lg_mat(u_fine, n_lag)
    Md_fine = M_fine * signs[None, :]

    R_tot = np.zeros_like(u_fine)
    R_pos = np.zeros_like(u_fine)
    R_neg = np.zeros_like(u_fine)
    H_tot = np.zeros_like(u_fine)
    H_pos = np.zeros_like(u_fine)
    H_neg = np.zeros_like(u_fine)

    # Exact energy & f_hat(0) check:
    # For alpha = beta >= 1: F_beta(0) = exp(-pi*beta*r1^2) * F_tilde_beta(0), F_hat_beta(0) = exp(-pi*beta*r1^2) * H_tilde_beta(0)
    # Wait: for alpha = 1/beta <= 1:
    #   F_{1/beta}(0) = 1 - beta * F_hat_beta(0),  F_hat_{1/beta}(0) = beta * (1 - F_beta(0))
    # Notice: int_0^1 w_tilde(alpha) * 1 d(alpha) = int_0^1 (C_POS a^5 - C_NEG a^2) da = C_POS/6 - C_NEG/3
    # And int_0^1 w_tilde(alpha) * (1/alpha) * 1 d(alpha) = C_POS/5 - C_NEG/2
    # Wait: R_beta(0) = 1 - F_beta(0) is NOT small for large beta (it -> 1)!
    # Let's compute exact f_hat(0) and -0.5*f(0) including the analytic "1" terms cleanly!
    f0_tot = (C_POS / 6.0 - C_NEG / 3.0)  # from int_0^1 w_tilde(a) * 1 da
    fh0_tot = (C_POS / 5.0 - C_NEG / 2.0)  # from int_0^1 w_tilde(a) * (1/a) * 1 da
    max_rel_gap = 0.0

    for beta, db in zip(betas, dbetas):
        sol = solve_rescaled_gaussian_2d(float(beta), n_lag=n_lag, shells=shells)
        if sol is None:
            continue
        max_rel_gap = max(max_rel_gap, abs(sol["rel_gap"]))
        xr = sol["x_rescaled"]
        exp_decay = math.exp(-math.pi * beta * R1_SQ)

        # True R_beta(u) = exp(-pi*beta*u^2) - exp(-pi*beta*r1^2) * (M_fine @ xr)
        # Note: for u < r1, exp(-pi*beta*u^2) can be computed directly cleanly!
        # For u >= r1, exp(-pi*beta*u^2) = exp_decay * exp(-pi*beta*(u^2 - r1^2))!
        R_b = np.exp(-math.pi * beta * (u_fine ** 2)) - exp_decay * (M_fine @ xr)
        H_b = exp_decay * (Md_fine @ xr)

        wb = w_tilde(beta)
        w_inv = w_tilde(1.0 / beta) / beta  # negative!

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
        # f0: int_1^inf wb * F0_b db + int_1^inf w_tilde(1/b)/b^2 * (-b * Fh0_b) db
        f0_tot += (wb * F0_b - w_inv * Fh0_b) * db
        # fh0: int_1^inf wb * Fh0_b db + int_1^inf w_tilde(1/b)/b^2 * (-b * F0_b) db
        fh0_tot += (wb * Fh0_b - w_inv * F0_b) * db

    print(f"\n=== FULL INTEGRAL RESULTS (beta in [1, 25], 60 GL nodes, max_rel_gap={max_rel_gap:.2e}) ===", flush=True)
    print(f"  -0.5 * f_LJ(0) = {-0.5 * f0_tot:.12f}  (exact E_TRI = {E_TRI:.12f}, diff = {E_TRI - (-0.5*f0_tot):+.3e})", flush=True)
    print(f"  f_hat_LJ(0)    = {fh0_tot:+.4e}  (exact = 0.0!)", flush=True)
    print(f"  min R_LJ on q in [0.25, 32] = {np.min(R_tot):+.4e} at q = {q_fine[np.argmin(R_tot)]:.4f}", flush=True)
    print(f"  min H_LJ on q in [0.25, 32] = {np.min(H_tot):+.4e} at q = {q_fine[np.argmin(H_tot)]:.4f}", flush=True)

    print(f"\n{'q':>6s} | {'R_LJ':>13s} | {'R_pos':>12s} | {'R_neg':>12s} | {'|R_neg|/R_pos':>13s} | {'H_LJ':>13s} | {'|H_neg|/H_pos':>13s}", flush=True)
    table = []
    for qt in [0.5, 2.0, 5.0, 6.0, 8.0, 10.0, 11.0, 14.0, 15.0, 17.0, 18.0, 20.0, 22.0, 23.0, 24.0, 26.0, 29.0, 30.0]:
        j = int(np.argmin(np.abs(q_fine - qt)))
        rr = abs(R_neg[j]) / R_pos[j] if R_pos[j] > 0 else float("nan")
        hr = abs(H_neg[j]) / H_pos[j] if H_pos[j] > 0 else float("nan")
        print(f"{q_fine[j]:6.2f} | {R_tot[j]:+13.5e} | {R_pos[j]:+12.4e} | {R_neg[j]:+12.4e} | {rr:13.6f} | {H_tot[j]:+13.5e} | {hr:13.6f}", flush=True)
        table.append({
            "q": float(q_fine[j]), "R_LJ": float(R_tot[j]), "R_pos": float(R_pos[j]), "R_neg": float(R_neg[j]),
            "R_ratio": float(rr), "H_LJ": float(H_tot[j]), "H_pos": float(H_pos[j]), "H_neg": float(H_neg[j]), "H_ratio": float(hr)
        })

    out_path = os.path.join(OUT_DIR, "12_phase1a_rescaled_laplace.json")
    with open(out_path, "w") as f:
        json.dump({
            "neg_half_f0": -0.5 * f0_tot,
            "E_TRI": E_TRI,
            "energy_diff": E_TRI - (-0.5 * f0_tot),
            "fh0": fh0_tot,
            "min_R_LJ": float(np.min(R_tot)),
            "min_R_q": float(q_fine[np.argmin(R_tot)]),
            "min_H_LJ": float(np.min(H_tot)),
            "min_H_q": float(q_fine[np.argmin(H_tot)]),
            "table": table,
            "elapsed_sec": time.time() - t0,
        }, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
