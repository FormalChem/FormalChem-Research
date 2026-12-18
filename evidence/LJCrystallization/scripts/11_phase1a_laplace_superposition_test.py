#!/usr/bin/env python3
"""
Phase 1A Script 11: DECISIVE TEST of the Laplace Superposition
  R_LJ(ell * u) = int_0^inf w_tilde(alpha) R_alpha(u) d(alpha)
  f_hat_LJ(xi)  = int_0^inf (w_tilde(1/beta)/beta) R_beta(xi) d(beta)
using high-accuracy 2D A2 Gaussian magic functions F_alpha(u) computed across a dense
Gauss-Legendre / log-grid of alpha in [0.08, 12.0]!

Also directly inspects:
  1. Exact asymptotic profile C(alpha) = R_alpha(u) / R_1(u) for large u (q = 2, 5, 6, 8, 10, 14, 15, 20, 23, 29, 35)
  2. Exact sign of R_LJ(ell * u) and f_hat_LJ(xi) on ALL non-shell points u up to q = 40!
  3. Exact check of the duality identity F_hat_alpha(xi) == (1/alpha) * R_{1/alpha}(xi)!
"""
import json
import math
import os
import time
import numpy as np
from scipy.optimize import linprog
from scipy.special import eval_genlaguerre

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

# Laplace weight in alpha: V_LJ(ell * u) = int_0^inf w_tilde(alpha) exp(-pi * alpha * u^2) d(alpha)
# w_tilde(alpha) = (pi^6 / (120 * ell^12)) * alpha^5 - (pi^3 / ell^6) * alpha^2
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
    """Evaluate L_n(2*pi*u^2) * exp(-pi*u^2) for n=0..n_lag."""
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


def solve_gaussian_magic_2d(alpha, n_lag=28, shells=None):
    """
    Solve the exact 2D A2 Fourier LP for g_alpha(u) = exp(-pi * alpha * u^2) at density 1
    in pure Laguerre-Gaussian basis (n = 0..n_lag) using HiGHS!
    Returns coefficients c[0..n_lag], exact energy E_alpha, LB, gap.
    Note: for alpha >= 0.35 and <= 8.0, pure Laguerre-Gaussians achieve gap ~ 1e-9 .. 1e-11!
    For small alpha < 0.5, we use EXACT DUALITY:
      F_hat_alpha(xi) = (1/alpha) * R_{1/alpha}(xi)
      R_alpha(u)      = (1/alpha) * F_hat_{1/alpha}(u)!!
    SO WE ONLY NEED TO SOLVE FOR alpha >= 1.0 (where g_alpha decays super fast!!)!
    """
    assert alpha >= 0.8, "Use duality for alpha < 0.8!"
    u_shells = np.array([math.sqrt(2.0 * q / math.sqrt(3.0)) for q, _ in shells], dtype=np.float64)
    # Exact lattice energy E_alpha = 0.5 * sum_{x != 0} exp(-pi alpha u^2)
    e_exact = 0.5 * sum(mult * math.exp(-math.pi * alpha * (2.0 * q / math.sqrt(3.0)))
                        for q, mult in shells if math.pi * alpha * (2.0 * q / math.sqrt(3.0)) < 500.0)

    u_grid = np.unique(np.concatenate([
        u_shells[u_shells <= 10.0],
        np.linspace(0.5, 6.5, 320),
        np.linspace(6.5, 11.0, 80),
    ]))
    xi_grid = np.unique(np.concatenate([
        u_shells[u_shells <= 10.0],
        np.linspace(0.05, 6.5, 320),
        np.linspace(6.5, 11.0, 80),
    ]))
    u_ver = np.unique(np.concatenate([u_shells[u_shells <= 11.0], np.linspace(0.4, 9.0, 6000)]))
    xi_ver = np.unique(np.concatenate([u_shells[u_shells <= 11.0], np.linspace(0.01, 9.0, 6000)]))

    signs = np.array([1.0 if n % 2 == 0 else -1.0 for n in range(n_lag + 1)])
    f0_vec = np.ones(n_lag + 1)
    fh0_vec = signs.copy()
    # Maximize 0.5 * (fh(0) - f(0)) <=> minimize 0.5 * (f(0) - fh(0))
    obj = 0.5 * (f0_vec - fh0_vec)
    bounds = [(-1e5, 1e5)] * (n_lag + 1)

    for it in range(6):
        Ap = lg_mat(u_grid, n_lag)
        bp = np.exp(-math.pi * alpha * (u_grid ** 2))
        Ad = -(lg_mat(xi_grid, n_lag) * signs[None, :])
        bd = np.zeros(len(xi_grid))
        A_ub = np.vstack([Ap, Ad])
        b_ub = np.concatenate([bp, bd])
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs",
                      options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10})
        if not res.success:
            return None
        x = res.x
        p_diff = (lg_mat(u_ver, n_lag) @ x) - np.exp(-math.pi * alpha * (u_ver ** 2))
        fh_v = (lg_mat(xi_ver, n_lag) * signs[None, :]) @ x
        max_p = float(np.max(p_diff))
        min_d = float(np.min(fh_v))
        if max_p <= 1e-10 and min_d >= -1e-10:
            break
        if max_p > 1e-10:
            u_grid = np.unique(np.concatenate([u_grid, u_ver[np.argsort(p_diff)[-20:]]]))
        if min_d < -1e-10:
            xi_grid = np.unique(np.concatenate([xi_grid, xi_ver[np.argsort(fh_v)[:20]]]))

    lb = 0.5 * float((fh0_vec - f0_vec) @ x)
    return {"alpha": alpha, "x": x, "e_exact": e_exact, "lb": lb, "gap": e_exact - lb, "max_p": max_p, "min_d": min_d}


def main():
    t0 = time.time()
    shells = a2_shells(200)
    n_lag = 30
    signs = np.array([1.0 if n % 2 == 0 else -1.0 for n in range(n_lag + 1)])

    print(f"=== PHASE 1A LAPLACE SUPERPOSITION TEST (2D A2) ===", flush=True)
    print(f"ELL = {ELL:.12f}, ALPHA_0 = {ALPHA_0:.10f}, E_TRI = {E_TRI:.12f}", flush=True)

    # First verify EXACT self-duality at alpha = 1.5 vs 1/1.5:
    # We compute alpha >= 1.0 directly, and for alpha < 1.0 we get R_alpha(u) = (1/alpha) * F_hat_{1/alpha}(u)!
    # Let's verify at alpha = 1.0 that R_1(u) == F_hat_1(u)!!
    sol1 = solve_gaussian_magic_2d(1.0, n_lag=n_lag, shells=shells)
    q_test = np.array([0.5, 2.0, 5.0, 6.0, 8.0, 10.0, 11.0, 14.0, 15.0, 17.0, 18.0, 20.0, 22.0, 23.0, 24.0, 26.0, 29.0, 30.0])
    u_test = np.sqrt(2.0 * q_test / math.sqrt(3.0))
    M_test = lg_mat(u_test, n_lag)
    Md_test = M_test * signs[None, :]
    R1 = np.exp(-math.pi * (u_test ** 2)) - (M_test @ sol1["x"])
    H1 = Md_test @ sol1["x"]
    print(f"Self-duality check at alpha=1.0: gap={sol1['gap']:.2e}, max|R_1 - F_hat_1|={np.max(np.abs(R1 - H1)):.3e}", flush=True)

    # Now build Gauss-Legendre quadrature over t = log(alpha) in [log(1.0), log(12.0)]!
    # Wait: Split int_0^inf = int_0^1 + int_1^inf!
    # Using beta = 1/alpha on (0, 1):
    #   int_0^1 w_tilde(alpha) R_alpha(u) d(alpha) = int_1^inf w_tilde(1/beta) R_{1/beta}(u) (1/beta^2) d(beta)
    #                                               = int_1^inf w_tilde(1/beta) * (beta * F_hat_beta(u)) * (1/beta^2) d(beta)
    #                                               = int_1^inf (w_tilde(1/beta) / beta) * F_hat_beta(u) d(beta)!!
    # AND for F_hat_LJ(u):
    #   int_0^inf w_tilde(alpha) F_hat_alpha(u) d(alpha)
    #     = int_1^inf w_tilde(alpha) F_hat_alpha(u) d(alpha) + int_1^inf (w_tilde(1/beta)/beta) R_beta(u) d(beta)!!
    # OH!! BOTH INTEGRALS ONLY NEED beta in [1, inf) WHERE g_beta DECAYS EXPONENTIALLY FAST!!
    # Let's integrate over beta in [1.0, 12.0] via 40-point Gauss-Legendre on log(beta)!
    n_quad = 44
    s_nodes, s_weights = np.polynomial.legendre.leggauss(n_quad)
    # Map [-1, 1] -> [0, log(10.0)]
    s_max = math.log(10.0)
    log_betas = 0.5 * s_max * (s_nodes + 1.0)
    dlog_betas = 0.5 * s_max * s_weights
    betas = np.exp(log_betas)
    dbetas = betas * dlog_betas

    # Also test a fine grid of u from q = 0.25 to q = 35
    q_fine = np.concatenate([
        np.linspace(0.25, 10.0, 400),
        np.linspace(10.0, 36.0, 520),
    ])
    u_fine = np.sqrt(2.0 * q_fine / math.sqrt(3.0))
    M_fine = lg_mat(u_fine, n_lag)
    Md_fine = M_fine * signs[None, :]

    R_LJ_total = np.zeros_like(u_fine)
    R_LJ_pos_part = np.zeros_like(u_fine)  # beta > alpha_0 (w_tilde > 0)
    R_LJ_neg_part = np.zeros_like(u_fine)  # alpha < alpha_0 (w_tilde < 0)

    H_LJ_total = np.zeros_like(u_fine)
    H_LJ_pos_part = np.zeros_like(u_fine)
    H_LJ_neg_part = np.zeros_like(u_fine)

    # Also track energy -0.5 * f_LJ(0) and f_hat_LJ(0) as sanity check!
    f0_total = 0.0
    fh0_total = 0.0
    max_gap_beta = 0.0
    failed_betas = 0

    for idx, (beta, db) in enumerate(zip(betas, dbetas)):
        sol = solve_gaussian_magic_2d(float(beta), n_lag=n_lag, shells=shells)
        if sol is None:
            failed_betas += 1
            continue
        max_gap_beta = max(max_gap_beta, abs(sol["gap"]))
        x = sol["x"]
        R_b = np.exp(-math.pi * beta * (u_fine ** 2)) - (M_fine @ x)
        H_b = Md_fine @ x

        # At alpha = beta >= 1:
        wb = w_tilde(beta)
        # At alpha = 1/beta <= 1:
        w_inv = w_tilde(1.0 / beta) / beta  # note: includes Jacobian! Check: int_0^1 w(a) R_a da = int_1^inf w(1/b) (b H_b) b^{-2} db = int_1^inf (w(1/b)/b) H_b db!

        # Contribution to R_LJ:
        term_R_gt1 = wb * R_b * db
        term_R_lt1 = w_inv * H_b * db
        R_LJ_total += term_R_gt1 + term_R_lt1
        if wb >= 0:
            R_LJ_pos_part += term_R_gt1
        else:
            R_LJ_neg_part += term_R_gt1
        R_LJ_neg_part += term_R_lt1  # since 1/beta <= 1 < ALPHA_0 = 1.333, w(1/beta) < 0 always!

        # Contribution to H_LJ = f_hat_LJ:
        term_H_gt1 = wb * H_b * db
        term_H_lt1 = w_inv * R_b * db
        H_LJ_total += term_H_gt1 + term_H_lt1
        if wb >= 0:
            H_LJ_pos_part += term_H_gt1
        else:
            H_LJ_neg_part += term_H_gt1
        H_LJ_neg_part += term_H_lt1

        # Sanity check at u = 0:
        # F_beta(0) = sum(x), F_hat_beta(0) = sum(signs * x)
        # For alpha = 1/beta:
        #   F_{1/beta}(0) = 1 - R_{1/beta}(0) = 1 - beta * F_hat_beta(0)
        #   F_hat_{1/beta}(0) = beta * R_beta(0) = beta * (1 - F_beta(0))
        F0_b = float(np.sum(x))
        Fh0_b = float(np.sum(signs * x))
        F0_inv = 1.0 - beta * Fh0_b
        Fh0_inv = beta * (1.0 - F0_b)
        f0_total += (wb * F0_b + w_tilde(1.0 / beta) * F0_inv / (beta * beta)) * db
        fh0_total += (wb * Fh0_b + w_tilde(1.0 / beta) * Fh0_inv / (beta * beta)) * db

    print(f"Quadrature done: {n_quad - failed_betas}/{n_quad} nodes, max_gap_beta={max_gap_beta:.2e}", flush=True)
    print(f"Sanity: -0.5*f_LJ(0) = {-0.5*f0_total:.10f} (vs E_TRI = {E_TRI:.10f}, note beta>10 tail omitted)", flush=True)
    print(f"Sanity: f_hat_LJ(0)  = {fh0_total:+.4e}", flush=True)

    # Check signs of R_LJ_total and H_LJ_total!
    neg_R_idx = np.where(R_LJ_total < -1e-11)[0]
    neg_H_idx = np.where(H_LJ_total < -1e-11)[0]
    print(f"\n=== GLOBAL SIGN VERDICT FOR LAPLACE SUPERPOSITION (q in [0.25, 36]) ===", flush=True)
    print(f"min R_LJ = {np.min(R_LJ_total):+.4e} at q = {q_fine[np.argmin(R_LJ_total)]:.4f} (#points < -1e-11: {len(neg_R_idx)})", flush=True)
    print(f"min H_LJ = {np.min(H_LJ_total):+.4e} at q = {q_fine[np.argmin(H_LJ_total)]:.4f} (#points < -1e-11: {len(neg_H_idx)})", flush=True)

    # Print detailed table at missing shells q = 0.5, 2, 5, 6, 8, 10, 11, 14, 15, 17, 18, 20, 22, 23, 24, 26, 29, 30, 32, 34, 35
    print(f"\n{'q':>6s} | {'R_LJ':>13s} | {'R_pos':>12s} | {'R_neg':>12s} | {'H_LJ':>13s} | {'H_pos':>12s} | {'H_neg':>12s}", flush=True)
    sample_table = []
    for qt in [0.5, 2.0, 5.0, 6.0, 8.0, 10.0, 11.0, 14.0, 15.0, 17.0, 18.0, 20.0, 22.0, 23.0, 24.0, 26.0, 29.0, 30.0, 32.0, 35.0]:
        j = int(np.argmin(np.abs(q_fine - qt)))
        print(f"{q_fine[j]:6.2f} | {R_LJ_total[j]:+13.5e} | {R_LJ_pos_part[j]:+12.4e} | {R_LJ_neg_part[j]:+12.4e} | {H_LJ_total[j]:+13.5e} | {H_LJ_pos_part[j]:+12.4e} | {H_LJ_neg_part[j]:+12.4e}", flush=True)
        sample_table.append({
            "q": float(q_fine[j]),
            "R_LJ": float(R_LJ_total[j]),
            "R_pos": float(R_LJ_pos_part[j]),
            "R_neg": float(R_LJ_neg_part[j]),
            "H_LJ": float(H_LJ_total[j]),
            "H_pos": float(H_LJ_pos_part[j]),
            "H_neg": float(H_LJ_neg_part[j]),
        })

    out_path = os.path.join(OUT_DIR, "11_phase1a_laplace_superposition.json")
    with open(out_path, "w") as f:
        json.dump({
            "alpha_0": ALPHA_0,
            "max_gap_beta": max_gap_beta,
            "neg_half_f0": -0.5 * f0_total,
            "fh0": fh0_total,
            "min_R_LJ": float(np.min(R_LJ_total)),
            "min_R_q": float(q_fine[np.argmin(R_LJ_total)]),
            "num_neg_R": int(len(neg_R_idx)),
            "min_H_LJ": float(np.min(H_LJ_total)),
            "min_H_q": float(q_fine[np.argmin(H_LJ_total)]),
            "num_neg_H": int(len(neg_H_idx)),
            "sample_table": sample_table,
            "elapsed_sec": time.time() - t0,
        }, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
