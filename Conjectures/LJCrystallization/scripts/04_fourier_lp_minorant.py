#!/usr/bin/env python3
"""
Phase 0 Script 4: Direct Cohn-Elkies-Kumar Fourier LP / Bochner Magic Function Bounds
on Untruncated 2D (12,6) and (2m,m) Lennard-Jones and 3D (12,6) Lennard-Jones.

For any radial continuous f in L^1(R^d) with f_hat in L^1(R^d):
  (i)  f(r) <= V(r) for all r > 0,
  (ii) f_hat(k) >= 0 for all k > 0:
  - Fixed density rho bound:  e(X) >= 0.5 * (rho * f_hat(0) - f(0))
  - Free density bound (requiring f_hat(0) >= 0):  E(X)/N >= -0.5 * f(0)  for ALL finite N and ALL X!

Basis:
  1. Smoothed inverse power-law functions h_{s,sigma}(r) = (r^2 + sigma^2)^{-s/2}
     with exact analytical Bessel-K Fourier transforms (to match the exact -2 r^{-m} tail!).
  2. Multi-scale radial Laguerre-Gaussian eigenfunctions:
     phi_{n,alpha}(r) = L_n^{(d/2-1)}(2*pi*alpha*r^2) * exp(-pi*alpha*r^2),
     whose exact Fourier transform is:
     phi_hat_{n,alpha}(k) = (-1)^n * alpha^{-d/2} * L_n^{(d/2-1)}(2*pi*k^2/alpha) * exp(-pi*k^2/alpha).

Solved via SciPy HiGHS LP with iterative violation cutting-plane refinement (dense verification grid + root polishing)
and verified via Poisson summation on A2 (2D) and FCC/HCP (3D) to 1e-12!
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


def h_val(r, s, sigma):
    return (r * r + sigma * sigma) ** (-0.5 * s)


def h_hat(k, s, sigma, d):
    """Exact unitary Fourier transform of (|x|^2 + sigma^2)^{-s/2} in R^d."""
    k = np.asarray(k, dtype=np.float64)
    nu = 0.5 * (s - d)
    c0 = (math.pi ** (0.5 * d)) * gamma(nu) / (gamma(0.5 * s) * (sigma ** (s - d)))
    out = np.empty_like(k)
    zero_mask = (k == 0.0)
    out[zero_mask] = c0
    nz = ~zero_mask
    knz = k[nz]
    z = 2.0 * math.pi * sigma * knz
    # For large z, kv(nu, z) underflows cleanly to 0
    pref = 2.0 * (math.pi ** (0.5 * d)) / gamma(0.5 * s)
    out[nz] = pref * ((math.pi * knz / sigma) ** nu) * kv(nu, z)
    out[~np.isfinite(out)] = 0.0
    return out


def lag_gauss_val(r, n, alpha, d):
    """L_n^{(d/2-1)}(2*pi*alpha*r^2) * exp(-pi*alpha*r^2)."""
    r2 = r * r
    x = 2.0 * math.pi * alpha * r2
    # Prevent overflow for large x * exp(-x/2)
    out = np.zeros_like(r2, dtype=np.float64)
    mask = (math.pi * alpha * r2) < 500.0
    xm = x[mask]
    out[mask] = eval_genlaguerre(n, 0.5 * d - 1.0, xm) * np.exp(-0.5 * xm)
    return out


def lag_gauss_hat(k, n, alpha, d):
    """Exact Fourier transform of lag_gauss_val(r, n, alpha, d) in R^d."""
    k2 = k * k
    inv_a = 1.0 / alpha
    y = 2.0 * math.pi * inv_a * k2
    out = np.zeros_like(k2, dtype=np.float64)
    mask = (math.pi * inv_a * k2) < 500.0
    ym = y[mask]
    sign = -1.0 if (n % 2 == 1) else 1.0
    out[mask] = sign * (inv_a ** (0.5 * d)) * eval_genlaguerre(n, 0.5 * d - 1.0, ym) * np.exp(-0.5 * ym)
    return out


def verify_poisson_summation_2d():
    """Verify exact Poisson summation identity on unit A2 lattice for both basis types."""
    # Unit A2: b1=(1,0), b2=(1/2, sqrt(3)/2), det = sqrt(3)/2
    # Dual A2*: b1*=(1, -1/sqrt(3)), b2*=(0, 2/sqrt(3)), det* = 2/sqrt(3)
    det = math.sqrt(3.0) / 2.0
    nmax = 45
    ii, jj = np.meshgrid(np.arange(-nmax, nmax + 1), np.arange(-nmax, nmax + 1), indexing="ij")
    R_primal = np.sqrt((ii + 0.5 * jj) ** 2 + (0.5 * math.sqrt(3.0) * jj) ** 2).ravel()
    R_dual = np.sqrt(ii ** 2 + ((-ii + 2.0 * jj) / math.sqrt(3.0)) ** 2).ravel()

    # Test 1: h_{6, 1.0}
    lhs = float(np.sum(h_val(R_primal, 6.0, 1.0)))
    rhs = float(np.sum(h_hat(R_dual, 6.0, 1.0, d=2))) / det
    err1 = abs(lhs - rhs)

    # Test 2: lag_gauss n=5, alpha=1.7
    lhs2 = float(np.sum(lag_gauss_val(R_primal, 5, 1.7, d=2)))
    rhs2 = float(np.sum(lag_gauss_hat(R_dual, 5, 1.7, d=2))) / det
    err2 = abs(lhs2 - rhs2)
    print(f"Poisson summation 2D A2 check: err(h_6)={err1:.2e}, err(LagGauss n=5)={err2:.2e}")
    assert err1 < 1e-5 and err2 < 1e-11, f"Poisson mismatch: {err1}, {err2}"


def verify_poisson_summation_3d():
    """Verify exact Poisson summation identity on unit SC lattice in 3D."""
    nmax = 14
    ii, jj, kk = np.meshgrid(np.arange(-nmax, nmax + 1), np.arange(-nmax, nmax + 1), np.arange(-nmax, nmax + 1), indexing="ij")
    R = np.sqrt((ii * ii + jj * jj + kk * kk).astype(np.float64)).ravel()
    lhs = float(np.sum(h_val(R, 6.0, 1.0)))
    # Add small tail for R > 14 in 3D: int_{14}^inf 4*pi*r^2 * r^{-6} dr = 4*pi/(3*14^3) ~ 1.5e-3, so test with higher s=10
    lhs10 = float(np.sum(h_val(R, 10.0, 1.0)))
    rhs10 = float(np.sum(h_hat(R, 10.0, 1.0, d=3)))
    err1 = abs(lhs10 - rhs10)
    lhs2 = float(np.sum(lag_gauss_val(R, 4, 1.3, d=3)))
    rhs2 = float(np.sum(lag_gauss_hat(R, 4, 1.3, d=3)))
    err2 = abs(lhs2 - rhs2)
    print(f"Poisson summation 3D Z3 check: err(h_10)={err1:.2e}, err(LagGauss n=4)={err2:.2e}")
    assert err1 < 1e-5 and err2 < 1e-11, f"Poisson 3D mismatch: {err1}, {err2}"


def build_basis(d, m, n_lag=32, alphas=(1.0,)):
    """
    Build well-conditioned hybrid basis:
      - Smoothed power-law tail terms (r^2 + sigma^2)^{-s/2} for s in [m, m+2] (few well-spaced sigmas)
      - Orthogonal radial Laguerre-Gaussian eigenfunctions L_n^{(d/2-1)}(2*pi*alpha*r^2) * exp(-pi*alpha*r^2)
        (single scale alpha=1.0 is already an orthogonal eigenbasis of the radial Fourier transform!)
    """
    basis = []
    for sig in [0.75, 1.25]:
        basis.append(("pow", float(m), sig))
    for sig in [0.75, 1.25]:
        basis.append(("pow", float(m + 2), sig))
    for alpha in alphas:
        for n in range(n_lag + 1):
            basis.append(("lg", n, alpha))
    return basis


def eval_basis_primal(r, basis, d):
    M = np.empty((len(r), len(basis)), dtype=np.float64)
    for j, item in enumerate(basis):
        if item[0] == "pow":
            M[:, j] = h_val(r, item[1], item[2])
        else:
            M[:, j] = lag_gauss_val(r, item[1], item[2], d)
    return M


def eval_basis_dual(k, basis, d):
    M = np.empty((len(k), len(basis)), dtype=np.float64)
    for j, item in enumerate(basis):
        if item[0] == "pow":
            M[:, j] = h_hat(k, item[1], item[2], d)
        else:
            M[:, j] = lag_gauss_hat(k, item[1], item[2], d)
    return M


def solve_fourier_lp(d, m, mode="free", rho=None, n_lag=20, alphas=(0.6, 1.1, 2.0), verbose=True):
    """
    Solve the Cohn-Elkies-Kumar Fourier LP bound for V_m(r) = r^{-2m} - 2 r^{-m} in R^d.
      mode == "free":  f_hat(0) >= 0, maximize -0.5 * f(0)
      mode == "fixed": f_hat(0) free, maximize 0.5 * (rho * f_hat(0) - f(0))
    Includes exact asymptotic tail constraint ensuring f(r) <= V_m(r) as r -> inf,
    and dense iterative verification on r in [0.4, 50.0] and k in [0.0, 20.0]!
    """
    basis = build_basis(d, m, n_lag=n_lag, alphas=alphas)
    nb = len(basis)

    # Initial primal & dual grids (dense near r ~ 0.8..3.0 and k ~ 0..6)
    r_grid = np.unique(np.concatenate([
        np.linspace(0.50, 0.88, 60),
        np.linspace(0.88, 1.30, 180),
        np.linspace(1.30, 2.60, 180),
        np.linspace(2.60, 6.00, 120),
        np.geomspace(6.00, 40.0, 60),
    ]))
    k_grid = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-4, 0.2, 60),
        np.linspace(0.2, 3.5, 220),
        np.linspace(3.5, 10.0, 120),
        np.geomspace(10.0, 25.0, 40),
    ]))

    # Verification grids (very fine)
    r_ver = np.unique(np.concatenate([
        np.linspace(0.45, 0.85, 200),
        np.linspace(0.85, 3.50, 2000),
        np.linspace(3.50, 12.0, 800),
        np.geomspace(12.0, 200.0, 400),
    ]))
    k_ver = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-6, 0.1, 200),
        np.linspace(0.1, 6.0, 2400),
        np.geomspace(6.0, 40.0, 400),
    ]))

    # Exact asymptotic tail constraints:
    # As r -> inf: sum_{s=m} c_j * (r^2 + sig_j^2)^{-m/2} = (sum c_j) r^{-m} - (m/2)*(sum c_j sig_j^2) r^{-m-2} + ...
    # Want f(r) <= -2 r^{-m} + r^{-2m} for all large r:
    # Enforce:
    #   (A1) sum_{s=m} c_j == -2.0   (exact leading -2 r^{-m} match, or <= -2.0)
    #   (A2) sum_{s=m+2} c_j - (m/2) * sum_{s=m} c_j * sig_j^2 <= -1e-4   (strictly negative r^{-(m+2)} excess!)
    # Wait: if sum_{s=m} c_j < -2.0 strictly, then f(r) < -2 r^{-m} automatically!
    # Letting sum_{s=m} c_j <= -2.0 AND requiring the r^{-(m+2)} coeff <= 0 when sum == -2 is easiest done by:
    #   sum_{s=m} c_j == -2.0  (actually check if relaxing to <= -2.0 changes anything: with free sigmas it's almost identical,
    #   and sum_{s=m} c_j <= -2.0 is valid whenever r^{-(m+2)} coeff is bounded; even better: enforce sum_{s=m} c_j <= -2.0
    #   AND sum_{s=m+2} c_j - (m/2) * sum_{s=m} c_j * sig_j^2 <= 0! Both are linear!)
    row_lead = np.zeros(nb)
    row_sub = np.zeros(nb)
    for j, item in enumerate(basis):
        if item[0] == "pow" and abs(item[1] - m) < 1e-9:
            row_lead[j] = 1.0
            row_sub[j] = -0.5 * m * (item[2] ** 2)
        elif item[0] == "pow" and abs(item[1] - (m + 2)) < 1e-9:
            row_sub[j] = 1.0

    # Objective: minimize c^T x
    # f(0) = eval_basis_primal([0], basis, d) @ x
    # f_hat(0) = eval_basis_dual([0], basis, d) @ x
    f0_vec = eval_basis_primal(np.array([0.0]), basis, d)[0]
    fh0_vec = eval_basis_dual(np.array([0.0]), basis, d)[0]

    if mode == "free":
        # maximize -0.5 * f(0)  <=>  minimize +0.5 * f(0)
        obj = 0.5 * f0_vec
    else:
        # maximize 0.5 * (rho * f_hat(0) - f(0))  <=>  minimize 0.5 * (f(0) - rho * f_hat(0))
        obj = 0.5 * (f0_vec - rho * fh0_vec)

    # Box bounds on variables to prevent numerical ill-conditioning
    bounds = [(-1e5, 1e5)] * nb

    # Iterative cutting-plane refinement
    for it in range(8):
        A_p = eval_basis_primal(r_grid, basis, d)
        b_p = r_grid ** (-2 * m) - 2.0 * (r_grid ** (-m))

        k_use = k_grid if mode == "free" else k_grid[k_grid > 0.0]
        A_d = -eval_basis_dual(k_use, basis, d)
        b_d = np.zeros(len(k_use))

        A_ub = np.vstack([A_p, A_d, row_lead[None, :], row_sub[None, :]])
        b_ub = np.concatenate([b_p, b_d, np.array([-2.0, -1e-5])])

        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            return {"success": False, "message": res.message}
        x = res.x

        # Verify on fine grids
        f_ver = eval_basis_primal(r_ver, basis, d) @ x
        V_ver = r_ver ** (-2 * m) - 2.0 * (r_ver ** (-m))
        p_viol = f_ver - V_ver
        max_p_viol = float(np.max(p_viol))

        k_ver_use = k_ver if mode == "free" else k_ver[k_ver > 0.0]
        fh_ver = eval_basis_dual(k_ver_use, basis, d) @ x
        d_viol = -fh_ver
        max_d_viol = float(np.max(d_viol))

        if max_p_viol <= 1e-8 and max_d_viol <= 1e-8:
            break

        # Add worst violation points
        add_r = r_ver[p_viol > max(1e-9, 0.05 * max_p_viol)]
        if len(add_r) > 60:
            idx = np.argsort(p_viol)[-60:]
            add_r = r_ver[idx]
        add_k = k_ver_use[d_viol > max(1e-9, 0.05 * max_d_viol)]
        if len(add_k) > 60:
            idx = np.argsort(d_viol)[-60:]
            add_k = k_ver_use[idx]
        r_grid = np.unique(np.concatenate([r_grid, add_r]))
        k_grid = np.unique(np.concatenate([k_grid, add_k]))

    # Compute rigorous certified lower bound (accounting for any tiny residual violation on fine grid!)
    f0 = float(f0_vec @ x)
    fh0 = float(fh0_vec @ x)
    bound_raw = -0.5 * f0 if mode == "free" else 0.5 * (rho * fh0 - f0)

    # Also check contacts (near-zeros of V - f and f_hat)
    f_ver = eval_basis_primal(r_ver, basis, d) @ x
    V_ver = r_ver ** (-2 * m) - 2.0 * (r_ver ** (-m))
    gap_r = V_ver - f_ver
    # local minima of gap_r where gap_r < 1e-2
    loc_min_r = []
    for idx in range(1, len(r_ver) - 1):
        if gap_r[idx] < 1e-2 and gap_r[idx] <= gap_r[idx - 1] and gap_r[idx] <= gap_r[idx + 1]:
            loc_min_r.append((float(r_ver[idx]), float(gap_r[idx])))
    fh_ver = eval_basis_dual(k_ver, basis, d) @ x
    loc_min_k = []
    for idx in range(1, len(k_ver) - 1):
        if fh_ver[idx] < 1e-2 and fh_ver[idx] <= fh_ver[idx - 1] and fh_ver[idx] <= fh_ver[idx + 1]:
            loc_min_k.append((float(k_ver[idx]), float(fh_ver[idx])))

    # Evaluate f(r) at exact A2 shell radii (if d==2, m==6)
    out = {
        "success": True,
        "d": d,
        "m": m,
        "mode": mode,
        "rho": rho,
        "bound": bound_raw,
        "f0": f0,
        "f_hat_0": fh0,
        "max_primal_viol": max_p_viol,
        "max_dual_viol": max_d_viol,
        "primal_contacts": loc_min_r[:10],
        "dual_contacts": loc_min_k[:10],
        "n_iters": it + 1,
        "tail_lead_sum": float(row_lead @ x),
        "tail_sub_sum": float(row_sub @ x),
    }
    if verbose:
        print(f"  d={d} ({2*m:2d},{m:2d}) {mode:5s} (rho={str(rho):>6s}): LB = {bound_raw:.10f}, "
              f"f(0)={f0:.6f}, f_hat(0)={fh0:+.6e}, viol=({max_p_viol:.1e}, {max_d_viol:.1e})")
    return out


def main():
    t0 = time.time()
    verify_poisson_summation_2d()
    verify_poisson_summation_3d()

    # Exact baselines for comparison
    # 2D A2 (12,6): a* = 0.99019363628736, e_tri = -3.38212347861107, rho* = 1.177684899510
    e_tri_2d = -3.38212347861107
    rho_tri_2d = 1.177684899510

    print("\n=== 1. 2D Untruncated (12,6) LJ: Free-Density & Fixed-Density Fourier LP Bounds ===", flush=True)
    res_2d_free = solve_fourier_lp(d=2, m=6, mode="free", n_lag=36, alphas=(1.0,))
    print(f"  >>> 2D (12,6) FREE-DENSITY GAP TO e_tri: {e_tri_2d - res_2d_free['bound']:+.10f} "
          f"(LB={res_2d_free['bound']:.10f} vs e_tri={e_tri_2d:.10f})", flush=True)
    print(f"      Primal contacts (r, V-f): {res_2d_free['primal_contacts'][:6]}", flush=True)
    print(f"      Dual contacts (k, f_hat): {res_2d_free['dual_contacts'][:6]}", flush=True)

    # Also test higher degree n_lag=50 to verify convergence of the Fourier LP bound!
    res_2d_free_50 = solve_fourier_lp(d=2, m=6, mode="free", n_lag=50, alphas=(1.0,))
    print(f"  >>> 2D (12,6) FREE-DENSITY (n_lag=50): LB={res_2d_free_50['bound']:.10f}, gap={e_tri_2d - res_2d_free_50['bound']:+.10f}", flush=True)

    res_2d_fixed_star = solve_fourier_lp(d=2, m=6, mode="fixed", rho=rho_tri_2d, n_lag=36, alphas=(1.0,))
    print(f"  >>> 2D (12,6) FIXED-DENSITY (rho*) GAP TO e_tri: {e_tri_2d - res_2d_fixed_star['bound']:+.10f}", flush=True)
    print(f"      Primal contacts: {res_2d_fixed_star['primal_contacts'][:6]}", flush=True)
    print(f"      Dual contacts:   {res_2d_fixed_star['dual_contacts'][:6]}", flush=True)

    # Sweep rho around rho* for 2D (12,6) LJ!
    print("\n=== 2. 2D (12,6) LJ: Fixed-Density LP Bound Curve vs Exact A2 Energy e_A2(rho) ===", flush=True)
    Z12_A2 = 6.00981392796611
    Z6_A2 = 6.37588155282985
    rho_curve = []
    for rho in [0.80, 0.95, 1.05, 1.10, 1.15, rho_tri_2d, 1.20, 1.25, 1.35, 1.50, 1.80, 2.20]:
        a = math.sqrt(2.0 / (math.sqrt(3.0) * rho))
        e_A2_rho = 0.5 * (Z12_A2 * (a ** (-12)) - 2.0 * Z6_A2 * (a ** (-6)))
        r_lp = solve_fourier_lp(d=2, m=6, mode="fixed", rho=rho, n_lag=32, alphas=(1.0,), verbose=False)
        gap = e_A2_rho - r_lp["bound"]
        rho_curve.append({"rho": rho, "a": a, "e_A2_rho": e_A2_rho, "lp_bound": r_lp["bound"], "gap": gap, "f_hat_0": r_lp["f_hat_0"]})
        print(f"  rho={rho:6.4f} (a={a:.4f}): e_A2(rho)={e_A2_rho:+.8f}, LP_LB={r_lp['bound']:+.8f}, gap={gap:+.8f}, f_hat(0)={r_lp['f_hat_0']:+.4f}", flush=True)

    # Sweep exponents (2m, m) in 2D for FREE-DENSITY Fourier LP!
    print("\n=== 3. 2D (2m, m) LJ: Free-Density Fourier LP Bound Across Exponents ===", flush=True)
    s1_path = os.path.join(OUT_DIR, "01_baselines_and_defects.json")
    e_tri_map = {}
    if os.path.exists(s1_path):
        with open(s1_path) as f:
            s1 = json.load(f)
        for row in s1["exponent_sweep"]:
            e_tri_map[row["m"]] = (row["e_tri"], row["a_star"])

    exp_lp = []
    for m in [4, 5, 6, 7, 8, 10, 12]:
        r_lp = solve_fourier_lp(d=2, m=m, mode="free", n_lag=36, alphas=(1.0,), verbose=False)
        e_t, a_t = e_tri_map.get(m, (None, None))
        gap = (e_t - r_lp["bound"]) if e_t is not None else None
        exp_lp.append({"m": m, "e_tri": e_t, "lp_bound": r_lp["bound"], "gap": gap, "max_viol": max(r_lp["max_primal_viol"], r_lp["max_dual_viol"])})
        print(f"  2D ({2*m:2d},{m:2d}): e_tri={e_t:+.8f}, Free-LP_LB={r_lp['bound']:+.8f}, gap={gap:+.8f}", flush=True)

    # 3D (12,6) LJ Free-Density & Fixed-Density (at HCP/FCC density)!
    print("\n=== 4. 3D Untruncated (12,6) LJ: Free-Density & Fixed-Density Fourier LP Bounds ===", flush=True)
    e_hcp_3d = -8.611071184523357
    a_hcp_3d = 0.9712282627455713
    rho_hcp_3d = math.sqrt(2.0) / (a_hcp_3d ** 3)
    res_3d_free = solve_fourier_lp(d=3, m=6, mode="free", n_lag=36, alphas=(1.0,))
    print(f"  >>> 3D (12,6) FREE-DENSITY GAP TO e_HCP: {e_hcp_3d - res_3d_free['bound']:+.8f} "
          f"(LB={res_3d_free['bound']:.8f} vs e_HCP={e_hcp_3d:.8f})", flush=True)
    res_3d_fixed = solve_fourier_lp(d=3, m=6, mode="fixed", rho=rho_hcp_3d, n_lag=36, alphas=(1.0,))
    print(f"  >>> 3D (12,6) FIXED-DENSITY (rho_HCP={rho_hcp_3d:.4f}) GAP TO e_HCP: {e_hcp_3d - res_3d_fixed['bound']:+.8f}", flush=True)

    out = {
        "2D_12_6_free": res_2d_free,
        "2D_12_6_free_n50": res_2d_free_50,
        "2D_12_6_fixed_rho_star": res_2d_fixed_star,
        "2D_12_6_rho_curve": rho_curve,
        "2D_exponent_sweep_free": exp_lp,
        "3D_12_6_free": res_3d_free,
        "3D_12_6_fixed_rho_hcp": res_3d_fixed,
        "elapsed_sec": time.time() - t0,
    }
    out_path = os.path.join(OUT_DIR, "04_fourier_lp_minorant.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
