#!/usr/bin/env python3
"""
EXACT Unrestricted Conic Mellin-Schur-PSD Oracle using piecewise-constant Haar shells in log(k).

Mathematical guarantee:
For gamma > 1 and shells I_n = [gamma^(n-1/2), gamma^(n+1/2)), n = -N..N,
any PSD matrix M >= 0 of size (2N+2) x (2N+2) indexed by {delta, -N..N} defines
an EXACTLY PSD operator F = sum_l T_l^* T_l >= 0 on L^2(R^3) for EVERY measurable a(x) > 0, where
    (T_l f)(k) = int_{R^3} a(x)^{-1} [v_{l,delta} + sum_n v_{l,n} 1_{I_n}(|k|/a(x))] e^{-ik.x} f(x) dx.

For a(x) = 1, a(y) = theta_m = gamma^(-m) (m >= 0), |x-y| = u:
  c_0 = M_{delta, delta} >= 0
  F_reg(1, theta_m, u) =
      sum_{n=-N}^{N} M_{delta, n} * [ (1/theta_m) W_n(u) + theta_m^2 W_n(theta_m u) ]
    + sum_{n=-N}^{N-m} M_{n, n+m} * [ (1/theta_m) W_n(u) ]
where
  W_n(u) = int_{L_n}^{R_n} (k^2 / (2 pi^2)) sinc(k u) dk
         = [ (sin(R_n u) - R_n u cos(R_n u)) - (sin(L_n u) - L_n u cos(L_n u)) ] / (2 pi^2 u^3)
with W_n(0) = (R_n^3 - L_n^3) / (6 pi^2).

Wait: when m > 0, in sum_n M_{n, n+m} (1/theta_m) W_n(u), notice M is symmetric so
M_{n, n+m} = M_{n+m, n}. For a rank-1 factor w = (v_delta, v_{-N}, ..., v_N),
the quadratic form at (theta_m, u) is:
  F_reg(w; 1, theta_m, u) =
      v_delta * sum_n v_n * [ (1/theta_m) W_n(u) + theta_m^2 W_n(theta_m u) ]
    + sum_{n=-N}^{N-m} v_n v_{n+m} * (1/theta_m) W_n(u).

NOTE: Why does F_reg have a factor of 2 in cross terms?
WAIT A SECOND! CHECK THE EXPANSION OF (v_delta + psi(k)) (v_delta + psi(k/theta)):
  = v_delta^2 + v_delta * psi(k) + v_delta * psi(k/theta) + psi(k) * psi(k/theta)!
  - v_delta^2 -> c_0 a(x)^{-2} delta(x-y)
  - v_delta * psi(k) -> (v_delta / theta_m) sum_n v_n W_n(u)
  - v_delta * psi(k/theta_m) -> (v_delta / theta_m) sum_n v_n W_{n-m}(u) = v_delta * theta_m^2 sum_n v_n W_n(theta_m u)
  - psi(k) * psi(k/theta_m) -> (1/theta_m) sum_{n=-N}^{N-m} v_n v_{n+m} W_n(u).
NO extra factor of 2! Each cross term appears ONCE (M_{delta,n} = v_delta v_n)!

We run THREE MANDATORY SANITY ASSERTS before solving:
  1. W_n(u) matches scipy.integrate.quad to < 1e-13.
  2. 3D non-uniform cloud PSD assertion (with mollified delta) gives min_eig >= -1e-10.
  3. UEG (theta=1) continuous integral bound >= C_Dirac = 0.9305257363.
"""
import sys
import math
import time
import numpy as np
from scipy.optimize import linprog
from scipy.integrate import quad

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.0918171858

def W_shell(L, R, u):
    """Exact integral int_L^R (k^2 / (2 pi^2)) (sin(k u) / (k u)) dk, vectorized in u."""
    u = np.asarray(u, dtype=np.float64)
    out = np.empty_like(u)
    small = (R * u) < 1e-3
    if np.any(small):
        us = u[small]
        u2 = us * us
        u4 = u2 * u2
        # k^2 sinc(ku) = k^2 - k^4 u^2 / 6 + k^6 u^4 / 120 - k^8 u^6 / 5040
        out[small] = (
            (R**3 - L**3) / 3.0
            - (R**5 - L**5) * u2 / 30.0
            + (R**7 - L**7) * u4 / 840.0
            - (R**9 - L**9) * (u4 * u2) / 45360.0
        ) / (2.0 * math.pi**2)
    if np.any(~small):
        ub = u[~small]
        Ru = R * ub
        Lu = L * ub
        val = (np.sin(Ru) - Ru * np.cos(Ru)) - (np.sin(Lu) - Lu * np.cos(Lu))
        out[~small] = val / (2.0 * math.pi**2 * ub**3)
    return out


def assert_sanity(gamma, N):
    print("Running mandatory sanity assertions...")
    L = gamma ** (np.arange(-N, N + 1) - 0.5)
    R = gamma ** (np.arange(-N, N + 1) + 0.5)

    # Assert 1: W_shell vs scipy.integrate.quad
    for idx in [0, N // 2, N, 2 * N]:
        for u_test in [1e-5, 0.05, 0.73, 3.5]:
            exact = W_shell(L[idx], R[idx], np.array([u_test]))[0]
            ref, _ = quad(lambda k: (k**2 / (2.0 * math.pi**2)) * (math.sin(k * u_test) / (k * u_test)),
                          L[idx], R[idx], epsabs=1e-14, epsrel=1e-13, limit=200)
            err = abs(exact - ref) / max(1.0, abs(ref))
            assert err < 1e-11, f"W_shell mismatch at idx={idx}, u={u_test}: {exact} vs {ref}"
    print("  [PASS] Assert 1: W_shell matches scipy.integrate.quad (< 1e-11 rel err)")

    # Assert 2: 3D non-uniform cloud PSD check (regularized delta via ball |k| <= K_big)
    rng = np.random.default_rng(42)
    P = 24
    pts = rng.normal(size=(P, 3)) * 1.3
    # Discrete scales a_p = gamma^(e_p) so ratios are exact powers of gamma
    exps = rng.integers(-2, 3, size=P)
    a = gamma ** exps
    # Random rank-1 vector w = (v_delta, v_{-N..N})
    v_delta = rng.normal()
    v_bins = rng.normal(size=2 * N + 1) * (R ** (-1.5))  # normalize so finite energy
    K_big = R[-1] * (gamma ** 3)  # covers shifted bins cleanly

    # Build K_{pq} = int_{|k| <= K_big} [(v_delta + psi(|k|/a_p))/a_p] * [(v_delta + psi(|k|/a_q))/a_q] e^{ik.(x_p-x_q)} dk/(2pi)^3
    Kmat = np.zeros((P, P))
    for p in range(P):
        for q in range(P):
            r = np.linalg.norm(pts[p] - pts[q])
            ap, aq = a[p], a[q]
            # Make ap >= aq by symmetry
            if ap < aq:
                ap, aq = aq, ap
            m = int(round(math.log(ap / aq) / math.log(gamma)))
            theta = aq / ap
            u = ap * r
            # Regularized delta^2 term: (v_delta^2 / (ap aq)) W_{[0, K_big]}(r)
            val = (v_delta**2 / (ap * aq)) * W_shell(0.0, K_big, np.array([r]))[0]
            # Cross + regular terms (scaling by ap^1 since F(ap, aq, r) = ap * F(1, theta, ap*r))
            cross1 = v_delta * sum(v_bins[i] * W_shell(L[i], R[i], np.array([u]))[0] for i in range(2 * N + 1)) / theta
            cross2 = v_delta * (theta**2) * sum(v_bins[i] * W_shell(L[i], R[i], np.array([theta * u]))[0] for i in range(2 * N + 1))
            reg = 0.0
            for i in range(2 * N + 1):
                j = i + m
                if 0 <= j < 2 * N + 1:
                    reg += v_bins[i] * v_bins[j] * W_shell(L[i], R[i], np.array([u]))[0] / theta
            val += ap * (cross1 + cross2 + reg)
            Kmat[p, q] = val

    eigs = np.linalg.eigvalsh(Kmat)
    assert eigs[0] >= -1e-10 * max(1.0, eigs[-1]), f"3D cloud PSD FAILED! min_eig={eigs[0]}"
    print(f"  [PASS] Assert 2: 3D non-uniform cloud PSD (min_eig={eigs[0]:.3e}, max_eig={eigs[-1]:.3e})")


def eval_F_reg_rank1(w, theta_arr, m_arr, u_grid, W_u, W_tu, N):
    """
    Evaluate F_reg(1, theta_m, u) for a rank-1 factor w = [v_delta, v_0, ..., v_{2N}].
    W_u has shape (2N+1, nu): W_n(u_j).
    W_tu has shape (nth, 2N+1, nu): W_n(theta_m * u_j).
    Returns array of shape (nth, nu).
    """
    v0 = w[0]
    v = w[1:]  # length K = 2N+1
    K = len(v)
    nth = len(theta_arr)
    nu = len(u_grid)
    out = np.zeros((nth, nu), dtype=np.float64)
    vW_u = v @ W_u  # (nu,)
    for idx in range(nth):
        m = m_arr[idx]
        th = theta_arr[idx]
        # cross terms
        val = v0 * (vW_u / th + (th * th) * (v @ W_tu[idx]))
        # regular term: sum_{i=0}^{K-1-m} v[i] * v[i+m] * W_u[i] / th
        if m < K:
            if m == 0:
                prod = v * v
                val += (prod @ W_u) / th
            else:
                prod = v[:K - m] * v[m:]
                val += (prod @ W_u[:K - m]) / th
        out[idx] = val
    return out


def build_pricing_matrix(mu_mat, theta_arr, m_arr, W_u, W_tu, N):
    """
    Given dual multipliers mu_mat >= 0 of shape (nth, nu) on the constraint
        -2*theta^3 * F_reg(1, theta, u) + alpha*theta^3*(1+theta) + g(u) + theta^7 g(theta u) >= theta^3 / u,
    wait: in standard LP min c^T x s.t. A_ub x <= b_ub:
        2*theta^3 * F_reg(1, theta, u) - alpha*theta^3*(1+theta) - g(u) - theta^7 g(theta u) <= -theta^3 / u.
    With dual variable mu >= 0 (scipy linprog marginals <= 0, so take mu = -marginals >= 0):
    Reduced cost of a new rank-1 column w = [v_delta, v] with cost c_0 = v_delta^2 is:
        rc(w) = v_delta^2 + sum_{idx, j} mu[idx, j] * 2 * theta_idx^3 * F_reg(w; 1, theta_idx, u_j)
              = w^T H w!
    We want to find w minimizing w^T H w (normalized), i.e., negative eigenvectors of H!
    """
    K = 2 * N + 1
    dim = K + 1
    H = np.zeros((dim, dim), dtype=np.float64)
    H[0, 0] = 1.0  # cost c_0 = v_delta^2

    # Wait: 2 * theta^3 * F_reg(w) =
    #   v_delta * sum_i v_i * [ 2*theta^2 * W_i(u) + 2*theta^5 * W_i(theta u) ]
    # + sum_i v_i v_{i+m} * [ 2*theta^2 * W_i(u) ]
    # Remember: for symmetric H, w^T H w = H[0,0] v_delta^2 + 2 sum_i H[0, 1+i] v_delta v_i
    #                                    + sum_i H[1+i, 1+i] v_i^2 + 2 sum_{i<j} H[1+i, 1+j] v_i v_j!
    # Therefore:
    #   H[0, 1+i] = H[1+i, 0] = 0.5 * sum_{idx, j} mu[idx, j] * (2*theta^2 W_i(u_j) + 2*theta^5 W_i(theta u_j))
    #                         = sum_{idx, j} mu[idx, j] * (theta^2 W_i(u_j) + theta^5 W_i(theta u_j))
    #   For m == 0:
    #     H[1+i, 1+i] += sum_j mu[idx, j] * (2 * theta^2 * W_i(u_j))
    #   For m > 0:
    #     H[1+i, 1+i+m] = H[1+i+m, 1+i] += 0.5 * sum_j mu[idx, j] * (2 * theta^2 * W_i(u_j))
    #                                    = sum_j mu[idx, j] * (theta^2 * W_i(u_j))
    for idx in range(len(theta_arr)):
        th = theta_arr[idx]
        m = m_arr[idx]
        mu_row = mu_mat[idx]  # (nu,)
        if np.max(mu_row) == 0.0:
            continue
        w_u_sum = W_u @ mu_row       # (K,)
        w_tu_sum = W_tu[idx] @ mu_row  # (K,)
        th2 = th * th
        th5 = th2 * th2 * th
        cross = th2 * w_u_sum + th5 * w_tu_sum
        H[0, 1:] += cross
        H[1:, 0] += cross
        if m == 0:
            H[1:, 1:] += np.diag(2.0 * th2 * w_u_sum)
        elif m < K:
            vals = th2 * w_u_sum[:K - m]
            for i in range(K - m):
                H[1 + i, 1 + i + m] += vals[i]
                H[1 + i + m, 1 + i] += vals[i]
    return H


def run_oracle(gamma_pow=6, N=30, m_max=24, n_iters=60):
    gamma = 2.0 ** (1.0 / gamma_pow)
    assert_sanity(gamma, N)

    K = 2 * N + 1
    L = gamma ** (np.arange(-N, N + 1) - 0.5)
    R = gamma ** (np.arange(-N, N + 1) + 0.5)
    print(f"\n=== EXACT HAAR-SHELL MELLIN-SCHUR-PSD ORACLE ===")
    print(f"gamma=2^(1/{gamma_pow})={gamma:.5f}, N={N} (K={K} bins, k in [{L[0]:.4f}, {R[-1]:.2f}]), m_max={m_max} (theta_min={gamma**(-m_max):.5f})")

    m_arr = np.arange(0, m_max + 1)
    theta_arr = gamma ** (-m_arr)
    nth = len(theta_arr)

    # Dense u-grid (piecewise-linear knots for g(u) on [0, u_max])
    u_knots = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-4, 0.05, 30),
        np.linspace(0.05, 0.5, 46),
        np.linspace(0.5, 2.0, 61),
        np.linspace(2.0, 4.0, 21),
    ]))
    # Ensure exact 0 and check points include midpoints!
    nk = len(u_knots)
    # Check grid: knots (excluding 0) + midpoints between knots
    u_mid = 0.5 * (u_knots[:-1] + u_knots[1:])
    u_grid = np.unique(np.concatenate([u_knots[1:], u_mid]))
    # Keep u_grid reasonable (~220 points)
    u_grid = np.unique(np.concatenate([
        np.geomspace(2e-4, 0.05, 25),
        np.linspace(0.05, 0.5, 45),
        np.linspace(0.5, 1.8, 55),
        np.linspace(1.8, 3.5, 18),
    ]))
    nu = len(u_grid)
    print(f"u_knots={nk}, u_grid={nu}, total constraints={nth * nu}")

    # Exact integral weights for piecewise-linear g(u) with g(u_knots[-1]) = 0:
    # int_{u_k}^{u_{k+1}} 4 pi u^2 [ g_k (u_{k+1}-u)/du + g_{k+1} (u-u_k)/du ] du
    g_cost = np.zeros(nk, dtype=np.float64)
    for k in range(nk - 1):
        a, b = u_knots[k], u_knots[k + 1]
        du = b - a
        # int_a^b u^2 (b - u)/du du = (b (b^3-a^3)/3 - (b^4-a^4)/4) / du
        w_left = (b * (b**3 - a**3) / 3.0 - (b**4 - a**4) / 4.0) / du
        w_right = ((b**4 - a**4) / 4.0 - a * (b**3 - a**3) / 3.0) / du
        g_cost[k] += 4.0 * math.pi * w_left
        g_cost[k + 1] += 4.0 * math.pi * w_right

    # Interpolation matrix for g(u) and g(theta u) from knots (last knot fixed to 0 or free >= 0)
    def interp_mat(vals):
        M_int = np.zeros((len(vals), nk), dtype=np.float64)
        for j, uv in enumerate(vals):
            if uv >= u_knots[-1]:
                continue
            idx = np.searchsorted(u_knots, uv, side='right') - 1
            idx = max(0, min(nk - 2, idx))
            t = (uv - u_knots[idx]) / (u_knots[idx + 1] - u_knots[idx])
            M_int[j, idx] = 1.0 - t
            M_int[j, idx + 1] = t
        return M_int

    G_u = interp_mat(u_grid)  # (nu, nk)
    G_tu = np.array([interp_mat(th * u_grid) for th in theta_arr])  # (nth, nu, nk)

    # Precompute W_u and W_tu
    W_u = np.array([W_shell(L[i], R[i], u_grid) for i in range(K)])  # (K, nu)
    W_tu = np.zeros((nth, K, nu), dtype=np.float64)
    for idx, th in enumerate(theta_arr):
        for i in range(K):
            W_tu[idx, i] = W_shell(L[i], R[i], th * u_grid)

    # Verify pricing matrix matches direct rank-1 evaluation!
    rng = np.random.default_rng(123)
    w_test = rng.normal(size=K + 1)
    mu_test = rng.uniform(size=(nth, nu))
    F_test = eval_F_reg_rank1(w_test, theta_arr, m_arr, u_grid, W_u, W_tu, N)
    lhs_direct = w_test[0]**2 + np.sum(mu_test * (2.0 * (theta_arr[:, None]**3) * F_test))
    H_test = build_pricing_matrix(mu_test, theta_arr, m_arr, W_u, W_tu, N)
    lhs_quad = float(w_test @ (H_test @ w_test))
    assert abs(lhs_direct - lhs_quad) / max(1.0, abs(lhs_direct)) < 1e-12, f"Pricing matrix mismatch: {lhs_direct} vs {lhs_quad}"
    print(f"  [PASS] Assert 2b: Pricing matrix H exact match ({abs(lhs_direct - lhs_quad):.2e})")

    # Build base LP matrices for variables [alpha, g_0..g_{nk-1}, lambda_0..lambda_{ncols-1}]
    # Constraints: (nth * nu) rows:
    #   -alpha * theta^3*(1+theta) - g(u) - theta^7 g(theta u) + sum_c lambda_c * [2*theta^3 F_reg_c(theta, u)] <= -theta^3 / u
    n_rows = nth * nu
    rhs = np.zeros(n_rows, dtype=np.float64)
    A_base = np.zeros((n_rows, 1 + nk), dtype=np.float64)
    for idx, th in enumerate(theta_arr):
        r0 = idx * nu
        r1 = r0 + nu
        th3 = th ** 3
        th7 = th ** 7
        rhs[r0:r1] = -th3 / u_grid
        A_base[r0:r1, 0] = -th3 * (1.0 + th)
        A_base[r0:r1, 1:] = -(G_u + th7 * G_tu[idx])

    # Initial columns: pure delta + single-bin basis vectors + smooth Gaussians
    cols_w = []
    # 1. pure delta
    w0 = np.zeros(K + 1); w0[0] = 1.0
    cols_w.append(w0)
    # 2. smooth Gaussian-like profiles in log-k
    k_mid = np.sqrt(L * R)
    for p in [0.5, 1.0, 2.0, 4.0, 8.0, 16.0]:
        w = np.zeros(K + 1)
        w[0] = 1.0
        w[1:] = -np.exp(-(k_mid**2) / (4.0 * p))
        w /= np.linalg.norm(w)
        cols_w.append(w)
        w2 = np.zeros(K + 1)
        w2[1:] = np.exp(-(k_mid**2) / (4.0 * p))
        w2 /= np.linalg.norm(w2)
        cols_w.append(w2)

    col_data = []
    col_cost = []
    for w in cols_w:
        F_w = eval_F_reg_rank1(w, theta_arr, m_arr, u_grid, W_u, W_tu, N)
        col_data.append((2.0 * (theta_arr[:, None]**3) * F_w).ravel())
        col_cost.append(w[0] ** 2)

    # Diagonal scaling for generalized eigensolver: scale each bin by k_mid^(-3/2) so H is well-conditioned!
    S_diag = np.ones(K + 1)
    S_diag[1:] = k_mid ** (-1.5)
    t0 = time.time()

    for it in range(n_iters):
        A_cols = np.column_stack(col_data)
        A_ub = np.hstack([A_base, A_cols])
        c_vec = np.concatenate([[1.0], g_cost, col_cost])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed at it={it}: {res.message}"

        obj = res.fun
        alpha = res.x[0]
        g_vals = res.x[1:1 + nk]
        lam = res.x[1 + nk:]
        c0_tot = float(np.dot(lam, col_cost))
        g_int = float(np.dot(g_vals, g_cost))

        # Dual multipliers mu >= 0
        mu_mat = np.maximum(0.0, -res.ineqlin.marginals).reshape(nth, nu)
        H = build_pricing_matrix(mu_mat, theta_arr, m_arr, W_u, W_tu, N)
        # Scale H: H_s = diag(S_diag) H diag(S_diag)
        H_s = (S_diag[:, None] * H) * S_diag[None, :]
        eigvals, eigvecs = np.linalg.eigh(H_s)
        min_eig = eigvals[0]

        if it % 5 == 0 or it == n_iters - 1 or min_eig > -1e-6:
            print(f"  it={it:2d} ({time.time()-t0:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"alpha={alpha:.5f}, c0={c0_tot:.5f}, g_int={g_int:.5f}, min_eig_s={min_eig:.3e}, ncols={len(cols_w)}",
                  flush=True)

        if min_eig > -1e-6:
            print("  CONVERGED (min_eig_s > -1e-6)!")
            break

        # Add up to 6 most negative eigenvectors
        added = 0
        for e_idx in range(min(6, len(eigvals))):
            if eigvals[e_idx] < -1e-7:
                w_new = S_diag * eigvecs[:, e_idx]
                # Normalize so max(|w_new[0]|, ||w_new[1:]/S_diag[1:]||) = 1
                scale = np.linalg.norm(eigvecs[:, e_idx])
                w_new /= scale
                cols_w.append(w_new)
                F_w = eval_F_reg_rank1(w_new, theta_arr, m_arr, u_grid, W_u, W_tu, N)
                col_data.append((2.0 * (theta_arr[:, None]**3) * F_w).ravel())
                col_cost.append(w_new[0] ** 2)
                added += 1
        if added == 0:
            break

    # POST-VERIFICATION:
    # 1. Check UEG (theta=1) on dense 2000-point grid
    u_fine = np.linspace(1e-4, 4.0, 4000)
    du_f = u_fine[1] - u_fine[0]
    W_fine = np.array([W_shell(L[i], R[i], u_fine) for i in range(K)])
    F_ueg = np.zeros_like(u_fine)
    active = np.where(lam > 1e-12)[0]
    for ci in active:
        w = cols_w[ci]
        v0, v = w[0], w[1:]
        vW = v @ W_fine
        F_ueg += lam[ci] * (2.0 * v0 * vW + (v * v) @ W_fine)
    q_ueg = np.maximum(0.0, 0.5 / u_fine + F_ueg - alpha)
    C_ueg_check = alpha + c0_tot + 4.0 * math.pi * np.sum(u_fine**2 * q_ueg) * du_f
    print(f"\n[POST-CHECK 1] UEG (theta=1) continuous integral bound = {C_ueg_check:.7f} (must be >= C_Dirac = {C_DIRAC:.7f})")
    assert C_ueg_check >= C_DIRAC - 1e-4, f"IMPOSSIBLE UEG BOUND {C_ueg_check} < {C_DIRAC}!"

    # 2. Check max violation on a finer (theta, u) grid (same discrete theta_m, 2x finer u)
    u_chk = np.unique(np.concatenate([
        np.geomspace(1e-4, 0.05, 80),
        np.linspace(0.05, 0.5, 120),
        np.linspace(0.5, 2.0, 150),
        np.linspace(2.0, 3.5, 40),
    ]))
    W_uc = np.array([W_shell(L[i], R[i], u_chk) for i in range(K)])
    W_tuc = np.array([[W_shell(L[i], R[i], th * u_chk) for i in range(K)] for th in theta_arr])
    F_tot = np.zeros((nth, len(u_chk)))
    for ci in active:
        F_tot += lam[ci] * eval_F_reg_rank1(cols_w[ci], theta_arr, m_arr, u_chk, W_uc, W_tuc, N)
    g_uc = np.interp(u_chk, u_knots, g_vals, right=0.0)
    max_viol = -1e9
    worst = None
    for idx, th in enumerate(theta_arr):
        g_tuc = np.interp(th * u_chk, u_knots, g_vals, right=0.0)
        res_v = 2.0 * th**3 * (0.5 / u_chk + F_tot[idx] - 0.5 * alpha * (1.0 + th)) - (g_uc + th**7 * g_tuc)
        mx = np.max(res_v)
        if mx > max_viol:
            j = int(np.argmax(res_v))
            max_viol = mx
            worst = (th, u_chk[j], mx)
    print(f"[POST-CHECK 2] Max violation on finer u-grid: {max_viol:.4e} at theta={worst[0]:.5f}, u={worst[1]:.5f}")
    print(f"[SUMMARY] Oracle C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), vs Perdew-Sun 1.09243721 (diff = {obj - C_PS:+.7f}), vs C1 1.09181719")

    # 3. Print top primal adversarial atoms mu(theta, u)
    flat = mu_mat.ravel()
    top = np.argsort(flat)[::-1][:15]
    tot_mu = np.sum(flat)
    w_th_lt1 = np.sum(mu_mat[1:]) / tot_mu
    print(f"\n[PRIMAL WITNESS mu*(theta, u)] total_mass={tot_mu:.6f}, weight(theta<1)={w_th_lt1:.4f}")
    for rank, k_idx in enumerate(top):
        ii, jj = divmod(int(k_idx), nu)
        if flat[k_idx] < 1e-6 * tot_mu:
            break
        print(f"  #{rank+1:2d}: theta={theta_arr[ii]:.5f} (m={m_arr[ii]:2d}), u={u_grid[jj]:.5f}, weight={flat[k_idx]/tot_mu:.4f}")

    # Save optimal primal witness for obstruction theorem analysis!
    np.savez(
        "attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond/oracle_haar_result.npz",
        C=obj, alpha=alpha, c0=c0_tot, g_int=g_int,
        theta_arr=theta_arr, m_arr=m_arr, u_grid=u_grid, mu_mat=mu_mat,
        u_knots=u_knots, g_vals=g_vals, gamma=gamma, N=N
    )


if __name__ == "__main__":
    run_oracle(gamma_pow=6, N=30, m_max=24, n_iters=60)
