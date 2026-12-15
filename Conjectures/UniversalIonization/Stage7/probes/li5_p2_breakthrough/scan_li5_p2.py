"""Step 2 (preconditioned!): Test theta=0 first, then optimize Li5 directly against P1+P2(optK)."""
import json
import math
import os
import time
import warnings
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import linprog, minimize, minimize_scalar, OptimizeWarning

PROBE1 = Path(__file__).resolve().parent.parent / "he_li_dianion"
import sys
sys.path.insert(0, str(PROBE1))
import search as p1_search

Z = 3
N = 5
II, JJ = np.triu_indices(N, 1)
KNOTS = np.array([0, .12, .27, .43, .62, .85, 1.12, 1.45, 1.85, 2.35,
                  3, 4, 5.5, 8, 12, 20, 40, 80, 160], dtype=float)
M_GRID = 65
T_GRID = -np.cos(np.linspace(0, math.pi, M_GRID))
T2_GRID = 3.0 * T_GRID * T_GRID - 1.0


def hats(r):
    right = np.clip(np.searchsorted(KNOTS, r, side="right"), 1, len(KNOTS) - 1)
    left = right - 1
    frac = np.clip((r - KNOTS[left]) / (KNOTS[right] - KNOTS[left]), 0.0, 1.0)
    res = np.zeros((len(r), len(KNOTS)))
    res[np.arange(len(r)), left] = 1.0 - frac
    res[np.arange(len(r)), right] = frac
    return res


def radial_eval(beta, field, theta, n=700, rmax=800):
    edges = 0.35 * np.sinh(np.linspace(0, np.arcsinh(rmax / 0.35), n + 2))
    dr = np.diff(edges)
    r = edges[1:-1]
    mid = 0.5 * (edges[1:] + edges[:-1])
    mass = 0.5 * (dr[:-1] + dr[1:])
    H_mat = hats(r)
    kinetic = (mid * mid + beta) / dr
    off = -0.5 * kinetic[1:-1] / np.sqrt(mass[1:] * mass[:-1])
    diag = 0.5 * (kinetic[1:] + kinetic[:-1]) / mass - 0.5 - Z * beta / r + H_mat @ field
    levels = []
    for ell, count in [(0, 3), (1, 1)]:
        ang = (1.0 - theta) * ell * (ell + 1) / 2.0
        vals, vecs = eigh_tridiagonal(diag + ang * (1.0 + beta / (r * r)),
                                      off, select="i", select_range=(0, count - 1),
                                      lapack_driver="stebz")
        for k, (e, y) in enumerate(zip(vals, vecs.T)):
            rho = y * y
            levels.append((float(e), rho @ H_mat, ell, k))
    occupied = sorted([lv for lv in levels for _ in range(2 * (2 * lv[2] + 1))],
                      key=lambda item: item[0])[:N]
    return sum(item[0] for item in occupied), np.sum([item[1] for item in occupied], axis=0), [(ell, k, e) for e, _, ell, k in levels]


def exact_pair_min(ri, rj, beta, lin_coef, quad_coef):
    A = ri * ri + rj * rj
    num = A + beta
    p2 = 2.0 * ri * rj
    ds = np.sqrt(np.maximum(1e-30, A - p2 * T_GRID))
    vals = num / ds + lin_coef * T_GRID - quad_coef * T2_GRID
    best = min(float(vals[0]), float(vals[-1]))

    def f(t):
        d = math.sqrt(max(1e-30, A - p2 * t))
        return num / d + lin_coef * t - quad_coef * (3.0 * t * t - 1.0)

    for idx in range(1, len(T_GRID) - 1):
        if vals[idx] <= vals[idx - 1] and vals[idx] <= vals[idx + 1]:
            res = minimize_scalar(f, bounds=(T_GRID[idx - 1], T_GRID[idx + 1]),
                                  method="bounded", options={"xatol": 1e-11})
            if res.fun < best:
                best = float(res.fun)
    for lo, hi in [(-1.0, T_GRID[1]), (T_GRID[-2], 1.0)]:
        res = minimize_scalar(f, bounds=(lo, hi), method="bounded", options={"xatol": 1e-11})
        if res.fun < best:
            best = float(res.fun)
    return best


def p12_angular_bound_and_grad(r, beta, theta, rank=5, x_init=None, exact=False):
    """Preconditioned P1+P2 (+ opt-K Barta when theta>0) lower bound + Danskin grad_r."""
    r = np.asarray(r, dtype=float)
    a, b = r[II], r[JJ]
    A_r = a * a + b * b
    numer = A_r + beta
    p2_r = 2.0 * a * b
    d_grid = np.sqrt(np.maximum(1e-24, A_r[:, None] - p2_r[:, None] * T_GRID[None, :]))
    f_grid = numer[:, None] / d_grid
    nr = rank * N
    # Scale-adapt softmin temperature tau to typical pair energy!
    scale_e = max(1.0, float(np.median(numer / np.sqrt(A_r))))

    if theta == 0.0:
        def obj(x, tau):
            U = x[:nr].reshape(rank, N)
            V = x[nr:2 * nr].reshape(rank, N)
            A_mat = U.T @ U; B_mat = V.T @ V
            const = -np.trace(A_mat) - np.trace(B_mat)
            phi = f_grid - 2.0 * A_mat[II, JJ][:, None] * T_GRID[None, :] - B_mat[II, JJ][:, None] * T2_GRID[None, :]
            m = np.min(phi, axis=1, keepdims=True)
            ex = np.exp(-tau * (phi - m))
            Z_ex = np.sum(ex, axis=1, keepdims=True)
            val = const + float(np.sum(m[:, 0] - np.log(Z_ex[:, 0]) / tau))
            p = ex / Z_ex
            et = p @ T_GRID; et2 = p @ T2_GRID
            G_A = -np.eye(N); G_A[II, JJ] = G_A[JJ, II] = -et
            G_B = -np.eye(N); G_B[II, JJ] = G_B[JJ, II] = -0.5 * et2
            return -val, -np.concatenate([(2.0 * U @ G_A).ravel(), (2.0 * V @ G_B).ravel()])

        if x_init is None:
            U0 = 0.4 * np.eye(rank, N)
            V0 = 0.3 * np.eye(rank, N)
            x = np.concatenate([U0.ravel(), V0.ravel()])
            taus = (10.0 / scale_e, 120.0 / scale_e, 1000.0 / scale_e) if exact else (15.0 / scale_e, 180.0 / scale_e)
        else:
            x = x_init.copy()
            taus = (180.0 / scale_e, 1000.0 / scale_e) if exact else (180.0 / scale_e,)
        for tau in taus:
            sol = minimize(obj, x, args=(tau,), jac=True, method="L-BFGS-B",
                           options={"maxiter": 160 if exact else 70, "ftol": 1e-11, "gtol": 1e-6})
            x = sol.x
        U = x[:nr].reshape(rank, N); V = x[nr:2 * nr].reshape(rank, N)
        A_mat = U.T @ U; B_mat = V.T @ V
        const = -float(np.trace(A_mat) + np.trace(B_mat))
        phi = f_grid - 2.0 * A_mat[II, JJ][:, None] * T_GRID[None, :] - B_mat[II, JJ][:, None] * T2_GRID[None, :]
        m = np.min(phi, axis=1, keepdims=True)
        ex = np.exp(-(180.0 / scale_e) * (phi - m))
        p = ex / np.sum(ex, axis=1, keepdims=True)
        inv_d = 1.0 / d_grid; inv_d3 = inv_d ** 3
        df_da = np.sum(p * (2.0 * a[:, None] * inv_d - numer[:, None] * (a[:, None] - b[:, None] * T_GRID[None, :]) * inv_d3), axis=1)
        df_db = np.sum(p * (2.0 * b[:, None] * inv_d - numer[:, None] * (b[:, None] - a[:, None] * T_GRID[None, :]) * inv_d3), axis=1)
        grad_r = np.zeros(N); np.add.at(grad_r, II, df_da); np.add.at(grad_r, JJ, df_db)
        if exact:
            psum = sum(exact_pair_min(float(r[i]), float(r[j]), beta, float(-2.0 * A_mat[i, j]), float(B_mat[i, j]))
                       for i, j in zip(II, JJ))
            return const + psum, grad_r, x
        return const + float(np.sum(m[:, 0])), grad_r, x

    # theta > 0: PRECONDITIONED variables s_tilde = sqrt(c)*s, k_tilde = sqrt(c_i + c_j)*k!
    c = 0.5 * theta * (1.0 + beta / (r * r))
    dc_dr = -theta * beta / (r ** 3)
    sc_s = np.sqrt(c)                 # shape (N,)
    sc_k = np.sqrt(c[II] + c[JJ])     # shape (10,)

    # Safe initial k_tilde from heuristic rate (clipped!)
    H = 1.0 + 1.0 / (a * a) + 1.0 / (b * b)
    rate = (A_r + beta) * a * b / (2.0 * theta * (A_r ** 1.5) * H)
    k0 = np.minimum(rate, 4.0)
    kt0 = np.clip(k0 * sc_k, 0.0, 2.5)

    def obj(x, tau):
        U = x[:nr].reshape(rank, N)
        V = x[nr:2 * nr].reshape(rank, N)
        st = x[2 * nr:2 * nr + N]
        kt = x[2 * nr + N:2 * nr + N + 10]
        s_vec = st / sc_s
        k_vec = kt / sc_k
        K = np.zeros((N, N)); K[II, JJ] = K[JJ, II] = k_vec
        A_mat = U.T @ U; B_mat = V.T @ V
        KcK = K.T @ (c[:, None] * K)
        cs = c * (1.0 - s_vec)
        gamma = -2.0 * (cs[II] + cs[JJ]) * k_vec - 2.0 * KcK[II, JJ]
        # Note: sum_i c_i sum_j K_ij^2 = sum_{i<j} (c_i+c_j) K_ij^2 = sum(kt^2), and c @ s^2 = sum(st^2)!
        const = -float(np.sum(kt * kt)) - float(np.sum(st * st)) - np.trace(A_mat) - np.trace(B_mat)
        lin = gamma - 2.0 * A_mat[II, JJ]
        phi = f_grid + lin[:, None] * T_GRID[None, :] - B_mat[II, JJ][:, None] * T2_GRID[None, :]
        m = np.min(phi, axis=1, keepdims=True)
        ex = np.exp(-tau * (phi - m))
        Z_ex = np.sum(ex, axis=1, keepdims=True)
        val = const + float(np.sum(m[:, 0] - np.log(Z_ex[:, 0]) / tau))
        p = ex / Z_ex
        et = p @ T_GRID; et2 = p @ T2_GRID

        G_A = -np.eye(N); G_A[II, JJ] = G_A[JJ, II] = -et
        G_B = -np.eye(N); G_B[II, JJ] = G_B[JJ, II] = -0.5 * et2
        grad_s = -2.0 * c * s_vec
        np.add.at(grad_s, II, 2.0 * c[II] * k_vec * et)
        np.add.at(grad_s, JJ, 2.0 * c[JJ] * k_vec * et)
        grad_st = grad_s / sc_s

        E_mat = np.zeros((N, N)); E_mat[II, JJ] = E_mat[JJ, II] = et
        CK = c[:, None] * K
        grad_K_mat = -2.0 * (CK @ E_mat + E_mat @ CK)
        grad_k = -2.0 * (c[II] + c[JJ]) * k_vec - 2.0 * (cs[II] + cs[JJ]) * et + grad_K_mat[II, JJ]
        grad_kt = grad_k / sc_k
        return -val, -np.concatenate([(2.0 * U @ G_A).ravel(), (2.0 * V @ G_B).ravel(), grad_st, grad_kt])

    if x_init is None:
        U0 = 0.3 * np.eye(rank, N)
        V0 = 0.3 * np.eye(rank, N)
        x = np.concatenate([U0.ravel(), V0.ravel(), np.zeros(N), kt0])
        taus = (8.0 / scale_e, 80.0 / scale_e, 800.0 / scale_e) if exact else (12.0 / scale_e, 160.0 / scale_e)
    else:
        x = x_init.copy()
        taus = (140.0 / scale_e, 700.0 / scale_e) if exact else (140.0 / scale_e,)
    for tau in taus:
        sol = minimize(obj, x, args=(tau,), jac=True, method="L-BFGS-B",
                       options={"maxiter": 200 if exact else 80, "ftol": 1e-11, "gtol": 1e-6})
        x = sol.x

    U = x[:nr].reshape(rank, N); V = x[nr:2 * nr].reshape(rank, N)
    st = x[2 * nr:2 * nr + N]; kt = x[2 * nr + N:2 * nr + N + 10]
    s_vec = st / sc_s; k_vec = kt / sc_k
    K = np.zeros((N, N)); K[II, JJ] = K[JJ, II] = k_vec
    A_mat = U.T @ U; B_mat = V.T @ V
    KcK = K.T @ (c[:, None] * K)
    cs = c * (1.0 - s_vec)
    gamma = -2.0 * (cs[II] + cs[JJ]) * k_vec - 2.0 * KcK[II, JJ]
    const = -float(np.sum(kt * kt)) - float(np.sum(st * st)) - float(np.trace(A_mat) + np.trace(B_mat))
    lin = gamma - 2.0 * A_mat[II, JJ]
    phi = f_grid + lin[:, None] * T_GRID[None, :] - B_mat[II, JJ][:, None] * T2_GRID[None, :]

    m = np.min(phi, axis=1, keepdims=True)
    ex = np.exp(-(140.0 / scale_e) * (phi - m))
    p = ex / np.sum(ex, axis=1, keepdims=True)
    et = p @ T_GRID
    inv_d = 1.0 / d_grid; inv_d3 = inv_d ** 3
    df_da = np.sum(p * (2.0 * a[:, None] * inv_d - numer[:, None] * (a[:, None] - b[:, None] * T_GRID[None, :]) * inv_d3), axis=1)
    df_db = np.sum(p * (2.0 * b[:, None] * inv_d - numer[:, None] * (b[:, None] - a[:, None] * T_GRID[None, :]) * inv_d3), axis=1)
    grad_r = np.zeros(N); np.add.at(grad_r, II, df_da); np.add.at(grad_r, JJ, df_db)
    E_mat = np.zeros((N, N)); E_mat[II, JJ] = E_mat[JJ, II] = et
    dval_dc = -(np.sum(K * K, axis=1) + s_vec * s_vec) - 2.0 * (1.0 - s_vec) * np.sum(K * E_mat, axis=1) - np.sum((K @ E_mat) * K, axis=1)
    grad_r += dval_dc * dc_dr

    if exact:
        psum = sum(exact_pair_min(float(r[i]), float(r[j]), beta, float(lin[idx]), float(B_mat[i, j]))
                   for idx, (i, j) in enumerate(zip(II, JJ)))
        return const + psum, grad_r, x
    return const + float(np.sum(m[:, 0])), grad_r, x


def moment_sharp(q, bs, ds):
    return np.maximum(q - bs, 0.0) ** 2 - (q >= bs).astype(float) / (2.0 * ds)


def run_one(cfg):
    beta, theta, upper, bs, rounds, field_hi = cfg
    t0 = time.monotonic()
    gap_rows = [p1_search.outward_gap(Z, N, upper, j + 1, b) for j, b in enumerate(bs)]
    bs_arr = np.array([float(Fraction(row["b"])) for row in gap_rows])
    ds_arr = np.array([float(Fraction(row["d"])) for row in gap_rows])
    order = len(bs)

    rng = np.random.default_rng(42)
    r_list = []
    for s in [0.12, 0.27, 0.43, 0.62, 0.76, 0.85, 1.0, 1.25, 1.6, 2.05, 3.0, 5.5, 12.0, 20.0, 40.0, 80.0, 160.0, 400.0]:
        r_list.append(np.full(5, s))
        if s > 0.6:
            r_list.append(np.array([0.4, 0.6, s, s, s]))
            r_list.append(np.array([0.76, 2.05, s, s, s]))
            r_list.append(np.array([0.5, 1.2, 1.2, s, s]))
    for a in [0.25, 0.5, 0.76, 1.0, 1.8]:
        for b in [0.85, 1.3, 2.05, 4.5, 20.0, 80.0, 160.0]:
            if b > a:
                for k_in in (1, 2, 3, 4):
                    r_list.append(np.array([a] * k_in + [b] * (5 - k_in)))
    for _ in range(50):
        r_list.append(np.sort(np.exp(rng.uniform(-2.2, 5.2, 5))))
    r_list.extend([
        np.array([0.779, 0.779, 0.779, 0.779, 0.991]),
        np.array([0.27, 0.994, 0.994, 0.994, 1.652]),
        np.array([0.7501, 0.7501, 0.7501, 0.7501, 0.7501]),
        np.array([0.7501, 2.0001, 2.0001, 2.0001, 2.0001]),
        np.array([4.44, 4.44, 150.7, 150.9, 150.9]),
    ])

    n_k = len(KNOTS)
    width = n_k + order
    geo_base, geo_feat, geo_r = [], [], []

    def add_point(r, exact=False):
        r_s = np.sort(np.clip(r, 1e-3, 4000.0))
        ang, _, _ = p12_angular_bound_and_grad(r_s, beta, theta, rank=5, exact=exact)
        base = ang - Z * float(np.sum(r_s))
        h = hats(r_s).sum(axis=0)
        mom = moment_sharp(r_s[:order], bs_arr, ds_arr)
        feat = np.r_[-h, mom]
        geo_base.append(base); geo_feat.append(feat); geo_r.append(r_s)
        return base, feat

    for r in r_list:
        add_point(r, exact=False)

    slope_A, slope_B = [], []
    for k, dist in enumerate(np.diff(KNOTS)):
        row = np.zeros(width + 2)
        row[k], row[k + 1] = -1.0, 1.0
        slope_A.extend([row, -row])
        cap = dist * (12.0 if KNOTS[k] < 4.0 else 3.0)
        slope_B.extend([cap, cap])
    slope_A = np.array(slope_A); slope_B = np.array(slope_B)
    rad_cuts = []
    v = np.r_[np.zeros(n_k), np.full(order, 0.4)]

    def solve_lp():
        G = np.array(geo_feat); m = len(G)
        ga = np.column_stack((-G, np.zeros(m), np.ones(m)))
        R = np.array([c[1] for c in rad_cuts])
        ra = np.column_stack((-R, np.zeros((len(R), order)), np.ones(len(R)), np.zeros(len(R))))
        rhs = np.r_[geo_base, [c[0] for c in rad_cuts], slope_B]
        obj = np.r_[np.zeros(width), -1.0, -1.0]
        bounds = [(0.0, 0.0)] + [(-100.0, field_hi)] * (n_k - 1) + [(0.0, 15.0)] * order + [(None, None), (None, None)]
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", OptimizeWarning)
            opt = linprog(obj, A_ub=np.vstack((ga, ra, slope_A)), b_ub=rhs,
                          bounds=bounds, method="highs", options={"threads": 1})
        if not opt.success:
            raise RuntimeError(opt.message)
        return float(-opt.fun - beta * upper), opt.x[:width]

    for it in range(rounds):
        for _ in range(18):
            e, g_rad, _ = radial_eval(beta, v[:n_k], theta)
            rad_cuts.append((e - float(g_rad @ v[:n_k]), g_rad))
            margin_lp, cand = solve_lp()
            chg = float(np.max(np.abs(cand - v)))
            v = cand
            if chg < 5e-5:
                break

        field = v[:n_k]; lam = v[n_k:]
        vals = np.array(geo_base) + np.array(geo_feat) @ v
        order_idx = np.argsort(vals)
        starts = []
        for idx in order_idx:
            rl = np.log(geo_r[idx])
            if all(np.max(np.abs(rl - old)) > 0.12 for old in starts):
                starts.append(rl)
            if len(starts) >= 8:
                break
        for _ in range(4):
            starts.append(np.sort(rng.uniform(-2.0, 5.2, 5)))

        for st in starts:
            cache = [None]
            def fg(logr):
                r_raw = np.exp(np.clip(logr, -6.0, 6.2))
                perm = np.argsort(r_raw)
                r_s = r_raw[perm]
                ang, grad_r, x_opt = p12_angular_bound_and_grad(r_s, beta, theta, rank=5, x_init=cache[0], exact=False)
                cache[0] = x_opt
                scr = np.interp(r_s, KNOTS, field)
                right = np.clip(np.searchsorted(KNOTS, r_s, side="right"), 1, len(KNOTS) - 1)
                left = right - 1
                slope = (field[right] - field[left]) / (KNOTS[right] - KNOTS[left])
                slope[r_s >= KNOTS[-1]] = 0.0
                ramp = 0.025
                q = r_s[:order]
                mom = np.maximum(q - bs_arr, 0.0) ** 2 - np.clip((q - bs_arr + ramp) / ramp, 0.0, 1.0) / (2.0 * ds_arr)
                dmom = 2.0 * np.maximum(q - bs_arr, 0.0) - ((bs_arr - ramp < q) & (q < bs_arr)).astype(float) / (2.0 * ds_arr * ramp)
                val = ang - Z * float(np.sum(r_s)) - float(np.sum(scr)) + float(mom @ lam)
                gr = grad_r - Z - slope
                gr[:order] += dmom * lam
                g_logr = np.zeros(N); g_logr[perm] = r_s * gr
                return val, g_logr

            sol = minimize(fg, st, jac=True, method="L-BFGS-B",
                           bounds=[(-6.0, 6.2)] * 5,
                           options={"maxiter": 25, "ftol": 1e-7, "gtol": 1e-4})
            r_cand = np.sort(np.exp(np.clip(sol.x, -6.0, 6.2)))
            add_point(r_cand, exact=False)
            r_bump = r_cand.copy()
            for m in range(order):
                if bs_arr[m] - 0.04 < r_bump[m] < bs_arr[m]:
                    r_bump[m] = bs_arr[m] + 1e-5
            if not np.allclose(r_bump, r_cand):
                add_point(r_bump, exact=False)

    e_fin, _, levels = radial_eval(beta, v[:n_k], theta, n=1800, rmax=2000)
    vals = np.array(geo_base) + np.array(geo_feat) @ v
    top = np.argsort(vals)[:15]
    exact_min = 1e30
    worst_r = None
    for idx in top:
        r_s = geo_r[idx]
        ang, _, _ = p12_angular_bound_and_grad(r_s, beta, theta, rank=5, exact=True)
        tot = ang - Z * float(np.sum(r_s)) - float(np.sum(np.interp(r_s, KNOTS, v[:n_k]))) + float(moment_sharp(r_s[:order], bs_arr, ds_arr) @ v[n_k:])
        if tot < exact_min:
            exact_min = tot
            worst_r = r_s
    margin = e_fin + exact_min - beta * upper
    dt = time.monotonic() - t0
    msg = (f"beta={beta:.2f} theta={theta:.2f} U={upper:.5f} fhi={field_hi:4.1f} => "
           f"margin={margin:+.5f} (rad={e_fin:.4f}, geo={exact_min:.4f}, -bU={-beta*upper:.4f}) "
           f"worst_r={np.round(worst_r,3)} [{dt:.1f}s]")
    print(msg, flush=True)
    return dict(
        beta=beta, theta=theta, U=upper, field_hi=field_hi, bs=list(bs), ds=ds_arr.tolist(),
        margin=margin, spectral_sum=e_fin, geo_min=exact_min,
        levels=levels, field=v[:n_k].tolist(), lam=v[n_k:].tolist(),
        worst_r=worst_r.tolist(), seconds=dt, gaps=gap_rows,
    )


def main():
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    t0 = time.monotonic()
    configs = [
        # (beta, theta, U, bs, rounds, field_hi)
        (1.8, 0.0, -7.50000, (1.2, 2.0), 5, 50.0),
        (2.5, 0.47, -7.49702, (0.75, 2.0), 8, 25.0),
        (2.5, 0.47, -7.49702, (0.75, 2.0), 8, 0.0),
        (2.5, 0.47, -7.47800, (0.75, 2.0), 8, 25.0),
        (2.5, 0.55, -7.49702, (0.75, 2.0), 8, 25.0),
        (2.5, 0.55, -7.49702, (0.75, 2.0), 8, 0.0),
        (2.5, 0.55, -7.47800, (0.75, 2.0), 8, 25.0),
        (2.8, 0.55, -7.49702, (0.75, 2.0), 8, 25.0),
        (2.8, 0.55, -7.49702, (0.75, 2.0), 8, 0.0),
        (2.5, 0.65, -7.49702, (0.75, 2.0), 8, 25.0),
        (2.8, 0.65, -7.49702, (0.75, 2.0), 8, 0.0),
        (2.8, 0.65, -7.47800, (0.75, 2.0), 8, 25.0),
    ]
    with ProcessPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(run_one, configs))

    out = Path(__file__).parent / "scan_li5_p2_results.json"
    out.write_text(json.dumps(results, indent=2) + "\n")
    print(f"\nAll {len(results)} configs done in {time.monotonic() - t0:.1f}s. Saved to {out}")


if __name__ == "__main__":
    main()
