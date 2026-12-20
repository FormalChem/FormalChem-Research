#!/usr/bin/env python3
"""
TEST PURE h(u) == 0 (NO LOCAL MAJORANT g(u) AT ALL!) WITH MELLIN-MODULATED SCHUR-PSD!
Wait: if h(u) == 0 identically, the ALL-DENSITY exchange inequality becomes PURELY POINTWISE:
    1/(2u) + F_reg(1, theta, u) <= (alpha/2) * (1 + theta)   for ALL theta in (0, 1], u > 0
with constant C = alpha + c_0!
We also compare with allowing h(u) ONLY on tiny [0, 0.05] vs full h(u), using a RICH Mellin modulation bank
{1, cos(w log theta) for w in [0.5, 1, 1.5, 2, 3, 4, 5, 7, 10], exp(-beta (log theta)^2) for beta in [0.2, 0.5, 1.5, 4]}.
"""
import math
import time
import numpy as np
from scipy.optimize import linprog

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.0918171858


def laguerre_half_fact(M, z):
    if M == 0: return np.ones_like(z, dtype=np.float64)
    if M == 1: return 1.5 - z
    L0 = np.ones_like(z, dtype=np.float64)
    L1 = 1.5 - z
    for k in range(1, M):
        L2 = (2.0 * k + 1.5 - z) * L1 - k * (k + 0.5) * L0
        L0, L1 = L1, L2
    return L1


def hermite_kernel_elem(p, m1, q, m2, theta, u):
    qt2 = q * theta * theta
    s = (p * qt2) / (p + qt2)
    pref = (1.0 / theta) * ((s / p) ** m1) * ((s / qt2) ** m2) * ((s / math.pi) ** 1.5)
    z = s * u * u
    return pref * np.exp(-z) * laguerre_half_fact(m1 + m2, z)


def hermite_delta_cross(p, m, theta, u):
    pref = (p / math.pi) ** 1.5
    z1 = p * u * u
    z2 = p * (theta * u) ** 2
    return pref * (np.exp(-z1) * laguerre_half_fact(m, z1) / theta + np.exp(-z2) * laguerre_half_fact(m, z2) * (theta * theta))


def yukawa_kernel_elem_u(a, b, theta, u):
    bt = b * theta
    u = np.asarray(u, dtype=np.float64)
    if abs(a - bt) < 1e-8 * max(a, bt):
        return (1.0 / theta) * (a ** 3 / (8.0 * math.pi)) * u * np.exp(-a * u)
    lo, hi = (a, bt) if a < bt else (bt, a)
    num = np.exp(-lo * u) * (-np.expm1(-(hi - lo) * u))
    return (1.0 / theta) * (a * a * bt * bt) / (4.0 * math.pi * (hi + lo) * (hi - lo)) * num


def yukawa_delta_cross_u(a, theta, u):
    u = np.asarray(u, dtype=np.float64)
    return (a * a / (4.0 * math.pi)) * (np.exp(-a * u) / theta + theta * np.exp(-a * theta * u))


def main():
    t0 = time.time()
    theta_grid = np.unique(np.concatenate([
        np.array([0.01, 0.03, 0.06, 0.1, 0.15, 0.22]),
        np.linspace(0.28, 0.96, 25),
        np.array([0.985, 1.0]),
    ]))
    u_grid = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-5, 0.02, 18),
        np.linspace(0.02, 0.35, 30),
        np.linspace(0.35, 1.8, 42),
        np.linspace(1.8, 3.5, 10),
    ]))
    nth, nu = len(theta_grid), len(u_grid)
    n_rows = nth * nu

    mod_list = [
        ("base",   np.ones(nth)),
        ("cos0.7", np.cos(0.7 * np.log(theta_grid))),
        ("cos1.4", np.cos(1.4 * np.log(theta_grid))),
        ("cos2.2", np.cos(2.2 * np.log(theta_grid))),
        ("cos3.2", np.cos(3.2 * np.log(theta_grid))),
        ("cos4.5", np.cos(4.5 * np.log(theta_grid))),
        ("cos6.5", np.cos(6.5 * np.log(theta_grid))),
        ("cos9.0", np.cos(9.0 * np.log(theta_grid))),
        ("gau0.2", np.exp(-0.2 * (np.log(theta_grid) ** 2))),
        ("gau0.6", np.exp(-0.6 * (np.log(theta_grid) ** 2))),
        ("gau1.8", np.exp(-1.8 * (np.log(theta_grid) ** 2))),
        ("gau5.0", np.exp(-5.0 * (np.log(theta_grid) ** 2))),
    ]
    nM = len(mod_list)

    # Pure h == 0 constraint (divided by 2*theta^3 so EVERY theta has EQUAL O(1) scaling!!):
    #   u * F_reg(1, theta, u) - 0.5 * alpha * (1 + theta) * u <= -0.5!
    # WHOA! Dividing by 2*theta^3 makes ALL rows O(1) and well-conditioned!!
    p_even = np.geomspace(0.05, 800.0, 18)
    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2)]
    nE = len(even_pairs)
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])

    a_yuk = np.geomspace(0.15, 2000.0, 36)
    nY = len(a_yuk)
    normY = np.array([math.sqrt(a**3 / (8.0 * math.pi)) for a in a_yuk])

    print(f"=== PURE h(u) == 0 MELLIN-MODULATED SCHUR-PSD (NO MAJORANT g AT ALL!) ===")
    print(f"Grid: nth={nth} x nu={nu} = {n_rows}, modulations={nM}, E={nE+1}, Y={nY+1}")

    rhs = np.full(n_rows, -0.5)
    A_base = np.zeros((n_rows, 1))
    for i, th in enumerate(theta_grid):
        A_base[i * nu : (i + 1) * nu, 0] = -0.5 * (1.0 + th) * u_grid

    TE = np.zeros((nE + 1, nE + 1, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        for a_i, (p, m) in enumerate(even_pairs):
            v = hermite_delta_cross(p, m, th, u_grid) * u_grid / normE[a_i]
            TE[0, 1 + a_i, i] = 0.5 * v; TE[1 + a_i, 0, i] = 0.5 * v
        for a_i, (p, m1) in enumerate(even_pairs):
            for b_i, (q, m2) in enumerate(even_pairs):
                TE[1 + a_i, 1 + b_i, i] = hermite_kernel_elem(p, m1, q, m2, th, u_grid) * u_grid / (normE[a_i] * normE[b_i])
    TE = 0.5 * (TE + TE.transpose(1, 0, 2, 3))

    TY = np.zeros((nY + 1, nY + 1, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        for a_i, a in enumerate(a_yuk):
            v = yukawa_delta_cross_u(a, th, u_grid) / normY[a_i]
            TY[0, 1 + a_i, i] = 0.5 * v; TY[1 + a_i, 0, i] = 0.5 * v
        for a_i, a in enumerate(a_yuk):
            for b_i, b in enumerate(a_yuk):
                TY[1 + a_i, 1 + b_i, i] = yukawa_kernel_elem_u(a, b, th, u_grid) / (normY[a_i] * normY[b_i])
    TY = 0.5 * (TY + TY.transpose(1, 0, 2, 3))
    print(f"Precomp done in {time.time()-t0:.1f}s!", flush=True)

    cols, costs, meta = [], [], []
    def add_col(blk, midx, w):
        mvec = mod_list[midx][1]
        v2d = np.einsum('i,ijtu,j->tu', w, TE if blk == 'E' else TY, w)
        cols.append((v2d * mvec[:, None]).ravel())
        costs.append(float(w[0] ** 2))
        meta.append((blk, midx, w.copy()))

    # Seed with feasible Yukawa-delta column (guarantees feasibility at u=0!)
    for i in range(0, nY, 3):
        w = np.zeros(nY + 1); w[0] = 1.0; w[1 + i] = -1.0; add_col('Y', 0, w)
    for i in range(0, nE, 6):
        w = np.zeros(nE + 1); w[0] = 0.4; w[1 + i] = -0.8; add_col('E', 0, w)

    t1 = time.time()
    for it in range(150):
        A_ub = np.hstack([A_base, np.column_stack(cols)])
        c_vec = np.concatenate([[1.0], costs])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed at it={it}: {res.message}"
        obj = res.fun
        alpha = res.x[0]
        lam = res.x[1:]
        c0_tot = float(np.dot(lam, costs))

        mu2d = np.maximum(0.0, -res.ineqlin.marginals).reshape(nth, nu)
        candidates = []
        min_rc = 0.0
        best_mod = ""
        for midx, (mname, mvec) in enumerate(mod_list):
            mu_m = mu2d * mvec[:, None]
            HE = np.tensordot(TE, mu_m, axes=([2, 3], [0, 1])); HE[0, 0] += 1.0
            HY = np.tensordot(TY, mu_m, axes=([2, 3], [0, 1])); HY[0, 0] += 1.0
            eE, vE = np.linalg.eigh(HE)
            if eE[0] < min_rc:
                min_rc = eE[0]; best_mod = f"E:{mname}"
            if eE[0] < -1e-6:
                candidates.append((eE[0], 'E', midx, vE[:, 0]))
            eY, vY = np.linalg.eigh(HY)
            if eY[0] < min_rc:
                min_rc = eY[0]; best_mod = f"Y:{mname}"
            if eY[0] < -1e-6:
                candidates.append((eY[0], 'Y', midx, vY[:, 0]))

        if it % 5 == 0 or it == 149 or min_rc > -3e-6 or obj < C_PS:
            flag = " *** BELOW PERDEW-SUN 1.174!! ***" if obj < C_PS else ""
            print(f"  it={it:3d} ({time.time()-t1:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"alpha={alpha:.5f}, c0={c0_tot:.5f}, min_rc={min_rc:.2e} ({best_mod}), ncols={len(cols)}{flag}", flush=True)

        if min_rc > -3e-6 or it == 149:
            break

        candidates.sort(key=lambda x: x[0])
        for rc_v, blk, midx, wv in candidates[:6]:
            add_col(blk, midx, wv)

    print(f"\n[PURE h==0 SUMMARY] C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), diff vs PS = {obj - C_PS:+.7f}, diff vs C1 = {obj - C1_SHARP:+.7f}")
    # Check active modulations
    for midx, (mname, _) in enumerate(mod_list):
        c0_m = sum(lam[k] * costs[k] for k in range(len(lam)) if meta[k][1] == midx)
        if c0_m > 1e-6:
            print(f"  {mname:8s}: c0={c0_m:.6f}")


if __name__ == "__main__":
    main()
