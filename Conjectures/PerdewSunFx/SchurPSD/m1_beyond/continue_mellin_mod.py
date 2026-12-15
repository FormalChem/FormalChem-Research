#!/usr/bin/env python3
"""
SURGICAL 60-SECOND WARM-START CONTINUATION FROM task-427 (C = 1.0936059, F_x = 1.1752559)!
Starts at it=0 directly from task-427's exact converged PSD matrices ME_by_m, MY_by_m,
expands modulation bank to 12 smooth modulations (including low-beta gau0.10, gau0.20 and cos0.5..9.0),
runs on the FULL 3,193-point grid of task-427 (ZERO relaxation cheating!) for 120 more iterations
to see whether Mellin-Modulated Schur-PSD breaks 1.09243721 or hard-walls at ~1.0934!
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
    d = np.load("attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond/mellin_mod_converged.npz")
    theta_grid = d["theta_grid"]
    u_grid = d["u_grid"]
    u_knots = d["u_knots"]
    p_even = d["p_even"]
    a_yuk = d["a_yuk"]
    old_mods = [str(x) for x in d["mod_names"]]
    ME_old = d["ME_by_m"]
    MY_old = d["MY_by_m"]

    nth, nu, nk = len(theta_grid), len(u_grid), len(u_knots)
    n_rows = nth * nu

    # Expanded modulation bank (superset of old_mods!)
    mod_names = [
        "base", "cos0.5", "cos1.0", "cos1.5", "cos2.0", "cos2.8", "cos3.5", "cos4.8", "cos6.0", "cos9.0",
        "gau0.1", "gau0.3", "gau1.0", "gau3.0"
    ]
    def eval_m(name):
        if name == "base": return np.ones(nth)
        if name.startswith("cos"): return np.cos(float(name[3:]) * np.log(theta_grid))
        if name.startswith("gau"): return np.exp(-float(name[3:]) * (np.log(theta_grid) ** 2))
        raise ValueError(name)
    mod_vecs = [eval_m(nm) for nm in mod_names]
    nM = len(mod_names)

    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2)]
    nE = len(even_pairs); dE = nE + 1
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])

    nY = len(a_yuk); dY = nY + 1
    normY = np.array([math.sqrt(a**3 / (8.0 * math.pi)) for a in a_yuk])

    h_cost = np.zeros(nk)
    for k in range(nk - 1):
        a, b = u_knots[k], u_knots[k + 1]; du = b - a
        h_cost[k] += 4.0 * math.pi * (b * (b**2 - a**2) / 2.0 - (b**3 - a**3) / 3.0) / du
        h_cost[k + 1] += 4.0 * math.pi * ((b**3 - a**3) / 3.0 - a * (b**2 - a**2) / 2.0) / du

    def interp_mat(vals):
        M_int = np.zeros((len(vals), nk))
        for j, uv in enumerate(vals):
            if uv >= u_knots[-1]: continue
            if uv <= 0.0: M_int[j, 0] = 1.0; continue
            idx = max(0, min(nk - 2, np.searchsorted(u_knots, uv, side='right') - 1))
            t = (uv - u_knots[idx]) / (u_knots[idx + 1] - u_knots[idx])
            M_int[j, idx] = 1.0 - t; M_int[j, idx + 1] = t
        return M_int

    H_u = interp_mat(u_grid)
    H_tu = np.array([interp_mat(th * u_grid) for th in theta_grid])

    rhs = np.zeros(n_rows)
    A_base = np.zeros((n_rows, 1 + nk))
    for i, th in enumerate(theta_grid):
        r0, r1 = i * nu, (i + 1) * nu
        rhs[r0:r1] = -(th ** 3)
        A_base[r0:r1, 0] = -(th ** 3) * (1.0 + th) * u_grid
        A_base[r0:r1, 1:] = -(H_u + (th ** 6) * H_tu[i])

    TE = np.zeros((dE, dE, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        wf = 2.0 * (th ** 3) * u_grid
        for a_i, (p, m) in enumerate(even_pairs):
            v = hermite_delta_cross(p, m, th, u_grid) * wf / normE[a_i]
            TE[0, 1 + a_i, i] = 0.5 * v; TE[1 + a_i, 0, i] = 0.5 * v
        for a_i, (p, m1) in enumerate(even_pairs):
            for b_i, (q, m2) in enumerate(even_pairs):
                TE[1 + a_i, 1 + b_i, i] = hermite_kernel_elem(p, m1, q, m2, th, u_grid) * wf / (normE[a_i] * normE[b_i])
    TE = 0.5 * (TE + TE.transpose(1, 0, 2, 3))

    TY = np.zeros((dY, dY, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        t3 = 2.0 * (th ** 3)
        for a_i, a in enumerate(a_yuk):
            v = yukawa_delta_cross_u(a, th, u_grid) * t3 / normY[a_i]
            TY[0, 1 + a_i, i] = 0.5 * v; TY[1 + a_i, 0, i] = 0.5 * v
        for a_i, a in enumerate(a_yuk):
            for b_i, b in enumerate(a_yuk):
                TY[1 + a_i, 1 + b_i, i] = yukawa_kernel_elem_u(a, b, th, u_grid) * t3 / (normY[a_i] * normY[b_i])
    TY = 0.5 * (TY + TY.transpose(1, 0, 2, 3))

    cols, costs, meta = [], [], []
    def add_col(blk, midx, w):
        v2d = np.einsum('i,ijtu,j->tu', w, TE if blk == 'E' else TY, w)
        cols.append((v2d * mod_vecs[midx][:, None]).ravel())
        costs.append(float(w[0] ** 2))
        meta.append((blk, midx, w.copy()))

    # Warm-start from ALL nonzero eigenvectors of task-427's ME_old and MY_old!
    for om_i, om_name in enumerate(old_mods):
        midx = mod_names.index(om_name)
        e1, V1 = np.linalg.eigh(ME_old[om_i])
        for k in np.where(e1 > 1e-11)[0]:
            add_col('E', midx, V1[:, k])
        e2, V2 = np.linalg.eigh(MY_old[om_i])
        for k in np.where(e2 > 1e-11)[0]:
            add_col('Y', midx, V2[:, k])

    print(f"=== WARM-START CONTINUATION FROM task-427 (14 modulations, {len(cols)} warm cols, precomp {time.time()-t0:.1f}s) ===", flush=True)

    t1 = time.time()
    for it in range(90):
        A_ub = np.hstack([A_base, np.column_stack(cols)])
        c_vec = np.concatenate([[1.0], h_cost, costs])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed at it={it}: {res.message}"
        obj = res.fun; alpha = res.x[0]; h_vals = res.x[1:1 + nk]; lam = res.x[1 + nk:]
        c0_tot = float(np.dot(lam, costs)); h_int = float(np.dot(h_vals, h_cost))
        mu2d = np.maximum(0.0, -res.ineqlin.marginals).reshape(nth, nu)

        candidates = []
        min_rc = 0.0; best_tag = ""
        for midx, mn in enumerate(mod_names):
            mu_m = mu2d * mod_vecs[midx][:, None]
            HE = np.tensordot(TE, mu_m, axes=([2, 3], [0, 1])); HE[0, 0] += 1.0
            HY = np.tensordot(TY, mu_m, axes=([2, 3], [0, 1])); HY[0, 0] += 1.0
            eE, vE = np.linalg.eigh(HE)
            if eE[0] < min_rc: min_rc = eE[0]; best_tag = f"E:{mn}"
            for k in range(2):
                if eE[k] < -5e-7: candidates.append((eE[k], 'E', midx, vE[:, k]))
            eY, vY = np.linalg.eigh(HY)
            if eY[0] < min_rc: min_rc = eY[0]; best_tag = f"Y:{mn}"
            if eY[0] < -5e-7: candidates.append((eY[0], 'Y', midx, vY[:, 0]))

        if it % 5 == 0 or it == 89 or min_rc > -1e-6 or obj < C_PS:
            flag = " *** BELOW PERDEW-SUN 1.174!! ***" if obj < C_PS else ""
            print(f"  it={it:2d} ({time.time()-t1:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"a={alpha:.5f}, c0={c0_tot:.5f} (a+c0={alpha+c0_tot:.5f}), h={h_int:.5f}, "
                  f"min_rc={min_rc:.2e} ({best_tag}), ncols={len(cols)}{flag}", flush=True)

        if min_rc > -1e-6 or it == 89:
            break

        # Prune inactive columns if > 320
        if len(cols) > 320 and it % 10 == 9:
            keep = set(np.where(lam > 1e-13)[0].tolist())
            for k in range(len(cols) - 60, len(cols)): keep.add(k)
            keep = sorted(keep)
            cols = [cols[k] for k in keep]; costs = [costs[k] for k in keep]; meta = [meta[k] for k in keep]

        candidates.sort(key=lambda x: x[0])
        for _, blk, midx, wv in candidates[:6]:
            add_col(blk, midx, wv)

    print(f"\n[WARM CONTINUATION FINAL] C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), diff vs PS 1.09243721 = {obj - C_PS:+.7f}")
    for midx, mn in enumerate(mod_names):
        c0_m = sum(lam[k] * costs[k] for k in range(len(lam)) if meta[k][1] == midx)
        if c0_m > 1e-5:
            print(f"  {mn:8s}: c0={c0_m:.6f}")


if __name__ == "__main__":
    main()
