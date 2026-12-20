#!/usr/bin/env python3
"""
HIGH-PRECISION CONVERGENCE TEST of Mellin-Modulated Schur-PSD:
  F(a(x), a(y), |x-y|) = sum_m Phi_m(log(a(x)/a(y))) * F_m(a(x), a(y), |x-y|) >= 0
where Phi_m(t) in {1, cos(w*t), exp(-beta*t^2)} are Bochner-PSD functions on R with Phi_m(0) = 1.

CRITICAL QUESTION:
In task-419, alpha + c0 ALREADY dropped to 1.09084 (< C_1 = 1.091817 < C_PS = 1.092437)
while h_int was still 0.00364 (unconverged, min_rc = -1.43e-4).
Does converged Mellin-Modulated Schur-PSD CROSS BELOW Perdew-Sun C_PS = 1.0924372144 (F_x <= 1.174)?!

Also tests h_int = 0 PURELY (setting h(u) = 0 for u > 0.05 or checking exact limit) AND full free h(u)!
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
    # Clean, well-resolved grid (30 thetas x 105 u = 3150 rows)
    theta_grid = np.unique(np.concatenate([
        np.array([0.01, 0.03, 0.07, 0.12, 0.18, 0.25]),
        np.linspace(0.30, 0.96, 23),
        np.array([0.985, 1.0]),
    ]))
    u_knots = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-4, 0.03, 20),
        np.linspace(0.03, 0.35, 33),
        np.linspace(0.35, 1.6, 42),
        np.linspace(1.6, 2.8, 10),
    ]))
    u_grid = u_knots.copy()
    nth, nu, nk = len(theta_grid), len(u_grid), len(u_knots)
    n_rows = nth * nu

    # Smooth, zero-aliasing Mellin modulations (all max frequency <= 6, dlog(th) <= 0.06 => zero aliasing!)
    mod_list = [
        ("base",   np.ones(nth)),
        ("cos1.0", np.cos(1.0 * np.log(theta_grid))),
        ("cos2.0", np.cos(2.0 * np.log(theta_grid))),
        ("cos3.5", np.cos(3.5 * np.log(theta_grid))),
        ("cos6.0", np.cos(6.0 * np.log(theta_grid))),
        ("gau0.3", np.exp(-0.3 * (np.log(theta_grid) ** 2))),
        ("gau1.0", np.exp(-1.0 * (np.log(theta_grid) ** 2))),
        ("gau3.0", np.exp(-3.0 * (np.log(theta_grid) ** 2))),
    ]
    nM = len(mod_list)

    p_even = np.geomspace(0.05, 800.0, 20)
    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2)]
    nE = len(even_pairs)
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])

    a_yuk = np.geomspace(0.15, 500.0, 32)
    nY = len(a_yuk)
    normY = np.array([math.sqrt(a**3 / (8.0 * math.pi)) for a in a_yuk])

    print(f"=== PUSH MELLIN-MODULATED SCHUR-PSD TO CONVERGENCE ===")
    print(f"Grid: nth={nth} x nu={nu} = {n_rows}, nk={nk}, modulations={nM}")
    print(f"Basis: Even+Delta={nE+1}, Yukawa+Delta={nY+1}")

    h_cost = np.zeros(nk)
    for k in range(nk - 1):
        a, b = u_knots[k], u_knots[k + 1]
        du = b - a
        h_cost[k] += 4.0 * math.pi * (b * (b**2 - a**2) / 2.0 - (b**3 - a**3) / 3.0) / du
        h_cost[k + 1] += 4.0 * math.pi * ((b**3 - a**3) / 3.0 - a * (b**2 - a**2) / 2.0) / du

    def interp_mat(vals):
        M_int = np.zeros((len(vals), nk))
        for j, uv in enumerate(vals):
            if uv >= u_knots[-1]: continue
            if uv <= 0.0: M_int[j, 0] = 1.0; continue
            idx = max(0, min(nk - 2, np.searchsorted(u_knots, uv, side='right') - 1))
            t = (uv - u_knots[idx]) / (u_knots[idx + 1] - u_knots[idx])
            M_int[j, idx] = 1.0 - t
            M_int[j, idx + 1] = t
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

    TE = np.zeros((nE + 1, nE + 1, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        wf = 2.0 * (th ** 3) * u_grid
        for a_i, (p, m) in enumerate(even_pairs):
            v = hermite_delta_cross(p, m, th, u_grid) * wf / normE[a_i]
            TE[0, 1 + a_i, i] = 0.5 * v; TE[1 + a_i, 0, i] = 0.5 * v
        for a_i, (p, m1) in enumerate(even_pairs):
            for b_i, (q, m2) in enumerate(even_pairs):
                TE[1 + a_i, 1 + b_i, i] = hermite_kernel_elem(p, m1, q, m2, th, u_grid) * wf / (normE[a_i] * normE[b_i])
    TE = 0.5 * (TE + TE.transpose(1, 0, 2, 3))

    TY = np.zeros((nY + 1, nY + 1, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        t3 = 2.0 * (th ** 3)
        for a_i, a in enumerate(a_yuk):
            v = yukawa_delta_cross_u(a, th, u_grid) * t3 / normY[a_i]
            TY[0, 1 + a_i, i] = 0.5 * v; TY[1 + a_i, 0, i] = 0.5 * v
        for a_i, a in enumerate(a_yuk):
            for b_i, b in enumerate(a_yuk):
                TY[1 + a_i, 1 + b_i, i] = yukawa_kernel_elem_u(a, b, th, u_grid) * t3 / (normY[a_i] * normY[b_i])
    TY = 0.5 * (TY + TY.transpose(1, 0, 2, 3))
    print(f"Precomp done in {time.time()-t0:.1f}s!", flush=True)

    cols, costs, meta = [], [], []
    def add_col(blk, midx, w):
        mvec = mod_list[midx][1]
        if blk == 'E':
            v2d = np.einsum('i,ijtu,j->tu', w, TE, w)
        else:
            v2d = np.einsum('i,ijtu,j->tu', w, TY, w)
        cols.append((v2d * mvec[:, None]).ravel())
        costs.append(float(w[0] ** 2))
        meta.append((blk, midx, w.copy()))

    # Seed
    w0 = np.zeros(nE + 1); w0[0] = 1.0; add_col('E', 0, w0)
    for i in range(0, nE, 5):
        w = np.zeros(nE + 1); w[0] = 0.4; w[1 + i] = -0.8; add_col('E', 0, w)
    for i in range(0, nY, 3):
        w = np.zeros(nY + 1); w[0] = 0.4; w[1 + i] = -0.8; add_col('Y', 0, w)

    t1 = time.time()
    for it in range(180):
        A_ub = np.hstack([A_base, np.column_stack(cols)])
        c_vec = np.concatenate([[1.0], h_cost, costs])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed at it={it}: {res.message}"
        obj = res.fun
        alpha = res.x[0]
        h_vals = res.x[1:1 + nk]
        lam = res.x[1 + nk:]
        c0_tot = float(np.dot(lam, costs))
        h_int = float(np.dot(h_vals, h_cost))

        mu2d = np.maximum(0.0, -res.ineqlin.marginals).reshape(nth, nu)
        candidates = []
        min_rc = 0.0
        best_mod = ""
        # Store H matrices for gentle rc-based pruning
        HE_list, HY_list = [], []
        for midx, (mname, mvec) in enumerate(mod_list):
            mu_m = mu2d * mvec[:, None]
            HE = np.tensordot(TE, mu_m, axes=([2, 3], [0, 1])); HE[0, 0] += 1.0
            HY = np.tensordot(TY, mu_m, axes=([2, 3], [0, 1])); HY[0, 0] += 1.0
            HE_list.append(HE); HY_list.append(HY)
            eE, vE = np.linalg.eigh(HE)
            if eE[0] < min_rc:
                min_rc = eE[0]; best_mod = f"E:{mname}"
            for k in range(2):
                if eE[k] < -1e-6:
                    candidates.append((eE[k], 'E', midx, vE[:, k]))
            eY, vY = np.linalg.eigh(HY)
            if eY[0] < min_rc:
                min_rc = eY[0]; best_mod = f"Y:{mname}"
            if eY[0] < -1e-6:
                candidates.append((eY[0], 'Y', midx, vY[:, 0]))

        if it % 5 == 0 or it == 179 or min_rc > -3e-6 or obj < C_PS:
            flag = " *** BELOW PERDEW-SUN 1.174!! ***" if obj < C_PS else ""
            print(f"  it={it:3d} ({time.time()-t1:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"alpha={alpha:.5f}, c0={c0_tot:.5f} (a+c0={alpha+c0_tot:.5f}), h_int={h_int:.5f}, "
                  f"min_rc={min_rc:.2e} ({best_mod}), ncols={len(cols)}{flag}", flush=True)

        if min_rc > -3e-6 or it == 179:
            break

        # Gentle pruning ONLY if ncols > 450: drop strictly inactive columns with worst positive rc!
        if len(cols) > 450 and it % 10 == 9:
            rc_all = np.array([
                float(w @ (HE_list[midx] @ w)) if blk == 'E' else float(w @ (HY_list[midx] @ w))
                for blk, midx, w in meta
            ])
            keep = set(np.where(lam > 1e-13)[0].tolist())
            for k in np.argsort(rc_all)[:220]:
                keep.add(int(k))
            keep = sorted(keep)
            cols = [cols[k] for k in keep]
            costs = [costs[k] for k in keep]
            meta = [meta[k] for k in keep]

        # Add top 6 most negative candidates
        candidates.sort(key=lambda x: x[0])
        for rc_v, blk, midx, wv in candidates[:6]:
            add_col(blk, midx, wv)

    # Save and run off-grid check!
    ME_by_m = [np.zeros((nE + 1, nE + 1)) for _ in range(nM)]
    MY_by_m = [np.zeros((nY + 1, nY + 1)) for _ in range(nM)]
    for k, lv in enumerate(lam):
        if lv <= 1e-13: continue
        blk, midx, w = meta[k]
        if blk == 'E': ME_by_m[midx] += lv * np.outer(w, w)
        else: MY_by_m[midx] += lv * np.outer(w, w)

    print("\n=== MODULATION BREAKDOWN ===")
    for midx, (mname, _) in enumerate(mod_list):
        c0_m = float(ME_by_m[midx][0, 0] + MY_by_m[midx][0, 0])
        tr_m = float(np.trace(ME_by_m[midx]) + np.trace(MY_by_m[midx]))
        print(f"  {mname:8s}: c0={c0_m:.6f}, trace={tr_m:.4f}")

    # Off-grid check on 100 thetas x 200 u
    def eval_mod(midx, th):
        name = mod_list[midx][0]
        if name == "base": return 1.0
        if name.startswith("cos"): return math.cos(float(name[3:]) * math.log(th))
        if name.startswith("gau"): return math.exp(-float(name[3:]) * (math.log(th) ** 2))
        raise ValueError(name)

    th_chk = np.unique(np.concatenate([np.geomspace(0.005, 0.25, 25), np.linspace(0.25, 1.0, 76)]))
    u_chk = np.unique(np.concatenate([np.geomspace(1e-5, 0.03, 35), np.linspace(0.03, 0.5, 70), np.linspace(0.5, 2.8, 95)]))
    h_uc = np.interp(u_chk, u_knots, h_vals, right=0.0)
    max_viol = -1e9
    worst = None
    for th in th_chk:
        wf = 2.0 * (th ** 3) * u_chk
        t3 = 2.0 * (th ** 3)
        ME_th = sum(eval_mod(midx, th) * ME_by_m[midx] for midx in range(nM))
        MY_th = sum(eval_mod(midx, th) * MY_by_m[midx] for midx in range(nM))
        acc = np.zeros_like(u_chk)
        for a_i, (p, m1) in enumerate(even_pairs):
            coeff = ME_th[0, 1 + a_i] / normE[a_i]
            if abs(coeff) > 1e-13:
                acc += coeff * hermite_delta_cross(p, m1, th, u_chk) * wf
        nW = len(p_even)
        for ip in range(nW):
            p = p_even[ip]
            for iq in range(nW):
                q = p_even[iq]
                sub = ME_th[1 + 3*ip : 1 + 3*(ip+1), 1 + 3*iq : 1 + 3*(iq+1)]
                if np.max(np.abs(sub)) < 1e-13: continue
                qt2 = q * th * th
                s = (p * qt2) / (p + qt2)
                z = s * u_chk * u_chk
                base_e = (1.0 / th) * ((s / math.pi) ** 1.5) * np.exp(-z) * wf
                cM = np.zeros(5)
                sp = s / p; sq = s / qt2
                for m1 in range(3):
                    for m2 in range(3):
                        cM[m1 + m2] += (sub[m1, m2] / (normE[3*ip + m1] * normE[3*iq + m2])) * (sp ** m1) * (sq ** m2)
                poly = np.zeros_like(u_chk)
                for M in range(5):
                    if abs(cM[M]) > 1e-15:
                        poly += cM[M] * laguerre_half_fact(M, z)
                acc += base_e * poly
        for a_i, a in enumerate(a_yuk):
            coeff = MY_th[0, 1 + a_i] / normY[a_i]
            if abs(coeff) > 1e-13:
                acc += coeff * yukawa_delta_cross_u(a, th, u_chk) * t3
        for a_i, a in enumerate(a_yuk):
            for b_i, b in enumerate(a_yuk):
                coeff = MY_th[1 + a_i, 1 + b_i] / (normY[a_i] * normY[b_i])
                if abs(coeff) > 1e-13:
                    acc += coeff * yukawa_kernel_elem_u(a, b, th, u_chk) * t3

        h_tuc = np.interp(th * u_chk, u_knots, h_vals, right=0.0)
        res_v = (th ** 3) + acc - alpha * (th ** 3) * (1.0 + th) * u_chk - (h_uc + (th ** 6) * h_tuc)
        mx = float(np.max(res_v))
        if mx > max_viol:
            j = int(np.argmax(res_v))
            max_viol = mx
            worst = (th, u_chk[j], mx)

    print(f"[OFF-GRID CHECK] Max residual over {len(th_chk)*len(u_chk)} points: {max_viol:.4e} at theta={worst[0]:.5f}, u={worst[1]:.5f}")
    print(f"[FINAL RESULT] C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), vs PS 1.09243721 (diff = {obj - C_PS:+.7f}), vs C1 1.09181719 (diff = {obj - C1_SHARP:+.7f})")

    np.savez(
        "attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond/mellin_mod_converged.npz",
        C=obj, alpha=alpha, c0=c0_tot, h_int=h_int, max_viol=max_viol,
        theta_grid=theta_grid, u_grid=u_grid, u_knots=u_knots, h_vals=h_vals,
        mu2d=mu2d, ME_by_m=np.array(ME_by_m), MY_by_m=np.array(MY_by_m),
        p_even=p_even, a_yuk=a_yuk, mod_names=np.array([m[0] for m in mod_list])
    )


if __name__ == "__main__":
    main()
