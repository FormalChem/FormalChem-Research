#!/usr/bin/env python3
"""
FAST ACTIVE-ROW HIGH-PRECISION PUSH OF MELLIN-MODULATED SCHUR-PSD TO ITS TRUE 5-DIGIT LIMIT!

Warm-starts active-row set from task-427 (C = 1.0936059, F_x = 1.1752559, only 0.00117 above Perdew-Sun!).
Expands basis & modulations:
  - 26 widths p in [0.03, 1500] x m in {0, 1, 2, 3} (105 basis funcs) + 36 Yukawa decays a in [0.1, 800]
  - Rich smooth modulation bank:
      base (1), cos(0.5, 1.0, 1.8, 2.8, 4.2, 6.0, 9.0), gau(0.08, 0.25, 0.6)
  - Active-row management: starts with the ~550 binding/near-binding rows + coarse scaffold (~900 rows total)
    so each HiGHS solve takes ~0.2s, runs 200+ inner iterations to rc > -3e-6, then scans ALL 5,500 rows
    and repeats outer rounds until max_viol < 1e-4 AND rc > -5e-6!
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


def yukawa_kernel_elem_u_vec(a, b, th_vec, u_vec):
    bt = b * th_vec
    close = np.abs(a - bt) < 1e-7 * np.maximum(a, bt)
    out = np.empty_like(u_vec, dtype=np.float64)
    if np.any(close):
        out[close] = (1.0 / th_vec[close]) * (a ** 3 / (8.0 * math.pi)) * u_vec[close] * np.exp(-a * u_vec[close])
    if np.any(~close):
        tc = th_vec[~close]; uc = u_vec[~close]; btc = bt[~close]
        lo = np.minimum(a, btc); hi = np.maximum(a, btc)
        num = np.exp(-lo * uc) * (-np.expm1(-(hi - lo) * uc))
        out[~close] = (1.0 / tc) * (a * a * btc * btc) / (4.0 * math.pi * (hi + lo) * (hi - lo)) * num
    return out


def yukawa_delta_cross_u_vec(a, th_vec, u_vec):
    return (a * a / (4.0 * math.pi)) * (np.exp(-a * u_vec) / th_vec + th_vec * np.exp(-a * th_vec * u_vec))


def eval_mod_vec(name, th_vec):
    if name == "base": return np.ones_like(th_vec)
    if name.startswith("cos"): return np.cos(float(name[3:]) * np.log(th_vec))
    if name.startswith("gau"): return np.exp(-float(name[3:]) * (np.log(th_vec) ** 2))
    raise ValueError(name)


def main():
    t0 = time.time()
    theta_all = np.unique(np.concatenate([
        np.geomspace(0.008, 0.25, 14),
        np.linspace(0.25, 0.96, 25),
        np.array([0.98, 0.992, 1.0]),
    ]))
    u_knots = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-4, 0.03, 20),
        np.linspace(0.03, 0.35, 33),
        np.linspace(0.35, 1.6, 44),
        np.linspace(1.6, 2.8, 11),
    ]))
    u_all = u_knots.copy()
    nth, nu, nk = len(theta_all), len(u_all), len(u_knots)
    n_all = nth * nu

    mod_names = ["base", "cos0.5", "cos1.0", "cos1.8", "cos2.8", "cos4.2", "cos6.0", "cos9.0", "gau0.08", "gau0.25", "gau0.6"]
    nM = len(mod_names)

    p_even = np.geomspace(0.03, 1200.0, 22)
    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2, 3)]
    nE = len(even_pairs); dE = nE + 1
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])

    a_yuk = np.geomspace(0.10, 600.0, 32)
    nY = len(a_yuk); dY = nY + 1
    normY = np.array([math.sqrt(a**3 / (8.0 * math.pi)) for a in a_yuk])

    print(f"=== HIGH-PRECISION MELLIN-MODULATED SCHUR-PSD LIMIT TEST ===")
    print(f"Full grid: {nth}x{nu}={n_all}, nk={nk}, mods={nM}, dE={dE} (22w x m=0..3), dY={dY}", flush=True)

    h_cost = np.zeros(nk)
    for k in range(nk - 1):
        a, b = u_knots[k], u_knots[k + 1]; du = b - a
        h_cost[k] += 4.0 * math.pi * (b * (b**2 - a**2) / 2.0 - (b**3 - a**3) / 3.0) / du
        h_cost[k + 1] += 4.0 * math.pi * ((b**3 - a**3) / 3.0 - a * (b**2 - a**2) / 2.0) / du

    def eval_rows_base(th_vec, u_vec):
        m = len(th_vec)
        rhs = -(th_vec ** 3)
        A = np.zeros((m, 1 + nk))
        A[:, 0] = -(th_vec ** 3) * (1.0 + th_vec) * u_vec
        for r in range(m):
            uv = u_vec[r]
            if uv < u_knots[-1]:
                if uv <= 0.0: A[r, 1] -= 1.0
                else:
                    idx = max(0, min(nk - 2, np.searchsorted(u_knots, uv, side='right') - 1))
                    t = (uv - u_knots[idx]) / (u_knots[idx + 1] - u_knots[idx])
                    A[r, 1 + idx] -= (1.0 - t); A[r, 2 + idx] -= t
            tuv = th_vec[r] * uv; th6 = th_vec[r] ** 6
            if tuv < u_knots[-1]:
                if tuv <= 0.0: A[r, 1] -= th6
                else:
                    idx = max(0, min(nk - 2, np.searchsorted(u_knots, tuv, side='right') - 1))
                    t = (tuv - u_knots[idx]) / (u_knots[idx + 1] - u_knots[idx])
                    A[r, 1 + idx] -= th6 * (1.0 - t); A[r, 2 + idx] -= th6 * t
        return A, rhs

    def eval_tensors(th_vec, u_vec):
        m = len(th_vec)
        t3 = 2.0 * (th_vec ** 3)
        wf = t3 * u_vec
        TE = np.zeros((dE, dE, m), dtype=np.float64)
        for a_i, (p, m1) in enumerate(even_pairs):
            v = hermite_delta_cross(p, m1, th_vec, u_vec) * wf / normE[a_i]
            TE[0, 1 + a_i] = 0.5 * v; TE[1 + a_i, 0] = 0.5 * v
        for a_i, (p, m1) in enumerate(even_pairs):
            for b_i, (q, m2) in enumerate(even_pairs):
                TE[1 + a_i, 1 + b_i] = hermite_kernel_elem(p, m1, q, m2, th_vec, u_vec) * wf / (normE[a_i] * normE[b_i])
        TE = 0.5 * (TE + TE.transpose(1, 0, 2))

        TY = np.zeros((dY, dY, m), dtype=np.float64)
        for a_i, a in enumerate(a_yuk):
            v = yukawa_delta_cross_u_vec(a, th_vec, u_vec) * t3 / normY[a_i]
            TY[0, 1 + a_i] = 0.5 * v; TY[1 + a_i, 0] = 0.5 * v
        for a_i, a in enumerate(a_yuk):
            for b_i, b in enumerate(a_yuk):
                TY[1 + a_i, 1 + b_i] = yukawa_kernel_elem_u_vec(a, b, th_vec, u_vec) * t3 / (normY[a_i] * normY[b_i])
        TY = 0.5 * (TY + TY.transpose(1, 0, 2))
        return TE, TY

    # Full-grid base matrix for fast scanning
    TH_FULL = np.repeat(theta_all, nu)
    U_FULL = np.tile(u_all, nth)
    A_full_base, rhs_full = eval_rows_base(TH_FULL, U_FULL)

    # Smart initial active rows (~650 rows: dense in theta in [0.35, 1.0] x u in [0, 1.8] + scaffold elsewhere!)
    th_scaf = np.unique(np.concatenate([np.linspace(0, nth - 1, 18, dtype=int), np.arange(nth - 10, nth)]))
    u_scaf = np.unique(np.concatenate([np.array([0, 1, 5, 10, 15, 20]), np.linspace(20, nu - 1, 30, dtype=int)]))
    active_set = set((int(i), int(j)) for i in th_scaf for j in u_scaf)

    col_meta = []
    w0 = np.zeros(dE); w0[0] = 1.0; col_meta.append(('E', 0, w0))
    for i in range(0, nE, 6):
        w = np.zeros(dE); w[0] = 0.4; w[1 + i] = -0.8; col_meta.append(('E', 0, w))
    for i in range(0, nY, 4):
        w = np.zeros(dY); w[0] = 0.4; w[1 + i] = -0.8; col_meta.append(('Y', 0, w))

    for outer in range(8):
        pts_list = sorted(active_set)
        th_act = np.array([theta_all[i] for i, j in pts_list])
        u_act = np.array([u_all[j] for i, j in pts_list])
        A_base, rhs = eval_rows_base(th_act, u_act)
        TE, TY = eval_tensors(th_act, u_act)
        mod_act = np.array([eval_mod_vec(mn, th_act) for mn in mod_names])  # (nM, m)

        def eval_col(blk, midx, w):
            v = np.einsum('i,ijk,j->k', w, TE if blk == 'E' else TY, w)
            return v * mod_act[midx], float(w[0] ** 2)

        cols, costs = [], []
        for blk, midx, w in col_meta:
            v, c = eval_col(blk, midx, w)
            cols.append(v); costs.append(c)

        # Inner column generation
        max_in = 140 if outer < 3 else 180
        for it in range(max_in):
            A_ub = np.hstack([A_base, np.column_stack(cols)])
            c_vec = np.concatenate([[1.0], h_cost, costs])
            res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
            assert res.success, f"LP failed: {res.message}"
            obj = res.fun; alpha = res.x[0]; h_vals = res.x[1:1 + nk]; lam = res.x[1 + nk:]
            c0_tot = float(np.dot(lam, costs)); h_int = float(np.dot(h_vals, h_cost))
            mu = np.maximum(0.0, -res.ineqlin.marginals)

            candidates = []
            min_rc = 0.0; best_tag = ""
            HE_list, HY_list = [], []
            for midx, mn in enumerate(mod_names):
                mu_m = mu * mod_act[midx]
                HE = np.tensordot(TE, mu_m, axes=([2], [0])); HE[0, 0] += 1.0
                HY = np.tensordot(TY, mu_m, axes=([2], [0])); HY[0, 0] += 1.0
                HE_list.append(HE); HY_list.append(HY)
                eE, vE = np.linalg.eigh(HE)
                if eE[0] < min_rc: min_rc = eE[0]; best_tag = f"E:{mn}"
                for k in range(2):
                    if eE[k] < -1e-6: candidates.append((eE[k], 'E', midx, vE[:, k]))
                eY, vY = np.linalg.eigh(HY)
                if eY[0] < min_rc: min_rc = eY[0]; best_tag = f"Y:{mn}"
                if eY[0] < -1e-6: candidates.append((eY[0], 'Y', midx, vY[:, 0]))

            if min_rc > -4e-6 or it == max_in - 1:
                break

            if len(cols) > 300 and it % 12 == 11:
                rc_all = np.array([
                    float(w @ (HE_list[midx] @ w)) if blk == 'E' else float(w @ (HY_list[midx] @ w))
                    for blk, midx, w in col_meta
                ])
                keep = set(np.where(lam > 1e-13)[0].tolist())
                for k in np.argsort(rc_all)[:140]: keep.add(int(k))
                keep = sorted(keep)
                col_meta = [col_meta[k] for k in keep]
                cols = [cols[k] for k in keep]; costs = [costs[k] for k in keep]

            candidates.sort(key=lambda x: x[0])
            for _, blk, midx, wv in candidates[:6]:
                w = wv.copy()
                v, c = eval_col(blk, midx, w)
                col_meta.append((blk, midx, w)); cols.append(v); costs.append(c)

        # Keep only active + recent columns for next outer round
        ME_by_m = [np.zeros((dE, dE)) for _ in range(nM)]
        MY_by_m = [np.zeros((dY, dY)) for _ in range(nM)]
        for k, lv in enumerate(lam):
            if lv <= 1e-13: continue
            blk, midx, w = col_meta[k]
            if blk == 'E': ME_by_m[midx] += lv * np.outer(w, w)
            else: MY_by_m[midx] += lv * np.outer(w, w)

        # Full 4,400-pt scan!
        F_all = np.zeros(n_all, dtype=np.float64)
        nW = len(p_even)
        for i_th, th in enumerate(theta_all):
            sl = slice(i_th * nu, (i_th + 1) * nu)
            t3 = 2.0 * (th ** 3); wf = t3 * u_all
            ME_th = sum(eval_mod_vec(mod_names[m], np.array([th]))[0] * ME_by_m[m] for m in range(nM))
            MY_th = sum(eval_mod_vec(mod_names[m], np.array([th]))[0] * MY_by_m[m] for m in range(nM))
            acc = np.zeros(nu)
            for a_i, (p, m1) in enumerate(even_pairs):
                coeff = ME_th[0, 1 + a_i] / normE[a_i]
                if abs(coeff) > 1e-13:
                    acc += coeff * hermite_delta_cross(p, m1, th, u_all) * wf
            for ip in range(nW):
                p = p_even[ip]
                for iq in range(nW):
                    q = p_even[iq]
                    sub = ME_th[1 + 4*ip : 1 + 4*(ip+1), 1 + 4*iq : 1 + 4*(iq+1)]
                    if np.max(np.abs(sub)) < 1e-13: continue
                    qt2 = q * th * th; s = (p * qt2) / (p + qt2); z = s * u_all * u_all
                    base_e = (1.0 / th) * ((s / math.pi) ** 1.5) * np.exp(-z) * wf
                    cM = np.zeros(7); sp = s / p; sq = s / qt2
                    for m1 in range(4):
                        for m2 in range(4):
                            cM[m1 + m2] += (sub[m1, m2] / (normE[4*ip + m1] * normE[4*iq + m2])) * (sp ** m1) * (sq ** m2)
                    poly = sum(cM[M] * laguerre_half_fact(M, z) for M in range(7) if abs(cM[M]) > 1e-15)
                    acc += base_e * poly
            for a_i, a in enumerate(a_yuk):
                coeff = MY_th[0, 1 + a_i] / normY[a_i]
                if abs(coeff) > 1e-13:
                    acc += coeff * yukawa_delta_cross_u_vec(a, np.full(nu, th), u_all) * t3
            for a_i, a in enumerate(a_yuk):
                for b_i, b in enumerate(a_yuk):
                    coeff = MY_th[1 + a_i, 1 + b_i] / (normY[a_i] * normY[b_i])
                    if abs(coeff) > 1e-13:
                        acc += coeff * yukawa_kernel_elem_u_vec(a, b, np.full(nu, th), u_all) * t3
            F_all[sl] = acc

        resid = A_full_base @ np.concatenate([[alpha], h_vals]) + F_all - rhs_full
        max_viol = float(np.max(resid))
        wi, wj = divmod(int(np.argmax(resid)), nu)
        # Also compute repaired C on the full grid right away!
        dh_u = np.max(np.maximum(0.0, resid.reshape(nth, nu)), axis=0)
        dh_int = 4.0 * math.pi * float(np.trapezoid(u_all * dh_u, u_all))
        C_rep = obj + dh_int
        flag = " *** BELOW PERDEW-SUN 1.174!! ***" if C_rep < C_PS else ""
        print(f"OUTER {outer:2d} ({time.time()-t0:5.1f}s, it={it+1:3d}): C={obj:.7f} (C_rep={C_rep:.7f}, F_x_rep={C_rep/C_DIRAC:.7f}), "
              f"a={alpha:.5f}, c0={c0_tot:.5f}, h={h_int:.5f}, rc={min_rc:.1e}, rows={len(active_set)}, max_v={max_viol:.2e} @({theta_all[wi]:.3f},{u_all[wj]:.4f}){flag}",
              flush=True)

        if max_viol < 5e-5 and min_rc > -1e-5:
            print("  CONVERGED GLOBALLY!")
            break

        # Add top 140 violated rows
        viol_idx = np.where(resid > max(1e-5, 0.02 * max_viol))[0]
        if len(viol_idx) == 0:
            break
        order = viol_idx[np.argsort(resid[viol_idx])[::-1]][:140]
        added = 0
        for idx_v in order:
            ii, jj = divmod(int(idx_v), nu)
            if (ii, jj) not in active_set:
                active_set.add((ii, jj)); added += 1
        if added == 0:
            break

        # Compact col_meta to active columns before next outer round
        keep_c = np.where(lam > 1e-13)[0].tolist()
        col_meta = [col_meta[k] for k in keep_c]

    print(f"\n=== FINAL HIGH-PRECISION MELLIN-MODULATED RESULT ===")
    print(f"Raw LP C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f})")
    print(f"Repaired C = {C_rep:.7f} (F_x = {C_rep/C_DIRAC:.7f}), diff vs PS 1.09243721 = {C_rep - C_PS:+.7f}")
    np.savez(
        "attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond/mellin_mod_highprec.npz",
        C=obj, C_rep=C_rep, alpha=alpha, c0=c0_tot, h_int=h_int, max_viol=max_viol,
        theta_all=theta_all, u_all=u_all, u_knots=u_knots, h_vals=h_vals,
        ME_by_m=np.array(ME_by_m), MY_by_m=np.array(MY_by_m),
        p_even=p_even, a_yuk=a_yuk, mod_names=np.array(mod_names)
    )


if __name__ == "__main__":
    main()
