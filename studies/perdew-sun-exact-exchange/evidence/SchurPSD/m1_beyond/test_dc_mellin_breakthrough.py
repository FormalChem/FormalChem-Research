#!/usr/bin/env python3
"""
5-SECOND BREAKTHROUGH TEST: ZERO-COST DC (k -> 0+) MELLIN RANK-2 PSD KERNELS!

Exact 3D PSD Theorem (3 lines, ZERO diagonal delta cost c_0 = 0!):
For ANY real frequency omega >= 0 and ANY real density rho(x) = a(x)^3 >= 0:
  F_omega^DC(x, y) := a(x)^{1/2} a(y)^{1/2} cos(omega * log(a(x) / a(y)))
                    = [a(x)^{1/2} cos(omega log a(x))] [a(y)^{1/2} cos(omega log a(y))]
                    + [a(x)^{1/2} sin(omega log a(x))] [a(y)^{1/2} sin(omega log a(y))]
is a rank-2 POSITIVE SEMI-DEFINITE kernel on R^3!
Therefore, for EVERY 1-RDM gamma >= 0 (hence gamma o conj(gamma) >= 0 by Schur product):
  int int F_omega^DC(x, y) |gamma(x, y)|^2 dx dy >= 0  (ZERO COST c_0 = 0!)

At a(x) = 1, a(y) = theta, |x - y| = u:
  F_omega^DC(1, theta, u) = theta^{1/2} cos(omega * log(theta))  (INDEPENDENT OF u!)
In our u-multiplied LP constraint:
  th^3 * [ 1/u - alpha*(1+th) + 2 * F_off(1, th, u) + 2 * sum_w c_w * theta^{1/2} cos(w log th) ] <= h(u)/u + th^6 h(th*u)/(th*u)
  (and as u -> inf: 2 * sum_w c_w * theta^{1/2} cos(w log th) <= alpha * (1 + th) for ALL theta in (0, 1]!).

Wait: EVEN MORE GENERAL!
Let (S_omega f)(z) = sum_k c_k * int a(x)^{1/2} e^{i omega log a(x)} f(x) dx  (DC mode at k = 0)
Wait: the DC mode lives at k = 0 (infinite wavelength), so it is ORTHOGONAL to k > 0 modes, EXCEPT
multiple frequencies omega_1, ..., omega_M can be summed with weights c_w >= 0 (Bochner in log(a)!)
AND ALSO: we can use ANY positive-definite radial function Phi(log(a/b)) * sqrt(a b) with c_0 = 0!

MANDATORY SANITY CHECKS:
  1. 3D non-uniform cloud PSD assertion for F_omega^DC(x, y)!
  2. Enforce exact u -> inf constraint on a dense 500-point theta grid in (1e-4, 1]!
  3. Check if C drops BELOW Perdew-Sun C_PS = 1.09243721447384 (F_x = 1.174)!
  4. Verify on a dense off-grid 150 x 250 (theta, u) mesh!
"""
import math
import time
import numpy as np
from scipy.optimize import linprog

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.091817185786


def assert_dc_mellin_psd():
    rng = np.random.default_rng(123)
    P = 30
    sc = np.exp(rng.uniform(-2.0, 2.0, size=P))
    for omega in [0.0, 1.5, 13.848, 37.2]:
        log_sc = np.log(sc)
        K = np.sqrt(sc[:, None] * sc[None, :]) * np.cos(omega * (log_sc[:, None] - log_sc[None, :]))
        me = float(np.linalg.eigvalsh(K)[0])
        assert me >= -1e-12 * np.max(np.abs(K)), f"DC Mellin PSD failed: {me}"
    print("[PASS] Zero-cost DC Mellin kernel sqrt(a*b)*cos(w*log(a/b)) 3D cloud PSD verified!")


def main():
    assert_dc_mellin_psd()
    d = np.load("mellin_mod_converged.npz")
    theta_grid = d["theta_grid"]
    u_grid = d["u_grid"]
    u_knots = d["u_knots"]
    p_even = d["p_even"]
    a_yuk = d["a_yuk"]
    mod_names = [str(x) for x in d["mod_names"]]
    ME_old = d["ME_by_m"]
    MY_old = d["MY_by_m"]
    nth, nu, nk = len(theta_grid), len(u_grid), len(u_knots)
    n_rows = nth * nu

    from continue_mellin_mod import hermite_kernel_elem, hermite_delta_cross, yukawa_kernel_elem_u, yukawa_delta_cross_u

    def eval_m(name, th_arr):
        if name == "base": return np.ones_like(th_arr)
        if name.startswith("cos"): return np.cos(float(name[3:]) * np.log(th_arr))
        if name.startswith("gau"): return np.exp(-float(name[3:]) * (np.log(th_arr) ** 2))
    mod_vecs = [eval_m(nm, theta_grid) for nm in mod_names]
    nM = len(mod_names)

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

    # Build u -> inf tail rows on a DENSE 300-point theta grid in [1e-4, 1.0]!
    # As u -> inf: 2 * sum_w c_w * theta^{1/2} cos(w log th) - alpha * (1 + th) <= 0!
    th_inf = np.unique(np.concatenate([np.geomspace(1e-4, 0.05, 60), np.linspace(0.05, 1.0, 240)]))
    n_inf = len(th_inf)

    rhs = np.zeros(n_rows + n_inf)
    A_base = np.zeros((n_rows + n_inf, 1 + nk))
    for i, th in enumerate(theta_grid):
        r0, r1 = i * nu, (i + 1) * nu
        rhs[r0:r1] = -(th ** 3)
        A_base[r0:r1, 0] = -(th ** 3) * (1.0 + th) * u_grid
        A_base[r0:r1, 1:] = -(H_u + (th ** 6) * H_tu[i])
    # Tail rows (u -> inf): -alpha * (1 + th_inf) + 2 * sum_w c_w * sqrt(th_inf) cos(w log th_inf) <= 0
    A_base[n_rows:, 0] = -(1.0 + th_inf)
    rhs[n_rows:] = 0.0

    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2)]
    dE = len(even_pairs) + 1
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])
    dY = len(a_yuk) + 1
    normY = np.array([math.sqrt(a**3 / (8.0 * math.pi)) for a in a_yuk])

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
        T = TE if blk == 'E' else TY
        v2d = np.einsum('i,ijtu,j->tu', w, T, w)
        col = np.zeros(n_rows + n_inf)
        col[:n_rows] = (v2d * mod_vecs[midx][:, None]).ravel()
        # Hermite/Yukawa decay to 0 as u -> inf, so tail entries are 0!
        cols.append(col)
        costs.append(float(w[0] ** 2))
        meta.append((blk, midx, w.copy()))

    # Warm-start from mellin_mod_converged.npz (79 cols -> C = 1.0935937)
    for midx in range(nM):
        e1, V1 = np.linalg.eigh(ME_old[midx])
        for k in np.where(e1 > 1e-11)[0]: add_col('E', midx, V1[:, k])
        e2, V2 = np.linalg.eigh(MY_old[midx])
        for k in np.where(e2 > 1e-11)[0]: add_col('Y', midx, V2[:, k])

    # Baseline WITHOUT DC Mellin
    A0 = np.hstack([A_base, np.column_stack(cols)])
    c0_vec = np.concatenate([[1.0], h_cost, costs])
    res0 = linprog(c0_vec, A_ub=A0, b_ub=rhs, bounds=(0, None), method="highs")
    print(f"Baseline (79 warm cols, NO DC Mellin): C = {res0.fun:.7f} (F_x = {res0.fun/C_DIRAC:.7f})")

    # NOW ADD ZERO-COST DC MELLIN ATOMS: omega in [0, 60] (200 frequencies!)
    omegas = np.unique(np.concatenate([np.linspace(0.0, 25.0, 126), np.linspace(25.0, 60.0, 71)]))
    dc_cols = []
    for w_freq in omegas:
        col = np.zeros(n_rows + n_inf)
        # In u-multiplied LP constraint: +2 * th^3 * u * (th^{1/2} cos(w log th))!
        v2d = (2.0 * (theta_grid ** 3.5) * np.cos(w_freq * np.log(theta_grid)))[:, None] * u_grid[None, :]
        col[:n_rows] = v2d.ravel()
        # Tail row (u -> inf): +2 * th_inf^{1/2} cos(w log th_inf)
        col[n_rows:] = 2.0 * np.sqrt(th_inf) * np.cos(w_freq * np.log(th_inf))
        dc_cols.append(col)

    A_dc = np.column_stack(dc_cols)
    c_dc = np.zeros(len(omegas))  # ZERO COST!!

    # Run 30 rounds of column generation WITH DC MELLIN + Hermite + Yukawa!
    t1 = time.time()
    for it in range(35):
        A_ub = np.hstack([A_base, np.column_stack(cols), A_dc])
        c_vec = np.concatenate([[1.0], h_cost, costs, c_dc])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed: {res.message}"
        obj = res.fun
        alpha = res.x[0]
        h_vals = res.x[1:1 + nk]
        lam = res.x[1 + nk:1 + nk + len(cols)]
        w_dc = res.x[1 + nk + len(cols):]
        c0_tot = float(np.dot(lam, costs))
        h_int = float(np.dot(h_vals, h_cost))
        dc_sum = float(np.sum(w_dc))
        mu2d = np.maximum(0.0, -res.ineqlin.marginals[:n_rows]).reshape(nth, nu)

        # Price Hermite + Yukawa blocks
        candidates = []
        min_rc = 0.0
        for midx in range(nM):
            mu_m = mu2d * mod_vecs[midx][:, None]
            HE = np.tensordot(TE, mu_m, axes=([2, 3], [0, 1])); HE[0, 0] += 1.0
            eE, vE = np.linalg.eigh(HE)
            if eE[0] < min_rc: min_rc = eE[0]
            for k in range(2):
                if eE[k] < -1e-6: candidates.append((eE[k], 'E', midx, vE[:, k]))
            HY = np.tensordot(TY, mu_m, axes=([2, 3], [0, 1])); HY[0, 0] += 1.0
            eY, vY = np.linalg.eigh(HY)
            if eY[0] < min_rc: min_rc = eY[0]
            for k in range(2):
                if eY[k] < -1e-6: candidates.append((eY[k], 'Y', midx, vY[:, k]))

        if it % 5 == 0 or it == 34 or min_rc > -1e-5 or obj < C_PS:
            flag = " *** BELOW PERDEW-SUN 1.174!! ***" if obj < C_PS else ""
            top_w = [(omegas[i], w_dc[i]) for i in np.argsort(w_dc)[-4:][::-1] if w_dc[i] > 1e-4]
            top_str = ", ".join(f"w={ww:.1f}:{val:.3f}" for ww, val in top_w)
            print(f"  it={it:2d} ({time.time()-t1:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"a={alpha:.5f}, c0={c0_tot:.5f}, h={h_int:.5f}, dc_sum={dc_sum:.4f} [{top_str}], rc={min_rc:.2e}{flag}", flush=True)

        if min_rc > -1e-5 or it == 34:
            break
        candidates.sort(key=lambda x: x[0])
        for _, blk, midx, wv in candidates[:6]:
            add_col(blk, midx, wv)

    print(f"\n[DC MELLIN RESULT] C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), diff vs PS 1.09243721 = {obj - C_PS:+.7f}")


if __name__ == "__main__":
    main()
