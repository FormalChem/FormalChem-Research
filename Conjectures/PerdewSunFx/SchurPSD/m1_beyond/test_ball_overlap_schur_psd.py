#!/usr/bin/env python3
"""
BRAND-NEW COMPACTLY-SUPPORTED 3D BALL-OVERLAP SCHUR-PSD OPERATOR CONE!
Tests whether adding exact 3D ball features (Sf)(z) = v0 f(z)/a(z) + sum_j c_j int a(x)^2 1_{a(x)|x-z|<=R_j} f(x) dx
— whose kernel is the EXACT elementary piecewise-cubic 3D sphere intersection volume V(R_i, R_j/theta, u)
with SHARP compact support in real space (and oscillatory spherical Bessel j_1(kR)/(kR) in k-space!) —
breaks the 1.09354 wall toward Perdew-Sun C_PS = 1.0924372144 (F_x = 1.174)!

Exact kernel of F = S^* S >= 0 at a(x) = 1, a(y) = theta, |x-y| = u:
  - Diagonal delta: c_0 = v_0^2
  - Cross (v_0, c_j): v_0 c_j * [ (1/theta) * 1_{u <= R_j} + theta^2 * 1_{theta*u <= R_j} ]
  - Pair (c_i, c_j):  c_i c_j * theta^2 * V(R_i, R_j / theta, u)
    where V(r1, r2, r) = volume of B(0, r1) intersect B(r e_1, r2):
      * 0 if r >= r1 + r2
      * (4 pi / 3) min(r1, r2)^3 if r <= |r1 - r2|
      * pi (r1 + r2 - r)^2 (r^2 + 2 r (r1 + r2) - 3 (r1 - r2)^2) / (12 r) otherwise!

MANDATORY SANITY CHECKS:
  1. 3D non-uniform cloud PSD assertion for V(R_i/a_p, R_j/a_q, |x_p-x_q|) * a_p^2 a_q^2!
  2. Exact comparison of V(R_i, R_j/theta, u) against 3D Fourier integral of spherical Bessel functions!
  3. Combined with our task-427 Mellin-modulated Hermite + Yukawa solution (warm-started from 1.0935937)!
"""
import math
import time
import numpy as np
from scipy.optimize import linprog
from scipy.integrate import quad

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.0918171858


def sphere_overlap(r1, r2, r):
    """Exact 3D intersection volume of spheres of radii r1, r2 at center distance r (vectorized in r)."""
    r = np.asarray(r, dtype=np.float64)
    out = np.zeros_like(r)
    rmin = min(r1, r2)
    diff = abs(r1 - r2)
    s = r1 + r2
    inside = r <= diff
    if np.any(inside):
        out[inside] = (4.0 * math.pi / 3.0) * (rmin ** 3)
    mid = (~inside) & (r < s)
    if np.any(mid):
        rm = r[mid]
        d = s - rm
        out[mid] = (math.pi / 12.0) * (d * d) * (rm * rm + 2.0 * rm * s - 3.0 * diff * diff) / rm
    return out


def assert_ball_kernel():
    # 1. Compare sphere_overlap against Fourier integral of ball indicator FT:
    #    FT(1_{|x|<=R})(k) = 4 pi (sin(kR) - kR cos(kR)) / k^3
    #    V(R1, R2/th, u) * th^2 = (1/th) * int_0^inf (k^2 dk / 2pi^2) [FT(1_{R1})(k)] * [th^3 FT(1_{R2})(k/th)] * sinc(ku)
    #    Wait: check scaling! int a(x)^2 1_{a(x)|x-z|<=R1} a(y)^2 1_{a(y)|y-z|<=R2} dz at a(x)=1, a(y)=th:
    #      = th^2 * V(R1, R2/th, u)!
    #    And FT(a(x)^2 1_{a(x)|r|<=R1})(k) = a(x)^(-1) * FT(1_{R1})(k / a(x))!
    #    So at a(x)=1, a(y)=th: (1 / th) * int_0^inf (k^2 dk / 2pi^2) FT(1_{R1})(k) * FT(1_{R2})(k/th) * sinc(k u)!
    def ft_ball(R, k):
        x = k * R
        if x < 1e-4:
            return (4.0 * math.pi / 3.0) * (R ** 3) * (1.0 - x * x / 10.0)
        return 4.0 * math.pi * (math.sin(x) - x * math.cos(x)) / (k ** 3)

    for (R1, R2, th, u) in [(0.8, 1.1, 0.65, 0.9), (0.5, 0.7, 0.4, 1.5), (1.2, 0.6, 0.85, 0.3)]:
        val = (th ** 2) * sphere_overlap(R1, R2 / th, np.array([u]))[0]
        ref, _ = quad(
            lambda k: (1.0 / th) * (k**2 / (2.0 * math.pi**2)) * ft_ball(R1, k) * ft_ball(R2, k / th) * (math.sin(k * u) / (k * u)),
            0.0, 200.0, limit=400
        )
        assert abs(val - ref) / max(1.0, abs(val)) < 1e-4, f"Ball Fourier mismatch: {val} vs {ref}"

    # 2. 3D non-uniform cloud PSD assertion!
    rng = np.random.default_rng(101)
    P = 20
    pts = rng.normal(size=(P, 3))
    sc = np.exp(rng.uniform(-0.8, 0.8, size=P))
    Rs = [0.25, 0.55, 0.95, 1.4]
    cs = rng.normal(size=len(Rs))
    K = np.zeros((P, P))
    for i in range(P):
        for j in range(P):
            ap, aq = sc[i], sc[j]
            r = np.linalg.norm(pts[i] - pts[j])
            val = 0.0
            for a_i, R1 in enumerate(Rs):
                for b_i, R2 in enumerate(Rs):
                    val += cs[a_i] * cs[b_i] * (ap ** 2) * (aq ** 2) * sphere_overlap(R1 / ap, R2 / aq, np.array([r]))[0]
            K[i, j] = val
    me = float(np.linalg.eigvalsh(K)[0])
    assert me >= -1e-10 * max(1.0, np.max(np.abs(K))), f"3D cloud Ball PSD FAILED: {me}"
    print(f"  [PASS] 3D Ball-Overlap Schur-PSD verified against Fourier integral & 3D cloud PSD (min_eig={me:.2e})!")


def main():
    assert_ball_kernel()
    t0 = time.time()
    # Warm-start from task-427 (C = 1.0936059) and ADD the new 3D Ball-Overlap PSD block (both base + Mellin modulated)!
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

    # Import helpers from continue_mellin_mod
    import sys
    sys.path.insert(0, "attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond")
    from continue_mellin_mod import hermite_kernel_elem, hermite_delta_cross, yukawa_kernel_elem_u, yukawa_delta_cross_u

    mod_names = old_mods  # 8 modulations matching task-427
    def eval_m(name):
        if name == "base": return np.ones(nth)
        if name.startswith("cos"): return np.cos(float(name[3:]) * np.log(theta_grid))
        if name.startswith("gau"): return np.exp(-float(name[3:]) * (np.log(theta_grid) ** 2))
    mod_vecs = [eval_m(nm) for nm in mod_names]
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
    rhs = np.zeros(n_rows)
    A_base = np.zeros((n_rows, 1 + nk))
    for i, th in enumerate(theta_grid):
        r0, r1 = i * nu, (i + 1) * nu
        rhs[r0:r1] = -(th ** 3)
        A_base[r0:r1, 0] = -(th ** 3) * (1.0 + th) * u_grid
        A_base[r0:r1, 1:] = -(H_u + (th ** 6) * H_tu[i])

    # Reconstruct task-427's warm-start columns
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

    # BRAND NEW: 3D Ball-Overlap PSD Block TB (Delta + 40 ball radii R in [0.02, 2.0])!
    R_balls = np.unique(np.concatenate([
        np.geomspace(0.02, 0.25, 12),
        np.linspace(0.25, 1.60, 28),
    ]))
    nB = len(R_balls); dB = nB + 1
    # Normalize each ball indicator by sqrt(|B_R|) = sqrt(4 pi R^3 / 3)
    normB = np.sqrt((4.0 * math.pi / 3.0) * (R_balls ** 3))

    TB = np.zeros((dB, dB, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        wf = 2.0 * (th ** 3) * u_grid
        for a_i, R in enumerate(R_balls):
            cross = ((u_grid <= R).astype(float) / th + (th * th) * ((th * u_grid) <= R).astype(float))
            v = cross * wf / normB[a_i]
            TB[0, 1 + a_i, i] = 0.5 * v; TB[1 + a_i, 0, i] = 0.5 * v
        for a_i, R1 in enumerate(R_balls):
            for b_i, R2 in enumerate(R_balls):
                ov = (th * th) * sphere_overlap(R1, R2 / th, u_grid)
                TB[1 + a_i, 1 + b_i, i] = ov * wf / (normB[a_i] * normB[b_i])
    TB = 0.5 * (TB + TB.transpose(1, 0, 2, 3))

    print(f"Precomp (including {nB} 3D Ball-Overlap features!) done in {time.time()-t0:.1f}s!", flush=True)

    cols, costs, meta = [], [], []
    def add_col(blk, midx, w):
        T = TE if blk == 'E' else (TY if blk == 'Y' else TB)
        v2d = np.einsum('i,ijtu,j->tu', w, T, w)
        cols.append((v2d * mod_vecs[midx][:, None]).ravel())
        costs.append(float(w[0] ** 2))
        meta.append((blk, midx, w.copy()))

    # Warm-start from task-427
    for midx in range(nM):
        e1, V1 = np.linalg.eigh(ME_old[midx])
        for k in np.where(e1 > 1e-11)[0]: add_col('E', midx, V1[:, k])
        e2, V2 = np.linalg.eigh(MY_old[midx])
        for k in np.where(e2 > 1e-11)[0]: add_col('Y', midx, V2[:, k])

    print(f"=== TESTING 3D BALL-OVERLAP SCHUR-PSD STARTING FROM 1.0935937 ({len(cols)} warm cols) ===", flush=True)
    t1 = time.time()
    for it in range(50):
        A_ub = np.hstack([A_base, np.column_stack(cols)])
        c_vec = np.concatenate([[1.0], h_cost, costs])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed: {res.message}"
        obj = res.fun; alpha = res.x[0]; h_vals = res.x[1:1 + nk]; lam = res.x[1 + nk:]
        c0_tot = float(np.dot(lam, costs)); h_int = float(np.dot(h_vals, h_cost))
        mu2d = np.maximum(0.0, -res.ineqlin.marginals).reshape(nth, nu)

        candidates = []
        min_rcB = 0.0; best_B = ""
        min_rcAll = 0.0; best_All = ""
        for midx, mn in enumerate(mod_names):
            mu_m = mu2d * mod_vecs[midx][:, None]
            HB = np.tensordot(TB, mu_m, axes=([2, 3], [0, 1])); HB[0, 0] += 1.0
            eB, vB = np.linalg.eigh(HB)
            if eB[0] < min_rcB: min_rcB = eB[0]; best_B = f"B:{mn}"
            if eB[0] < min_rcAll: min_rcAll = eB[0]; best_All = f"B:{mn}"
            for k in range(3):
                if eB[k] < -1e-6: candidates.append((eB[k], 'B', midx, vB[:, k]))

            HE = np.tensordot(TE, mu_m, axes=([2, 3], [0, 1])); HE[0, 0] += 1.0
            eE, vE = np.linalg.eigh(HE)
            if eE[0] < min_rcAll: min_rcAll = eE[0]; best_All = f"E:{mn}"
            if eE[0] < -1e-6: candidates.append((eE[0], 'E', midx, vE[:, 0]))

        if it % 5 == 0 or it == 49 or min_rcAll > -5e-6 or obj < C_PS:
            flag = " *** BELOW PERDEW-SUN 1.174!! ***" if obj < C_PS else ""
            c0_ball = sum(lam[k] * costs[k] for k in range(len(lam)) if meta[k][0] == 'B')
            print(f"  it={it:2d} ({time.time()-t1:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"a={alpha:.5f}, c0={c0_tot:.5f} (ball_c0={c0_ball:.5f}), h={h_int:.5f}, "
                  f"rcB={min_rcB:.2e} ({best_B}), rcAll={min_rcAll:.2e} ({best_All}){flag}", flush=True)

        if min_rcAll > -5e-6 or it == 49:
            break
        candidates.sort(key=lambda x: x[0])
        for _, blk, midx, wv in candidates[:8]:
            add_col(blk, midx, wv)

    print(f"\n[3D BALL-OVERLAP RESULT] C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), diff vs PS 1.09243721 = {obj - C_PS:+.7f}")


if __name__ == "__main__":
    main()
