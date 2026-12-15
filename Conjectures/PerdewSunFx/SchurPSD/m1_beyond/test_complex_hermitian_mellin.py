#!/usr/bin/env python3
"""
COMPLEX HERMITIAN MELLIN-MODULATED SCHUR-PSD BREAKTHROUGH TEST!

Key mathematical discovery:
Previous real symmetric solvers threw away the ENTIRE skew-symmetric pair tensor
    T_asym(1, theta, u) = (1/2) (T(1, theta, u) - T(1, theta, u)^T)
which vanishes at theta=1 and couples directly with sin(omega * log(theta)) inside
a COMPLEX HERMITIAN PSD matrix M = M_R + i M_I >= 0!

Exact Hermitian quadratic form for ANY complex vector z in C^d and frequency omega >= 0:
    F_reg(z; 1, theta, u) = z^H [ cos(omega * log theta) * T_sym(1, theta, u)
                                - i * sin(omega * log theta) * T_asym(1, theta, u) ] z,
with diagonal delta cost c_0 = |z_0|^2!
Notice:
  - T_{0, b}(1, theta, u) = theta^2 * psi_hat_b(theta * u)
  - T_{a, 0}(1, theta, u) = (1/theta) * psi_hat_a(u)
  - T_{a, b}(1, theta, u) = hermite_kernel_elem(p_a, m_a, p_b, m_b, theta, u)
  - T_asym(1, theta, u) = (1/2) (T - T^T) is REAL SKEW-SYMMETRIC, so -i * T_asym is HERMITIAN!
  - We run a MANDATORY 3D non-uniform cloud PSD assertion BEFORE solving!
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


def hermite_psi_hat(p, m, r):
    z = p * r * r
    return ((p / math.pi) ** 1.5) * np.exp(-z) * laguerre_half_fact(m, z)


def yukawa_kernel_elem_u(a, b, theta, u):
    bt = b * theta
    u = np.asarray(u, dtype=np.float64)
    if abs(a - bt) < 1e-8 * max(a, bt):
        return (1.0 / theta) * (a ** 3 / (8.0 * math.pi)) * u * np.exp(-a * u)
    lo, hi = (a, bt) if a < bt else (bt, a)
    num = np.exp(-lo * u) * (-np.expm1(-(hi - lo) * u))
    return (1.0 / theta) * (a * a * bt * bt) / (4.0 * math.pi * (hi + lo) * (hi - lo)) * num


def assert_complex_3d_cloud_psd(even_pairs, normE):
    """MANDATORY 3D non-uniform cloud PSD assertion for complex Hermitian Mellin-modulated kernel!"""
    rng = np.random.default_rng(777)
    P = 22
    pts = rng.normal(size=(P, 3))
    sc = np.exp(rng.uniform(-0.9, 0.9, size=P))
    pairs = even_pairs[:9]
    nP = len(pairs)
    nE = normE[:9]
    # Random complex vector z (regular part, z0 = 0 for clean finite-point kernel check)
    z = rng.normal(size=nP) + 1j * rng.normal(size=nP)
    for omega in [0.0, 1.5, 4.0, 9.0]:
        K = np.zeros((P, P), dtype=np.float64)
        for i in range(P):
            for j in range(P):
                ap, aq = sc[i], sc[j]
                r = np.linalg.norm(pts[i] - pts[j])
                # Direct evaluation at (ap, aq): swap if ap < aq and track sign of log(ap/aq)!
                swapped = False
                if ap < aq:
                    ap, aq = aq, ap
                    swapped = True
                th = aq / ap
                u = ap * r
                # Unsymmetrized matrix T_{a, b}(1, th, u)
                T = np.zeros((nP, nP), dtype=np.float64)
                for a_i, (p, m1) in enumerate(pairs):
                    for b_i, (q, m2) in enumerate(pairs):
                        T[a_i, b_i] = hermite_kernel_elem(p, m1, q, m2, th, np.array([u]))[0] / (nE[a_i] * nE[b_i])
                T_sym = 0.5 * (T + T.T)
                T_asym = 0.5 * (T - T.T)
                # Note: swapping (x, y) flips both log(ap/aq) -> -log(ap/aq) AND T -> T^T (so T_asym -> -T_asym),
                # leaving sin(omega log th) * T_asym INVARIANT!
                H_eff = math.cos(omega * math.log(th)) * T_sym - 1j * math.sin(omega * math.log(th)) * T_asym
                val = float(np.real(np.vdot(z, H_eff @ z)))
                K[i, j] = ap * val
        me = float(np.linalg.eigvalsh(K)[0])
        assert me >= -1e-10 * max(1.0, np.max(np.abs(K))), f"Complex Hermitian 3D cloud PSD FAILED at omega={omega}: {me}"
    print("  [PASS] Mandatory 3D non-uniform cloud PSD verified for COMPLEX HERMITIAN (cos*T_sym - i*sin*T_asym)!")


def main():
    t0 = time.time()
    p_even = np.geomspace(0.05, 800.0, 18)
    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2)]
    nE = len(even_pairs)
    dE = nE + 1
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])

    assert_complex_3d_cloud_psd(even_pairs, normE)

    a_yuk = np.geomspace(0.15, 500.0, 28)
    nY = len(a_yuk)
    dY = nY + 1
    normY = np.array([math.sqrt(a**3 / (8.0 * math.pi)) for a in a_yuk])

    theta_grid = np.unique(np.concatenate([
        np.array([0.01, 0.03, 0.07, 0.12, 0.18, 0.25]),
        np.linspace(0.30, 0.96, 23),
        np.array([0.985, 1.0]),
    ]))
    u_knots = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-4, 0.03, 18),
        np.linspace(0.03, 0.35, 30),
        np.linspace(0.35, 1.6, 38),
        np.linspace(1.6, 2.8, 10),
    ]))
    u_grid = u_knots.copy()
    nth, nu, nk = len(theta_grid), len(u_grid), len(u_knots)
    n_rows = nth * nu

    # Frequencies omega for Complex Hermitian blocks:
    # omega = 0 is purely real symmetric; omega > 0 has BOTH cos(w log th)*T_sym AND -i*sin(w log th)*T_asym!
    omegas = [0.0, 0.8, 1.6, 2.8, 4.5, 7.0]
    # Also include real Gaussian-Mellin modulations (purely symmetric)
    betas = [0.4, 1.5]
    nO = len(omegas)
    nB = len(betas)

    print(f"\n=== COMPLEX HERMITIAN MELLIN-MODULATED SCHUR-PSD TEST ===")
    print(f"Grid: {nth}x{nu}={n_rows}, nk={nk}, Complex omegas={omegas}, Gauss betas={betas}")
    print(f"Basis: dE={dE}, dY={dY}")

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

    # Precompute UNSYMMETRIZED TE and TY, then split into sym and asym!
    TE_raw = np.zeros((dE, dE, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        wf = 2.0 * (th ** 3) * u_grid
        for a_i, (p, m) in enumerate(even_pairs):
            # T_{0, 1+a} = th^2 * psi_hat(th * u);  T_{1+a, 0} = (1/th) * psi_hat(u)
            TE_raw[0, 1 + a_i, i] = (th * th) * hermite_psi_hat(p, m, th * u_grid) * wf / normE[a_i]
            TE_raw[1 + a_i, 0, i] = (1.0 / th) * hermite_psi_hat(p, m, u_grid) * wf / normE[a_i]
        for a_i, (p, m1) in enumerate(even_pairs):
            for b_i, (q, m2) in enumerate(even_pairs):
                TE_raw[1 + a_i, 1 + b_i, i] = hermite_kernel_elem(p, m1, q, m2, th, u_grid) * wf / (normE[a_i] * normE[b_i])
    TE_sym = 0.5 * (TE_raw + TE_raw.transpose(1, 0, 2, 3))
    TE_asym = 0.5 * (TE_raw - TE_raw.transpose(1, 0, 2, 3))

    TY_raw = np.zeros((dY, dY, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        t3 = 2.0 * (th ** 3)
        for a_i, a in enumerate(a_yuk):
            # u * th^2 * [a^2/(4pi th u) exp(-a th u)] = (a^2 / 4pi) * th * exp(-a th u)
            # u * (1/th) * [a^2/(4pi u) exp(-a u)] = (a^2 / 4pi) * (1/th) * exp(-a u)
            TY_raw[0, 1 + a_i, i] = (a * a / (4.0 * math.pi)) * th * np.exp(-a * th * u_grid) * t3 / normY[a_i]
            TY_raw[1 + a_i, 0, i] = (a * a / (4.0 * math.pi)) * (1.0 / th) * np.exp(-a * u_grid) * t3 / normY[a_i]
        for a_i, a in enumerate(a_yuk):
            for b_i, b in enumerate(a_yuk):
                TY_raw[1 + a_i, 1 + b_i, i] = yukawa_kernel_elem_u(a, b, th, u_grid) * t3 / (normY[a_i] * normY[b_i])
    TY_sym = 0.5 * (TY_raw + TY_raw.transpose(1, 0, 2, 3))
    TY_asym = 0.5 * (TY_raw - TY_raw.transpose(1, 0, 2, 3))
    print(f"Precomp done in {time.time()-t0:.1f}s! max|TE_asym|={np.max(np.abs(TE_asym)):.3e}, max|TY_asym|={np.max(np.abs(TY_asym)):.3e}", flush=True)

    cos_tab = [np.cos(w * np.log(theta_grid)) for w in omegas]
    sin_tab = [np.sin(w * np.log(theta_grid)) for w in omegas]
    gau_tab = [np.exp(-b * (np.log(theta_grid) ** 2)) for b in betas]

    cols, costs, meta = [], [], []
    def add_col(blk, kind, idx, z):
        # z is complex vector (or real for kind=='G' or omega==0)
        M_herm = np.outer(np.conj(z), z)  # z^H T z = sum_{i,j} conj(z_i) z_j T_{ij} = <M_herm, T>!
        M_re = np.real(M_herm)
        M_im = np.imag(M_herm)  # skew-symmetric!
        Ts = TE_sym if blk == 'E' else TY_sym
        Ta = TE_asym if blk == 'E' else TY_asym
        if kind == 'O':
            # Re(z^H [cos*Ts - i*sin*Ta] z) = cos * <M_re, Ts> + sin * <M_im, Ta>!
            # CHECK SIGN!
            # z^H (-i Ta) z = sum conj(z_i) z_j (-i) Ta_{ij} = sum (M_re + i M_im)_{ij} (-i) Ta_{ij}
            # Real part = sum (+ M_im_{ij}) * Ta_{ij}!
            # Wait: double check! (a + i b)(-i) = b - i a => Re = +b = +M_im!
            v_sym = np.einsum('ij,ijtu->tu', M_re, Ts)
            if omegas[idx] == 0.0:
                v2d = v_sym
            else:
                v_asym = np.einsum('ij,ijtu->tu', M_im, Ta)
                v2d = cos_tab[idx][:, None] * v_sym + sin_tab[idx][:, None] * v_asym
        else:
            v2d = gau_tab[idx][:, None] * np.einsum('ij,ijtu->tu', M_re, Ts)
        cols.append(v2d.ravel())
        costs.append(float(np.abs(z[0]) ** 2))
        meta.append((blk, kind, idx, z.copy()))

    # Verify pricing sign consistency!
    rng_t = np.random.default_rng(11)
    zt = rng_t.normal(size=dE) + 1j * rng_t.normal(size=dE)
    mut = rng_t.uniform(size=(nth, nu))
    # Direct via add_col logic at omega=1.6 (idx=2)
    M_h = np.outer(np.conj(zt), zt)
    v_dir = float(np.sum(mut * (cos_tab[2][:, None] * np.einsum('ij,ijtu->tu', np.real(M_h), TE_sym)
                              + sin_tab[2][:, None] * np.einsum('ij,ijtu->tu', np.imag(M_h), TE_asym))))
    H_c = (np.tensordot(TE_sym, mut * cos_tab[2][:, None], axes=([2, 3], [0, 1]))
           - 1j * np.tensordot(TE_asym, mut * sin_tab[2][:, None], axes=([2, 3], [0, 1])))
    v_quad = float(np.real(np.vdot(zt, H_c @ zt)))
    assert abs(v_dir - v_quad) / max(1.0, abs(v_dir)) < 1e-12, f"Complex pricing sign mismatch: {v_dir} vs {v_quad}"
    print(f"  [PASS] Complex Hermitian pricing exact match ({abs(v_dir - v_quad):.2e})!", flush=True)

    # Seed
    w0 = np.zeros(dE, dtype=np.complex128); w0[0] = 1.0; add_col('E', 'O', 0, w0)
    for i in range(0, nE, 5):
        w = np.zeros(dE, dtype=np.complex128); w[0] = 0.4; w[1 + i] = -0.8; add_col('E', 'O', 0, w)
    for i in range(0, nY, 3):
        w = np.zeros(dY, dtype=np.complex128); w[0] = 0.4; w[1 + i] = -0.8; add_col('Y', 'O', 0, w)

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
        best_tag = ""

        # Price ALL complex Hermitian omega blocks + Gauss blocks!
        for oi, wval in enumerate(omegas):
            mu_c = mu2d * cos_tab[oi][:, None]
            HE = np.tensordot(TE_sym, mu_c, axes=([2, 3], [0, 1])).astype(np.complex128)
            HY = np.tensordot(TY_sym, mu_c, axes=([2, 3], [0, 1])).astype(np.complex128)
            if wval > 0.0:
                mu_s = mu2d * sin_tab[oi][:, None]
                HE = HE - 1j * np.tensordot(TE_asym, mu_s, axes=([2, 3], [0, 1]))
                HY = HY - 1j * np.tensordot(TY_asym, mu_s, axes=([2, 3], [0, 1]))
            HE[0, 0] += 1.0
            HY[0, 0] += 1.0
            eE, vE = np.linalg.eigh(HE)
            if eE[0] < min_rc: min_rc = eE[0]; best_tag = f"E:w={wval}"
            for k in range(2):
                if eE[k] < -1e-6:
                    candidates.append((eE[k], 'E', 'O', oi, vE[:, k]))
            eY, vY = np.linalg.eigh(HY)
            if eY[0] < min_rc: min_rc = eY[0]; best_tag = f"Y:w={wval}"
            if eY[0] < -1e-6:
                candidates.append((eY[0], 'Y', 'O', oi, vY[:, 0]))

        for bi, bval in enumerate(betas):
            mu_g = mu2d * gau_tab[bi][:, None]
            HE = np.tensordot(TE_sym, mu_g, axes=([2, 3], [0, 1])); HE[0, 0] += 1.0
            HY = np.tensordot(TY_sym, mu_g, axes=([2, 3], [0, 1])); HY[0, 0] += 1.0
            eE, vE = np.linalg.eigh(HE)
            if eE[0] < min_rc: min_rc = eE[0]; best_tag = f"E:g={bval}"
            if eE[0] < -1e-6:
                candidates.append((eE[0], 'E', 'G', bi, vE[:, 0].astype(np.complex128)))
            eY, vY = np.linalg.eigh(HY)
            if eY[0] < min_rc: min_rc = eY[0]; best_tag = f"Y:g={bval}"
            if eY[0] < -1e-6:
                candidates.append((eY[0], 'Y', 'G', bi, vY[:, 0].astype(np.complex128)))

        if it % 5 == 0 or it == 179 or min_rc > -3e-6 or obj < C_PS:
            flag = " *** BELOW PERDEW-SUN 1.174!! ***" if obj < C_PS else ""
            print(f"  it={it:3d} ({time.time()-t1:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"alpha={alpha:.5f}, c0={c0_tot:.5f} (a+c0={alpha+c0_tot:.5f}), h_int={h_int:.5f}, "
                  f"min_rc={min_rc:.2e} ({best_tag}), ncols={len(cols)}{flag}", flush=True)

        if min_rc > -3e-6 or it == 179:
            break

        # Gentle pruning if ncols > 420
        if len(cols) > 420 and it % 10 == 9:
            keep = set(np.where(lam > 1e-13)[0].tolist())
            for k in range(max(0, len(cols) - 100), len(cols)):
                keep.add(k)
            keep = sorted(keep)
            cols = [cols[k] for k in keep]; costs = [costs[k] for k in keep]; meta = [meta[k] for k in keep]

        candidates.sort(key=lambda x: x[0])
        for _, blk, kind, idx, zv in candidates[:6]:
            add_col(blk, kind, idx, zv)

    print(f"\n=== COMPLEX HERMITIAN SUMMARY ===")
    print(f"C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), diff vs PS 1.09243721 = {obj - C_PS:+.7f}, diff vs C1 = {obj - C1_SHARP:+.7f}")
    # Check how much weight went to imaginary/antisymmetric parts!
    im_weight = sum(lam[k] * float(np.linalg.norm(np.imag(meta[k][3]))) for k in range(len(lam)) if lam[k] > 1e-12)
    re_weight = sum(lam[k] * float(np.linalg.norm(np.real(meta[k][3]))) for k in range(len(lam)) if lam[k] > 1e-12)
    print(f"Active eigenvector norms: real={re_weight:.4f}, imag(antisym)={im_weight:.4f}")
    for oi, wval in enumerate(omegas):
        c0_o = sum(lam[k] * costs[k] for k in range(len(lam)) if meta[k][1] == 'O' and meta[k][2] == oi)
        tr_o = sum(lam[k] for k in range(len(lam)) if meta[k][1] == 'O' and meta[k][2] == oi)
        if tr_o > 1e-5:
            print(f"  omega={wval:4.1f}: lam_sum={tr_o:.4f}, c0={c0_o:.6f}")


if __name__ == "__main__":
    main()
