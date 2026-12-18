#!/usr/bin/env python3
"""
Test BRAND-NEW Infinite-Tail-Safe 3D Geometry-PSD Cone Q_geom[a] >= 0 (using 3D Poisson/Lorentzian-squared
kernel psi_a(k) = exp(-a |k|), whose 3D IFT is chi_a(r) = a / (pi^2 (r^2 + a^2)^2) with unit L^1 mass!)
combined with Schur-PSD F >= 0 (Delta + Hermite + Yukawa + Poisson)!

Exact closed-form formulas (100% verified against scipy.integrate.quad):
For psi_a(k) = exp(-a |k|), a > 0:
  1. Delta-Poisson cross term (at a(x)=1, a(y)=theta, r=u):
     (1/theta) * chi_a(u) + theta^2 * chi_a(theta * u)
     = (1/pi^2) * [ a / (theta * (u^2 + a^2)^2) + (a * theta^2) / ((theta*u)^2 + a^2)^2 ]
     = (1/pi^2) * [ a / (theta * (u^2 + a^2)^2) + a / (theta^2 * (u^2 + (a/theta)^2)^2) ]
     Multiplied by 2*theta^3:
     (2/pi^2) * [ theta^2 * a / (u^2 + a^2)^2 + theta * a / (u^2 + (a/theta)^2)^2 ].
  2. Poisson-Poisson pair term (at a(x)=1, a(y)=theta, r=u):
     (1/theta) * int_{R^3} exp(-(a + b/theta)|k|) e^{ik.u} dk/(2pi)^3
     = (1/theta) * (a + b/theta) / (pi^2 * (u^2 + (a + b/theta)^2)^2).
     Multiplied by 2*theta^3:
     (2/pi^2) * (theta^2 * a + theta * b) / (u^2 + (a + b/theta)^2)^2.

CRITICAL ASYMPTOTIC PROPERTY FOR 3D GEOMETRY-PSD (Branch 0: P = 0):
As u -> infinity, for ANY rank-1 vector w = (v0, c_1, ..., c_M) with S = sum_j c_j:
  2*theta^3 * K_geom(1, theta, u)
    ~ (2 / pi^2) * u^(-4) * [ theta^2 * (sum c_i a_i) * (v0 + S) + theta * (sum c_j a_j) * (v0 + S) ]
    = (2 / pi^2) * u^(-4) * theta * (1 + theta) * (sum c_i a_i) * (v0 + S)!
Wait: even better, for a general PSD matrix M_geom = sum_l w_l w_l^T >= 0,
the exact u^(-4) tail coefficient at EVERY theta in (0, 1] is proportional to
  theta * (1 + theta) * sum_l (sum_i c_{l,i} a_i) * (v_{l,0} + sum_j c_{l,j})!
If this scalar is < 0, Branch 0 is STRICTLY NEGATIVE for all sufficiently large u UNIFORMLY for ALL theta in (0, 1]!
"""
import math
import time
import numpy as np
from scipy.optimize import linprog
from scipy.integrate import quad

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.0918171858


def poisson_delta_cross_2th3(a, th, u):
    return (2.0 / (math.pi ** 2)) * (
        (th * th * a) / ((u * u + a * a) ** 2)
        + (th * a) / ((u * u + (a / th) ** 2) ** 2)
    )


def poisson_pair_2th3(a, b, th, u):
    s = a + b / th
    return (2.0 / (math.pi ** 2)) * (th * th * a + th * b) / ((u * u + s * s) ** 2)


def assert_poisson():
    for (a, b, th, u) in [(0.7, 1.3, 0.55, 0.8), (2.5, 0.4, 0.25, 1.5)]:
        val = poisson_pair_2th3(a, b, th, u) / (2.0 * th**3)
        ref, _ = quad(
            lambda k: (1.0 / th) * (k**2 / (2.0 * math.pi**2)) * math.exp(-(a + b / th) * k) * math.sin(k * u) / (k * u),
            0.0, np.inf, epsabs=1e-13, epsrel=1e-12, limit=200
        )
        assert abs(val - ref) / max(1.0, abs(ref)) < 1e-10, f"Poisson pair mismatch: {val} vs {ref}"

        vc = poisson_delta_cross_2th3(a, th, u) / (2.0 * th**3)
        r1, _ = quad(lambda k: (1.0/th)*(k**2/(2*math.pi**2))*math.exp(-a*k)*math.sin(k*u)/(k*u), 0, np.inf, limit=200)
        r2, _ = quad(lambda k: (1.0/th)*(k**2/(2*math.pi**2))*math.exp(-(a/th)*k)*math.sin(k*u)/(k*u), 0, np.inf, limit=200)
        assert abs(vc - (r1 + r2)) / max(1.0, abs(vc)) < 1e-10, f"Poisson cross mismatch: {vc} vs {r1+r2}"
    print("  [PASS] Poisson/Lorentzian-squared exact formulas verified against scipy.integrate.quad!")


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


def run_ablation(enable_geom=True):
    """
    Compare:
      enable_geom=False: Schur-PSD only (Hermite + Poisson)
      enable_geom=True:  Schur-PSD + Infinite-Tail-Safe 3D Geometry-PSD (BOTH Branch 1 and Branch 0!)
    """
    tag = "SCHUR-PSD + 3D GEOMETRY-PSD (Branch 1 & Branch 0)" if enable_geom else "SCHUR-PSD ONLY (Hermite + Poisson)"
    print(f"\n=== {tag} ===")
    theta_grid = np.unique(np.concatenate([
        np.array([0.02, 0.06, 0.12, 0.2, 0.3]),
        np.linspace(0.35, 0.95, 13),
        np.array([0.98, 1.0]),
    ]))
    u_knots = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-4, 0.04, 18),
        np.linspace(0.04, 0.4, 28),
        np.linspace(0.4, 1.8, 36),
        np.linspace(1.8, 3.5, 12),
    ]))
    u_grid = u_knots.copy()
    nth, nu, nk = len(theta_grid), len(u_grid), len(u_knots)
    n1 = nth * nu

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

    # Branch 1 (rows 0..n1-1):
    #   -alpha * th^3*(1+th)*u - h(u) - th^6 h(th u) + 2*th^3*u*(F_reg + K_geom) <= -th^3
    # Branch 0 (rows n1..2*n1-1, only if enable_geom):
    #   - h(u) - th^6 h(th u) + 2*th^3*u*K_geom <= 0
    # Plus 1 tail-safety row (if enable_geom):
    #   tail_coeff(K_geom) <= 0  (guarantees K_geom(1, th, u) <= 0 as u -> inf for ALL th in (0, 1]!)
    n_rows = (2 * n1 + 1) if enable_geom else n1
    rhs = np.zeros(n_rows)
    A_base = np.zeros((n_rows, 1 + nk))
    for i, th in enumerate(theta_grid):
        r0, r1 = i * nu, (i + 1) * nu
        rhs[r0:r1] = -(th ** 3)
        A_base[r0:r1, 0] = -(th ** 3) * (1.0 + th) * u_grid
        A_base[r0:r1, 1:] = -(H_u + (th ** 6) * H_tu[i])
        if enable_geom:
            b0, b1 = n1 + r0, n1 + r1
            rhs[b0:b1] = 0.0
            A_base[b0:b1, 1:] = -(H_u + (th ** 6) * H_tu[i])

    # Basis for Schur-PSD F: Delta + 16 widths x (m=0, 1, 2) = 49
    p_even = np.geomspace(0.06, 400.0, 16)
    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2)]
    nE = len(even_pairs)
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])

    # Basis for Poisson (used in BOTH F and Q_geom!): 24 widths a in [0.02, 10.0]
    a_pois = np.geomspace(0.02, 10.0, 24)
    nP = len(a_pois)
    normP = np.array([math.sqrt(1.0 / (4.0 * math.pi**2 * a**3)) for a in a_pois])  # ||exp(-a|k|)||_2

    u_rep = np.tile(u_grid, nth)
    th3_rep = np.repeat(2.0 * (theta_grid ** 3), nu)
    w_fac = th3_rep * u_rep

    TE = np.zeros((nE + 1, nE + 1, n1))
    for a_i, (p, m) in enumerate(even_pairs):
        vec = np.concatenate([hermite_delta_cross(p, m, th, u_grid) for th in theta_grid]) * w_fac / normE[a_i]
        TE[0, 1 + a_i] = 0.5 * vec; TE[1 + a_i, 0] = 0.5 * vec
    for a_i, (p, m1) in enumerate(even_pairs):
        for b_i, (q, m2) in enumerate(even_pairs):
            TE[1 + a_i, 1 + b_i] = np.concatenate([hermite_kernel_elem(p, m1, q, m2, th, u_grid) for th in theta_grid]) * w_fac / (normE[a_i] * normE[b_i])
    TE = 0.5 * (TE + TE.transpose(1, 0, 2))

    TP = np.zeros((nP + 1, nP + 1, n1))
    for a_i, a in enumerate(a_pois):
        vec = np.concatenate([poisson_delta_cross_2th3(a, th, u_grid) for th in theta_grid]) * u_rep / normP[a_i]
        TP[0, 1 + a_i] = 0.5 * vec; TP[1 + a_i, 0] = 0.5 * vec
    for a_i, a in enumerate(a_pois):
        for b_i, b in enumerate(a_pois):
            TP[1 + a_i, 1 + b_i] = np.concatenate([poisson_pair_2th3(a, b, th, u_grid) for th in theta_grid]) * u_rep / (normP[a_i] * normP[b_i])
    TP = 0.5 * (TP + TP.transpose(1, 0, 2))

    # Tail matrix for Poisson Q_geom:
    # tail_coeff(w) = (sum_i (w[1+i]/normP[i]) * a_i) * (w[0] + sum_j (w[1+j]/normP[j])) <= 0!
    a_s = a_pois / normP
    one_s = 1.0 / normP
    T_tail = np.zeros((nP + 1, nP + 1))
    T_tail[0, 1:] = 0.5 * a_s
    T_tail[1:, 0] = 0.5 * a_s
    T_tail[1:, 1:] = 0.5 * (np.outer(a_s, one_s) + np.outer(one_s, a_s))

    cols, costs, meta = [], [], []
    def add_col(blk, w):
        if blk == 'E':
            v1 = np.einsum('i,ijk,j->k', w, TE, w)
            v = np.concatenate([v1, np.zeros(n1 + 1)]) if enable_geom else v1
            c = float(w[0] ** 2)
        elif blk == 'PF':
            v1 = np.einsum('i,ijk,j->k', w, TP, w)
            v = np.concatenate([v1, np.zeros(n1 + 1)]) if enable_geom else v1
            c = float(w[0] ** 2)
        elif blk == 'PG':
            v1 = np.einsum('i,ijk,j->k', w, TP, w)
            vt = float(w @ (T_tail @ w))
            v = np.concatenate([v1, v1, [vt]])
            c = float(w[0] ** 2)
        cols.append(v); costs.append(c); meta.append((blk, w.copy()))

    w0 = np.zeros(nE + 1); w0[0] = 1.0; add_col('E', w0)
    for i in range(0, nE, 4):
        w = np.zeros(nE + 1); w[0] = 0.4; w[1 + i] = -0.8; add_col('E', w)
    for i in range(0, nP, 3):
        w = np.zeros(nP + 1); w[0] = 0.5; w[1 + i] = -0.5 * normP[i]; add_col('PF', w)
        if enable_geom:
            w2 = np.zeros(nP + 1); w2[0] = 1.05; w2[1 + i] = -1.0 * normP[i]; add_col('PG', w2)

    t0 = time.time()
    for it in range(70):
        A_ub = np.hstack([A_base, np.column_stack(cols)])
        c_vec = np.concatenate([[1.0], h_cost, costs])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed: {res.message}"
        obj = res.fun
        alpha = res.x[0]
        h_vals = res.x[1:1 + nk]
        lam = res.x[1 + nk:]
        c0_tot = float(np.dot(lam, costs))
        h_int = float(np.dot(h_vals, h_cost))
        c0_geom = sum(lam[k] * costs[k] for k in range(len(cols)) if meta[k][0] == 'PG')

        mu = np.maximum(0.0, -res.ineqlin.marginals)
        mu1 = mu[:n1]
        HE = np.tensordot(TE, mu1, axes=([2], [0])); HE[0, 0] += 1.0
        HPF = np.tensordot(TP, mu1, axes=([2], [0])); HPF[0, 0] += 1.0
        eE, vE = np.linalg.eigh(HE)
        ePF, vPF = np.linalg.eigh(HPF)
        rc_list = [eE[0], ePF[0]]
        if enable_geom:
            mu0 = mu[n1:2 * n1]
            mu_tail = mu[2 * n1]
            HPG = np.tensordot(TP, mu1 + mu0, axes=([2], [0])) + mu_tail * T_tail
            HPG[0, 0] += 1.0
            ePG, vPG = np.linalg.eigh(HPG)
            rc_list.append(ePG[0])

        min_rc = min(rc_list)
        if it % 10 == 0 or it == 69 or min_rc > -2e-6:
            g_str = f", c0_geom={c0_geom:.5f}, rcPG={ePG[0]:.2e}" if enable_geom else ""
            print(f"  it={it:2d} ({time.time()-t0:4.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"alpha={alpha:.5f}, c0={c0_tot:.5f}, h_int={h_int:.5f}{g_str}, rc(E,PF)=({eE[0]:.2e},{ePF[0]:.2e})",
                  flush=True)

        if min_rc > -2e-6:
            break

        for blk, evals, evecs in ([('E', eE, vE), ('PF', ePF, vPF), ('PG', ePG, vPG)] if enable_geom else [('E', eE, vE), ('PF', ePF, vPF)]):
            for k in range(min(3, len(evals))):
                if evals[k] < -1e-6:
                    add_col(blk, evecs[:, k])

    return obj


if __name__ == "__main__":
    assert_poisson()
    c_no = run_ablation(enable_geom=False)
    c_yes = run_ablation(enable_geom=True)
    print(f"\n=== ABLATION RESULT ===")
    print(f"Without 3D Geometry-PSD: C = {c_no:.7f} (F_x = {c_no/C_DIRAC:.7f})")
    print(f"With    3D Geometry-PSD: C = {c_yes:.7f} (F_x = {c_yes/C_DIRAC:.7f})")
    print(f"Improvement from 3D Geometry-PSD: {c_yes - c_no:+.7f}")
