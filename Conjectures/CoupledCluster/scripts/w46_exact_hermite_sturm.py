"""
w46_exact_hermite_sturm.py --
1. Exact rational SymPy Cramer-resolvent + exact GCD deflation + exact Sturm sequence &
   exact algebraic Hermite matrix signature on the 7D spin-flip-even subspace of STO-3G
   linear H4 across R = 1.50, 1.75, 2.00, 2.25, 2.50, 3.00, 3.50, 4.00 a0 (ZERO circular
   root-finding, ZERO floating-point FFT artifacts!).
2. Exact solution-point sigma_min(Df_{k+1}(t_{k+1})) alongside center-point sigma_min(Df_{k+1}(t_k))
   for the 26-step BeH2 avoided-crossing tube.
"""
from __future__ import annotations
import json
import math
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as sp

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from cutB_bifurcation_and_uniqueness import (
    sto3g_h_integrals, run_rhf, build_spinorb_fock_and_eri, build_fci_matrix_from_integrals
)
from sqtools import apply_string


def exact_linear_h4_sturm_hermite(R_list, dec_digits: int = 10):
    """
    Build the exact 7D spin-flip-even CCD resolvent F(E) using exact rational arithmetic
    (quantized Hamiltonian to dec_digits decimal digits), deflate exact GCD(F, D) and
    exact GCD(F, P), and compute BOTH:
      - Exact Sturm real-root count via sp.count_roots (exact rational Sturm sequence!)
      - Exact algebraic Hermite matrix H_{ij} = s_{i+j} from Newton's identities (purely
        from polynomial coefficients, zero root-finding!) with 80-digit mpmath eigenvalues.
    """
    import mpmath as mp
    mp.mp.dps = 140
    E = sp.Symbol("E")
    rows = []
    scale_q = 10 ** dec_digits

    for R in R_list:
        coords = np.array([[0.0, 0.0, -1.5 * R], [0.0, 0.0, -0.5 * R],
                           [0.0, 0.0, 0.5 * R], [0.0, 0.0, 1.5 * R]])
        S, Hc, ERI, Enuc = sto3g_h_integrals(coords, np.ones(4))
        _, _, C = run_rhf(S, Hc, ERI, n_occ=2)
        h_so, g_so, _, _ = build_spinorb_fock_and_eri(Hc, ERI, C)
        H_fci, basis = build_fci_matrix_from_integrals(h_so, g_so, 4)
        ref = (0, 1, 2, 3); quad = (4, 5, 6, 7)
        idx_map = {det: k for k, det in enumerate(basis)}
        ridx, qidx = idx_map[ref], idx_map[quad]

        doubles = []
        for i in range(4):
            for j in range(i + 1, 4):
                for a in range(4, 8):
                    for b in range(a + 1, 8):
                        if (i % 2 + j % 2) != (a % 2 + b % 2):
                            continue
                        sgn, det = apply_string([("c", a), ("c", b), ("a", j), ("a", i)], ref)
                        doubles.append((idx_map[det], sgn, (a, b), (i, j), det))
        sym_d = [d_ for d_ in doubles if abs(H_fci[d_[0], ridx]) > 1e-12 or abs(H_fci[d_[0], qidx]) > 1e-12]
        m = len(sym_d)
        assert m == 10

        # Spin-flip involution (swap alpha <-> beta: p -> p ^ 1) on the 10 active doubles!
        det_to_k = {sym_d[k][4]: k for k in range(m)}
        P_flip = np.zeros((m, m))
        for k in range(m):
            det_k = sym_d[k][4]
            flipped = tuple(sorted(p ^ 1 for p in det_k))
            # Check exact sign under spin-flip of (T_k |ref>) -> T_{k'} |ref>
            # For Sz=0 4-electron determinants, verify via H_fci symmetry:
            # Find partner index k2
            k2 = det_to_k[flipped]
            # Relative sign from g_vec (since H_fci is spin-flip invariant and |ref> is spin-flip even!)
            # Check ratio g[k2]/g[k] when nonzero, else b[k2]/b[k]:
            gk = sym_d[k][1] * H_fci[sym_d[k][0], ridx]
            gk2 = sym_d[k2][1] * H_fci[sym_d[k2][0], ridx]
            bk = sym_d[k][1] * H_fci[sym_d[k][0], qidx]
            bk2 = sym_d[k2][1] * H_fci[sym_d[k2][0], qidx]
            if abs(gk) > 1e-10:
                sgn_f = 1.0 if (gk * gk2 > 0) else -1.0
            else:
                sgn_f = 1.0 if (bk * bk2 > 0) else -1.0
            P_flip[k2, k] = sgn_f

        # Build orthonormal basis of spin-flip-EVEN subspace (dim 7) with exact integer/sqrt(2) entries!
        # Even pairs: either fixed (k == k2, sgn_f == +1) or pair (k < k2) -> (e_k + sgn_f e_{k2})/sqrt(2)
        even_cols = []
        seen = set()
        for k in range(m):
            if k in seen:
                continue
            k2 = int(np.argmax(np.abs(P_flip[:, k])))
            sgn_f = P_flip[k2, k]
            if k == k2:
                if sgn_f > 0:
                    v = np.zeros(m); v[k] = 1.0
                    even_cols.append(v)
                seen.add(k)
            else:
                v = np.zeros(m); v[k] = 1.0 / math.sqrt(2.0); v[k2] = sgn_f / math.sqrt(2.0)
                even_cols.append(v)
                seen.add(k); seen.add(k2)
        U_even = np.column_stack(even_cols)  # 10 x 7
        assert U_even.shape == (10, 7)

        q_pairs = []
        for k in range(m):
            _, _, (ak, bk), (ik, jk), _ = sym_d[k]
            s1 = apply_string([("c", ak), ("c", bk), ("a", jk), ("a", ik)], ref)
            for l in range(k + 1, m):
                _, _, (al, bl), (il, jl), _ = sym_d[l]
                s2 = apply_string([("c", al), ("c", bl), ("a", jl), ("a", il)], s1[1])
                if s2 is not None and s2[1] == quad:
                    q_pairs.append((s1[0] * s2[0], k, l))

        h00_f = float(H_fci[ridx, ridx])
        g_f = np.array([sym_d[k][1] * H_fci[sym_d[k][0], ridx] for k in range(m)])
        b_f = np.array([sym_d[k][1] * H_fci[sym_d[k][0], qidx] for k in range(m)])
        A_f = np.array([[sym_d[k][1] * sym_d[l][1] * H_fci[sym_d[k][0], sym_d[l][0]] for l in range(m)] for k in range(m)])
        Sq_f = np.zeros((m, m))
        for sgn, k, l in q_pairs:
            Sq_f[k, l] = Sq_f[l, k] = 0.5 * sgn

        # Project cleanly onto 7D spin-flip-even subspace!
        # Verify exact block decoupling: ||(I - U U^T) g|| == 0, ||(I - U U^T) b|| == 0, ||(I - U U^T) A U|| == 0!
        P_e = U_even @ U_even.T
        assert np.linalg.norm(g_f - P_e @ g_f) < 1e-12
        assert np.linalg.norm(b_f - P_e @ b_f) < 1e-12
        assert np.linalg.norm((np.eye(m) - P_e) @ A_f @ U_even) < 1e-12

        g7 = U_even.T @ g_f
        b7 = U_even.T @ b_f
        A7 = U_even.T @ A_f @ U_even
        Sq7 = U_even.T @ Sq_f @ U_even

        # Quantize to exact rationals (dec_digits decimal places) and compute EXACT Cramer resolvent in Q[E]!
        def to_Q(x):
            return sp.Rational(int(round(float(x) * scale_q)), scale_q)

        h00_q = to_Q(h00_f)
        g_q = sp.Matrix([to_Q(x) for x in g7])
        b_q = sp.Matrix([to_Q(x) for x in b7])
        A_q = sp.Matrix([[to_Q(A7[i, j]) for j in range(7)] for i in range(7)])
        Sq_q = sp.Matrix([[to_Q(Sq7[i, j]) for j in range(7)] for i in range(7)])

        # Compute exact univariate polynomials via exact bordered determinants (7x7 -> instant in SymPy!)
        M_E = A_q - E * sp.eye(7)
        P_poly = sp.Poly(M_E.det(), E, domain=sp.QQ)
        # U_i(E) = -det(M_E with col i replaced by g_q), V_i(E) = -det(M_E with col i replaced by b_q)
        U_vec = []
        V_vec = []
        for i in range(7):
            Mg = M_E.copy(); Mg[:, i] = g_q
            Mb = M_E.copy(); Mb[:, i] = b_q
            U_vec.append(sp.Poly(-Mg.det(), E, domain=sp.QQ))
            V_vec.append(sp.Poly(-Mb.det(), E, domain=sp.QQ))
        D_poly = sp.Poly(0, E, domain=sp.QQ)
        hU_poly = sp.Poly(0, E, domain=sp.QQ)
        for i in range(7):
            D_poly += sp.Poly(g_q[i], E, domain=sp.QQ) * V_vec[i]
            hU_poly += sp.Poly(g_q[i], E, domain=sp.QQ) * U_vec[i]
        N_poly = P_poly * sp.Poly(E - h00_q, E, domain=sp.QQ) - hU_poly

        # Exact polynomial division W_i = (D * U_i + N * V_i) / P
        W_vec = []
        for i in range(7):
            num_i = D_poly * U_vec[i] + N_poly * V_vec[i]
            quo_i, rem_i = sp.div(num_i, P_poly, E, domain=sp.QQ)
            assert rem_i.is_zero, f"Nonzero remainder in exact polynomial cancellation at R={R}!"
            W_vec.append(quo_i)

        # Exact F(E) = N(E) * D(E) - W(E)^T Sq7 W(E)
        qW = sp.Poly(0, E, domain=sp.QQ)
        for i in range(7):
            for j in range(7):
                if Sq_q[i, j] != 0:
                    qW += sp.Poly(Sq_q[i, j], E, domain=sp.QQ) * W_vec[i] * W_vec[j]
        F_raw = N_poly * D_poly - qW

        # Deflate ANY common factors with D_poly or P_poly (and square-free part!)
        F_clean = F_raw
        for bad in (D_poly, P_poly):
            while True:
                g_gcd = sp.gcd(F_clean, bad)
                if g_gcd.degree() == 0:
                    break
                F_clean, rem_ = sp.div(F_clean, g_gcd, E, domain=sp.QQ)
                assert rem_.is_zero
        # Also verify square-free:
        g_sf = sp.gcd(F_clean, F_clean.diff())
        assert g_sf.degree() == 0, f"F_clean not squarefree at R={R}: gcd deg {g_sf.degree()}"

        # 1. EXACT RATIONAL STURM REAL-ROOT COUNT (100% exact, zero floats!)
        n_real_sturm = int(sp.count_roots(F_clean))
        deg_clean = int(F_clean.degree())
        n_cplx_sturm = deg_clean - n_real_sturm

        # 2. EXACT ALGEBRAIC HERMITE MATRIX FROM COEFFICIENTS ONLY (zero root-finding!)
        monic_F = F_clean.monic()
        coeffs_mp = [mp.mpf(int(c.p)) / mp.mpf(int(c.q)) for c in monic_F.all_coeffs()]
        N_deg = len(coeffs_mp) - 1
        s_pow = [mp.mpf(0)] * (2 * N_deg - 1)
        s_pow[0] = mp.mpf(N_deg)
        for k in range(1, 2 * N_deg - 1):
            if k <= N_deg:
                s_pow[k] = -k * coeffs_mp[k] - sum(coeffs_mp[j] * s_pow[k - j] for j in range(1, k))
            else:
                s_pow[k] = -sum(coeffs_mp[j] * s_pow[k - j] for j in range(1, N_deg + 1))
        scale_h = max(mp.mpf(1), max(abs(coeffs_mp[j]) ** (mp.mpf(1) / j) for j in range(1, N_deg + 1)))
        H_mat = mp.matrix(N_deg, N_deg)
        for i in range(N_deg):
            for j in range(N_deg):
                H_mat[i, j] = s_pow[i + j] * (scale_h ** (-(i + j)))
        evals = [mp.mpf(ev) for ev in mp.eigsy(H_mat, eigvals_only=True)]
        max_ev = max(abs(ev) for ev in evals)
        n_pos = sum(1 for ev in evals if ev > mp.mpf("1e-110") * max_ev)
        n_neg = sum(1 for ev in evals if ev < -mp.mpf("1e-110") * max_ev)
        sig_H = n_pos - n_neg
        rk_H = n_pos + n_neg
        assert rk_H == deg_clean and sig_H == n_real_sturm, (
            f"Sturm vs Hermite mismatch at R={R}: sturm={n_real_sturm}, hermite={sig_H}, rk={rk_H}/{deg_clean}"
        )
        print(f"  R={R:4.2f}: deg(F_raw)={F_raw.degree():2d} -> deg(F_clean)={deg_clean:2d} | "
              f"EXACT Sturm={n_real_sturm:2d} real, {n_cplx_sturm:2d} cplx == "
              f"Hermite sig={sig_H:2d} (n+={n_pos}, n-={n_neg}, rk={rk_H})", flush=True)
        rows.append({
            "R": R, "deg_raw": int(F_raw.degree()), "deg_clean": deg_clean,
            "sturm_real": n_real_sturm, "sturm_cplx": n_cplx_sturm,
            "hermite_rank": rk_H, "hermite_n_pos": n_pos, "hermite_n_neg": n_neg,
            "hermite_sig": sig_H,
        })
    return rows


def check_beh2_solution_point_sv():
    """
    Recompute the entire 26-step BeH2 C2v re-centered continuation tube from scratch along the
    warm-started diabatic RHF branch (propagating the RHF density P_prev from each grid point to
    the next, matching the paper's diabatic insertion path) and compute all shifted BCH majorant
    quantities (beta_sh, M2, M3, M4, step_ratio, r_min, r_max) as well as sigma_min at BOTH
    center t_k and solution t_{k+1}.
    """
    import itertools
    from w46_real_molecules_benchmark import (
        compute_sto3g_integrals, run_rhf as run_rhf_m, build_active_space_spinorb, build_fci_sz0
    )
    z_list = [
        2.5, 2.58, 2.65, 2.72, 2.78, 2.82, 2.85, 2.875, 2.89, 2.905, 2.92, 2.935, 2.95,
        2.965, 2.98, 2.995, 3.01, 3.025, 3.04, 3.055, 3.07, 3.085, 3.1, 3.115, 3.13, 3.15,
    ]
    P_prev = None
    C_prev = None
    t_prev = None
    out = []
    for idx_z, z in enumerate(z_list):
        y = 2.54 - 0.46 * z
        atoms = [("Be", (0.0, 0.0, 0.0)), ("H", (0.0, -y, z)), ("H", (0.0, y, z))]
        S, Hc, ERI, Enuc = compute_sto3g_integrals(atoms)
        _, _, C = run_rhf_m(S, Hc, ERI, n_occ=3, P_init=P_prev)
        P_prev = 2.0 * (C[:, :3] @ C[:, :3].T)
        if C_prev is not None:
            O = C_prev.T @ S @ C
            for mo in range(C.shape[1]):
                if O[mo, mo] < 0:
                    C[:, mo] *= -1.0
        C_prev = C.copy()
        h_so, g_so, E_core = build_active_space_spinorb(Hc, ERI, C, core_mo=[0], act_mo=[1, 2, 3, 4])
        H_fci, basis = build_fci_sz0(h_so, g_so, 4)
        dim = len(basis); idx = {d: k for k, d in enumerate(basis)}; ref = (0, 1, 2, 3); ridx = idx[ref]
        occ = [0, 1, 2, 3]; vir = [4, 5, 6, 7]
        Tm_list = []; Pr_list = []; e0 = np.zeros(dim); e0[ridx] = 1.0
        for i in occ:
            for a in vir:
                if (i % 2) != (a % 2): continue
                mat = np.zeros((dim, dim))
                for col, det in enumerate(basis):
                    res = apply_string([("c", a), ("a", i)], det)
                    if res is not None and res[1] in idx: mat[idx[res[1]], col] = res[0]
                Tm_list.append(mat); Pr_list.append(mat @ e0)
        for ii in range(4):
            for jj in range(ii + 1, 4):
                for aa in range(4):
                    for bb in range(aa + 1, 4):
                        if (occ[ii] % 2 + occ[jj] % 2) != (vir[aa] % 2 + vir[bb] % 2): continue
                        mat = np.zeros((dim, dim))
                        for col, det in enumerate(basis):
                            res = apply_string([("c", vir[aa]), ("c", vir[bb]), ("a", occ[jj]), ("a", occ[ii])], det)
                            if res is not None and res[1] in idx: mat[idx[res[1]], col] = res[0]
                        Tm_list.append(mat); Pr_list.append(mat @ e0)
        Tm = np.array(Tm_list); Pr = np.array(Pr_list); n_all = len(Tm_list)
        def eval_f(tv):
            T = np.tensordot(tv, Tm, axes=([0], [0]))
            psi = e0.copy(); vk = e0
            for k in range(1, 5): vk = (T @ vk) / k; psi += vk
            Hpsi = H_fci @ psi
            res = Hpsi.copy(); wk = Hpsi
            for k in range(1, 5): wk = -(T @ wk) / k; res += wk
            return Pr @ res
        t_init = np.zeros(n_all) if t_prev is None else t_prev.copy()
        t_sol = t_init.copy()
        for _ in range(25):
            fv = eval_f(t_sol)
            if np.linalg.norm(fv) < 1e-13: break
            J = np.zeros((n_all, n_all))
            for k in range(n_all):
                tp = t_sol.copy(); tp[k] += 1e-7; tm = t_sol.copy(); tm[k] -= 1e-7
                J[:, k] = (eval_f(tp) - eval_f(tm)) / 2e-7
            t_sol = t_sol - np.linalg.solve(J, fv)
        assert np.linalg.norm(eval_f(t_sol)) < 1e-12, f"CCSD Newton failed at z={z}"
        act = [k for k in range(n_all) if abs(t_sol[k]) > 1e-9 or abs(t_init[k]) > 1e-9]
        Tma = Tm[act]; Pra = Pr[act]; m = len(act)

        def similarity_h(tv):
            T_mat = np.tensordot(tv, Tm, axes=([0], [0]))
            expT = np.eye(dim); expMT = np.eye(dim); Tk = np.eye(dim)
            for k in range(1, 5):
                Tk = (Tk @ T_mat) / k; expT += Tk; expMT += ((-1) ** k) * Tk
            return expMT @ H_fci @ expT

        def comm(X, Y):
            return X @ Y - Y @ X

        H_bar = similarity_h(t_init)
        b_sh = Pra @ (H_bar @ e0)
        A_sh = np.array([Pra @ (comm(H_bar, Tma[j]) @ e0) for j in range(m)]).T
        Ainv_sh = np.linalg.inv(A_sh)
        beta_sh = float(np.linalg.norm(Ainv_sh @ b_sh))
        sv_center = float(np.linalg.svd(A_sh, compute_uv=False)[-1])

        H_bar_sol = similarity_h(t_sol)
        A_sol = np.array([Pra @ (comm(H_bar_sol, Tma[j]) @ e0) for j in range(m)]).T
        sv_sol = float(np.linalg.svd(A_sol, compute_uv=False)[-1])

        C1 = [comm(H_bar, Tma[i]) for i in range(m)]
        C2 = np.zeros((m, m, m))
        C2_ops = [[None] * m for _ in range(m)]
        for i in range(m):
            for j in range(i, m):
                op2 = comm(C1[i], Tma[j])
                C2_ops[i][j] = C2_ops[j][i] = op2
                v2 = Ainv_sh @ (Pra @ (op2 @ e0))
                C2[:, i, j] = C2[:, j, i] = v2
        C3 = np.zeros((m, m, m, m))
        C3_ops = [[[None] * m for _ in range(m)] for _ in range(m)]
        for i in range(m):
            for j in range(i, m):
                for k in range(j, m):
                    op3 = comm(C2_ops[i][j], Tma[k])
                    C3_ops[i][j][k] = op3
                    v3 = Ainv_sh @ (Pra @ (op3 @ e0))
                    for p_ in set(itertools.permutations((i, j, k))):
                        C3[:, p_[0], p_[1], p_[2]] = v3
        C4 = np.zeros((m, m, m, m, m))
        for i in range(m):
            for j in range(i, m):
                for k in range(j, m):
                    for l in range(k, m):
                        op4 = comm(C3_ops[i][j][k], Tma[l])
                        v4 = Ainv_sh @ (Pra @ (op4 @ e0))
                        if np.linalg.norm(v4) > 1e-15:
                            for p_ in set(itertools.permutations((i, j, k, l))):
                                C4[:, p_[0], p_[1], p_[2], p_[3]] = v4
        M2 = float(np.linalg.norm(C2.reshape(m, m * m), 2))
        M3 = float(np.linalg.norm(C3.reshape(m, m ** 3), 2))
        M4 = float(np.linalg.norm(C4.reshape(m, m ** 4), 2))

        dphi = [M4 / 6.0, M3 / 2.0, M2, -1.0]
        while len(dphi) > 1 and abs(dphi[0]) < 1e-15:
            dphi.pop(0)
        r_star = min(float(x.real) for x in np.roots(dphi) if abs(x.imag) < 1e-9 and x.real > 0)
        beta_crit = r_star - 0.5 * M2 * r_star**2 - (M3 / 6.0) * r_star**3 - (M4 / 24.0) * r_star**4
        step_ratio = beta_sh / beta_crit
        ok = bool(step_ratio < 1.0)
        if ok:
            phi_c = [M4 / 24.0, M3 / 6.0, M2 / 2.0, -1.0, beta_sh]
            while len(phi_c) > 1 and abs(phi_c[0]) < 1e-15:
                phi_c.pop(0)
            pr = sorted(float(x.real) for x in np.roots(phi_c) if abs(x.imag) < 1e-9 and x.real > 0)
            r_min, r_max = pr[0], pr[1]
        else:
            r_min = r_max = float("nan")

        row = {
            "z": z,
            "norm_t": float(np.linalg.norm(t_sol)),
            "dt": float(np.linalg.norm(t_sol - t_init)),
            "min_sv_J": sv_center,
            "beta_sh": beta_sh,
            "M2": M2,
            "M3": M3,
            "M4": M4,
            "step_ratio": step_ratio,
            "r_min": r_min,
            "r_max": r_max,
            "ok": ok,
            "min_sv_J_center": sv_center,
            "min_sv_J_sol": sv_sol,
        }
        out.append(row)
        t_prev = t_sol.copy()
    assert all(r["ok"] for r in out), "Not all 26 BeH2 tube steps certified!"
    print(f"BeH2 26-step tube: all {len(out)}/26 certified | "
          f"max step_ratio = {max(r['step_ratio'] for r in out):.6f}, "
          f"min sigma_min(Df(t_k)) = {min(r['min_sv_J_center'] for r in out):.6f}, "
          f"min sigma_min(Df(t_{{k+1}})) = {min(r['min_sv_J_sol'] for r in out):.6f}")
    return out


if __name__ == "__main__":
    t0 = time.time()
    print("=== EXACT RATIONAL CRAMER + STURM + HERMITE ON 7D SPIN-FLIP-EVEN LINEAR H4 ===")
    R_list = [1.50, 1.75, 2.00, 2.25, 2.50, 3.00, 3.50, 4.00]
    h_rows = exact_linear_h4_sturm_hermite(R_list, dec_digits=10)
    print("\n=== BeH2 26-STEP CENTER vs SOLUTION SINGULAR VALUES ===")
    b_rows = check_beh2_solution_point_sv()
    base = Path(__file__).resolve().parents[1] / "data"
    with open(base / "exact_linear_h4_sturm_hermite.json", "w") as f:
        json.dump(h_rows, f, indent=2)
    with open(base / "beh2_certified_tube.json", "w") as f:
        json.dump(b_rows, f, indent=2)
    print(f"Done in {time.time() - t0:.2f}s")
