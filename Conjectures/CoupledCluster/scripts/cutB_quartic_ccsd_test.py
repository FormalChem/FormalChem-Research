"""
cutB_quartic_ccsd_test.py --
Full linked CCSD (T1 != 0 AND T2 != 0 -> exact quartic polynomial equations!)
on asymmetric trapezoidal STO-3G H4 (C2v geometry, varying trapezoidal angle/stretch),
testing our general QUARTIC Preconditioned Kantorovich Majorant Theorem (Theorem B1):
    phi(r) = beta_0 - r + (M2/2) r^2 + (M3/6) r^3 + (M4/24) r^4
against:
  - Classical Rohwedder-Schneider local monotonicity criterion,
  - Actual converged physical CCSD amplitude norm ||t*|| (and exact E_CCSD vs E_FCI).
"""
from __future__ import annotations
import itertools
import math
import numpy as np
from cutB_bifurcation_and_uniqueness import (
    sto3g_h_integrals, run_rhf, build_spinorb_fock_and_eri, build_fci_matrix_from_integrals
)
from sqtools import apply_string


def build_linked_ccsd_tensors(h_so, g_so, n_occ_so: int):
    """
    Build the EXACT linked CCSD residual map f(t) = <Phi_mu | e^{-T} H e^T | Phi_0>
    on the Sz=0 sector for 4 electrons in 8 spin-orbitals (exact matrix exponential
    e^T = I + T + T^2/2 + T^3/6 + T^4/24 on the 36-dim Sz=0 FCI space!).
    Because H is 2-body and d=4, e^{-T} H e^T |Phi_0> is an EXACT quartic polynomial in t!
    """
    H_fci, basis = build_fci_matrix_from_integrals(h_so, g_so, n_occ_so)
    dim = len(basis)
    idx = {det: k for k, det in enumerate(basis)}
    ref = tuple(range(n_occ_so))
    ridx = idx[ref]
    occ = list(range(n_occ_so))
    vir = list(range(n_occ_so, h_so.shape[0]))

    # All Sz=0 single and double excitations
    exc_ops = []  # list of (target_idx, sparse_matrix_T_mu on 36-dim space)
    # Singles
    for i in occ:
        for a in vir:
            if (i % 2) != (a % 2):
                continue
            mat = np.zeros((dim, dim))
            for col, det in enumerate(basis):
                res = apply_string([('c', a), ('a', i)], det)
                if res is not None and res[1] in idx:
                    mat[idx[res[1]], col] = res[0]
            t_det = apply_string([('c', a), ('a', i)], ref)[1]
            exc_ops.append(('S', idx[t_det], mat))
    # Doubles
    for i in range(len(occ)):
        for j in range(i + 1, len(occ)):
            for a in range(len(vir)):
                for b in range(a + 1, len(vir)):
                    if (occ[i] % 2 + occ[j] % 2) != (vir[a] % 2 + vir[b] % 2):
                        continue
                    mat = np.zeros((dim, dim))
                    for col, det in enumerate(basis):
                        res = apply_string([('c', vir[a]), ('c', vir[b]), ('a', occ[j]), ('a', occ[i])], det)
                        if res is not None and res[1] in idx:
                            mat[idx[res[1]], col] = res[0]
                    t_det = apply_string([('c', vir[a]), ('c', vir[b]), ('a', occ[j]), ('a', occ[i])], ref)[1]
                    exc_ops.append(('D', idx[t_det], mat))

    # Filter to symmetry-coupled subspace (all excitations reachable from ref by H and products of T)
    # Actually, on 36-dim FCI space with only 8 singles + 16 doubles = 24 variables, we can keep ONLY
    # C2v-nonzero amplitudes by doing 1 exact CCSD solve first, or keep all 24 variables directly!
    # Wait: let's keep all excitations that have nonzero coupling in the C2v-symmetric block!
    # Let's first solve with all 24 variables to find the active C2v subspace cleanly.
    n_all = len(exc_ops)
    T_mats = np.array([op[2] for op in exc_ops])  # (24, 36, 36)
    e0 = np.zeros(dim); e0[ridx] = 1.0
    # Signed projection rows: <Phi_mu| = (T_mu |ref>)^T
    P_rows = np.array([op[2] @ e0 for op in exc_ops])  # (24, 36)

    def eval_linked_f(t, mats=T_mats, prows=P_rows):
        """Exact linked CCSD residual f(t) = P_rows @ exp(-T) H exp(T) e0."""
        T = np.tensordot(t, mats, axes=([0], [0]))  # (36, 36)
        # Since T is strictly nilpotent (T^5 = 0 for d=4):
        # exp(T) e0 = e0 + T e0 + T^2 e0 / 2 + T^3 e0 / 6 + T^4 e0 / 24
        v0 = e0
        v1 = T @ v0
        v2 = (T @ v1) / 2.0
        v3 = (T @ v2) / 3.0
        v4 = (T @ v3) / 4.0
        psi = v0 + v1 + v2 + v3 + v4
        Hpsi = H_fci @ psi
        # exp(-T) Hpsi:
        w0 = Hpsi
        w1 = -(T @ w0)
        w2 = -(T @ w1) / 2.0
        w3 = -(T @ w2) / 3.0
        w4 = -(T @ w3) / 4.0
        res_vec = w0 + w1 + w2 + w3 + w4
        E = float(res_vec[ridx])
        return prows @ res_vec, E

    # Extract exact homogeneous polynomial pieces b, A, Q2, Q3, Q4 via exact BCH commutators!
    # Notice: e^{-T} H e^T = H + [H, T] + 1/2 [[H, T], T] + 1/6 [[[H, T], T], T] + 1/24 [[[[H, T], T], T], T]
    # Because T_mu all commute with each other, the k-th homogeneous term is exact:
    #   Q_k(t) = (1/k!) P_rows @ ad_{-T}^k(H) e0
    # First check active C2v variables: keep variables where b_mu != 0 or excited by nested H, T!
    # Run Newton from t=0 on all 24 vars to identify nonzero symmetry block!
    t = np.zeros(n_all)
    for _ in range(25):
        f0, _ = eval_linked_f(t)
        if np.linalg.norm(f0) < 1e-13:
            break
        # Finite-diff exact Jacobian (cheap on 24 vars)
        eps_fd = 1e-7
        J = np.zeros((n_all, n_all))
        for k in range(n_all):
            tp = t.copy(); tp[k] += eps_fd
            tm = t.copy(); tm[k] -= eps_fd
            J[:, k] = (eval_linked_f(tp)[0] - eval_linked_f(tm)[0]) / (2.0 * eps_fd)
        t = t - np.linalg.solve(J, f0)
    f_chk, E_ccsd = eval_linked_f(t)
    assert np.linalg.norm(f_chk) < 1e-11
    active = [k for k in range(n_all) if abs(t[k]) > 1e-10]
    n_s_act = sum(1 for k in active if exc_ops[k][0] == 'S')
    n_d_act = sum(1 for k in active if exc_ops[k][0] == 'D')

    # Restrict to active symmetry-allowed subspace!
    Tm = T_mats[active]
    Pr = P_rows[active]
    m = len(active)
    t_star = t[active]

    # Exact degree-0..4 tensors in active subspace:
    # b = Pr @ H e0
    # A[:, j] = Pr @ (H T_j - T_j H) e0
    b = Pr @ (H_fci @ e0)
    A = np.zeros((m, m))
    for j in range(m):
        A[:, j] = Pr @ ((H_fci @ Tm[j] - Tm[j] @ H_fci) @ e0)
    Ainv = np.linalg.inv(A)
    beta0 = float(np.linalg.norm(Ainv @ b))

    # Exact symmetric k-linear tensors for D(A^{-1} Q_k)(t) (k=2, 3, 4)!
    # Recall Q_k(t) = (1/k!) sum_{i1..ik} t_{i1}...t_{ik} c_{i1..ik}, where
    # c_{i1..ik} = Pr @ [[...[H, T_{i1}], ...], T_{ik}] e0 (completely symmetric in i1..ik since [T_a, T_b] = 0!)
    # Then (A^{-1} Q_k)(t) = (1/k!) C_k(t,...,t) where C_k[a, i1..ik] = (A^{-1} c_{i1..ik})_a!
    # And ||D(A^{-1} Q_k)(t)||_2 <= (M_k / (k-1)!) ||t||^{k-1}, where the RIGOROUS spectral-matricization
    # upper bound is M_k = ||C_k.reshape(m, m**k)||_2 (exact operator norm bound on the k-linear map,
    # since ||C_k(u_1,...,u_k)||_2 <= ||C_k_mat||_2 * ||u_1 kron ... kron u_k||_2 = ||C_k_mat||_2 * prod ||u_j||_2)!
    def comm(X, Y):
        return X @ Y - Y @ X

    # Precompute C1[i] = [H, T_i]
    C1 = [comm(H_fci, Tm[i]) for i in range(m)]
    C2_ten = np.zeros((m, m, m))
    C2_ops = [[None] * m for _ in range(m)]
    for i in range(m):
        for j in range(i, m):
            op2 = comm(C1[i], Tm[j])
            C2_ops[i][j] = C2_ops[j][i] = op2
            v = Ainv @ (Pr @ (op2 @ e0))
            C2_ten[:, i, j] = C2_ten[:, j, i] = v

    C3_ten = np.zeros((m, m, m, m))
    C3_ops = [[[None] * m for _ in range(m)] for _ in range(m)]
    for i in range(m):
        for j in range(i, m):
            for k in range(j, m):
                op3 = comm(C2_ops[i][j], Tm[k])
                C3_ops[i][j][k] = op3
                v = Ainv @ (Pr @ (op3 @ e0))
                for p in set(itertools.permutations((i, j, k))):
                    C3_ten[:, p[0], p[1], p[2]] = v

    C4_ten = np.zeros((m, m, m, m, m))
    for i in range(m):
        for j in range(i, m):
            for k in range(j, m):
                for l in range(k, m):
                    op4 = comm(C3_ops[i][j][k], Tm[l])
                    v = Ainv @ (Pr @ (op4 @ e0))
                    if np.linalg.norm(v) > 0:
                        for p in set(itertools.permutations((i, j, k, l))):
                            C4_ten[:, p[0], p[1], p[2], p[3]] = v

    # Sanity check: reconstruct A^{-1} f(t_star) from exact tensors!
    rec = (Ainv @ b + t_star
           + 0.5 * np.einsum('aij,i,j->a', C2_ten, t_star, t_star)
           + (1.0 / 6.0) * np.einsum('aijk,i,j,k->a', C3_ten, t_star, t_star, t_star)
           + (1.0 / 24.0) * np.einsum('aijkl,i,j,k,l->a', C4_ten, t_star, t_star, t_star, t_star))
    assert np.linalg.norm(rec) < 1e-11, f"Tensor reconstruction error {np.linalg.norm(rec)}"

    M2 = float(np.linalg.norm(C2_ten.reshape(m, m * m), 2))
    M3 = float(np.linalg.norm(C3_ten.reshape(m, m ** 3), 2))
    M4 = float(np.linalg.norm(C4_ten.reshape(m, m ** 4), 2))

    # Solve exact scalar majorant phi(r) = beta0 - r + (M2/2) r^2 + (M3/6) r^3 + (M4/24) r^4!
    # Unique positive root r_* of phi'(r) = -1 + M2 r + (M3/2) r^2 + (M4/6) r^3 = 0:
    dphi_coeffs = [M4 / 6.0, M3 / 2.0, M2, -1.0]
    while len(dphi_coeffs) > 1 and abs(dphi_coeffs[0]) < 1e-15:
        dphi_coeffs.pop(0)
    r_star = min(float(r.real) for r in np.roots(dphi_coeffs) if abs(r.imag) < 1e-10 and r.real > 0)
    phi_star = beta0 - r_star + 0.5 * M2 * r_star**2 + (M3 / 6.0) * r_star**3 + (M4 / 24.0) * r_star**4
    beta_crit_kant = r_star - 0.5 * M2 * r_star**2 - (M3 / 6.0) * r_star**3 - (M4 / 24.0) * r_star**4

    # Compare with Rohwedder-Schneider monotonicity on ball B_R(0):
    # Requires beta0 <= max_{R > 0} (1 - psi'(R)) * R = max_{R>0} (R - M2 R^2 - (M3/2) R^3 - (M4/6) R^4)!
    rs_grid = np.linspace(0.0, r_star, 5000)
    beta_crit_rs = float(np.max(rs_grid - M2 * rs_grid**2 - 0.5 * M3 * rs_grid**3 - (M4 / 6.0) * rs_grid**4))

    if phi_star < 0:
        phi_coeffs = [M4 / 24.0, M3 / 6.0, M2 / 2.0, -1.0, beta0]
        while len(phi_coeffs) > 1 and abs(phi_coeffs[0]) < 1e-15:
            phi_coeffs.pop(0)
        pos_roots = sorted(float(r.real) for r in np.roots(phi_coeffs) if abs(r.imag) < 1e-10 and r.real > 0)
        r_min, r_max = pos_roots[0], pos_roots[1]
    else:
        r_min = r_max = float('nan')

    e_fci = float(np.linalg.eigvalsh(H_fci)[0])
    return {
        'm': m, 'nS': n_s_act, 'nD': n_d_act, 'E_fci': e_fci, 'E_ccsd': E_ccsd,
        'norm_t1': float(np.linalg.norm([t[k] for k in active if exc_ops[k][0] == 'S'])),
        'norm_t': float(np.linalg.norm(t_star)), 'beta0': beta0,
        'M2': M2, 'M3': M3, 'M4': M4,
        'rs_ratio': beta0 / beta_crit_rs, 'kant_ratio': beta0 / beta_crit_kant,
        'r_min': r_min, 'r_max': r_max,
    }


if __name__ == '__main__':
    print("=" * 108)
    print("FULL QUARTIC LINKED CCSD (T1 != 0, T2 != 0): ASYMMETRIC TRAPEZOIDAL STO-3G H4")
    print("  Base R1 = 1.4 Bohr, top R2 = 1.8 Bohr, lateral shift dx = 0.35 Bohr -> T1 != 0, M3 > 0, M4 > 0!")
    print("=" * 108)
    print(f"{'H_y':>5s} | {'nS/nD':>5s} | {'||T1||':>7s} | {'||t*||':>7s} | {'M2':>6s} | {'M3':>6s} | {'M4':>6s} | "
          f"{'b0/b_RS':>8s} | {'b0/b_Kt':>8s} | {'r_min':>6s} | {'r_max':>6s}")
    print("-" * 108)
    for Hy in [3.5, 2.8, 2.4, 2.1, 1.9, 1.7]:
        coords = np.array([
            [-0.70, 0.0, 0.0],
            [ 0.70, 0.0, 0.0],
            [ 1.25,  Hy, 0.0],
            [-0.55,  Hy, 0.0],
        ])
        S, Hc, ERI, Enuc = sto3g_h_integrals(coords, np.ones(4))
        _, _, C = run_rhf(S, Hc, ERI, n_occ=2)
        h_so, g_so, _, _ = build_spinorb_fock_and_eri(Hc, ERI, C)
        res = build_linked_ccsd_tensors(h_so, g_so, 4)
        rmn = f"{res['r_min']:6.3f}" if not math.isnan(res['r_min']) else "  FAIL"
        rmx = f"{res['r_max']:6.3f}" if not math.isnan(res['r_max']) else "  FAIL"
        print(f"{Hy:5.2f} | {res['nS']:2d}/{res['nD']:2d} | {res['norm_t1']:7.4f} | {res['norm_t']:7.4f} | "
              f"{res['M2']:6.2f} | {res['M3']:6.2f} | {res['M4']:6.2f} | "
              f"{res['rs_ratio']:8.4f} | {res['kant_ratio']:8.4f} | {rmn} | {rmx}", flush=True)
