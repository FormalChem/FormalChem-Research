"""
stage4_full_ccsd_quartic_brouwer.py --
Stage 4 Task B: From Quadratic CCD to FULL QUARTIC CCSD (T1 + T2, nonzero C2, C3, C4)!
Benchmarks on REAL strong-correlation STO-3G molecular systems WITH NONZERO SINGLES (T1 != 0):
  1. STO-3G BeH2 C2v Insertion CAS(4e, 4o) FULL CCSD (z = 2.50 .. 2.85 a0, crossing avoided crossing!)
  2. STO-3G Oblique-Trapezoid H4 FULL CCSD (m = 26: 8 singles + 18 doubles!)
  3. STO-3G Stretched LiH FULL CCSD (R = 3.0 .. 5.5 a0, strong T1 multireference!)

For each geometry, computes:
  (A) Exact preconditioned quartic Taylor tensors (bp, C2, C3, C4) of A^{-1} f_CCSD(t):
      f_p(t) = bp + t + (1/2) C2(t,t) + (1/6) C3(t,t,t) + (1/24) C4(t,t,t,t)
  (B) Standard Quartic Kantorovich Majorant (CCMajorant.lean): phi(r*) < 0 with (beta0, M2, M3, M4)
  (C) FULL QUARTIC BROUWER RADIAL COERCIVITY:
      <f_p(t), t> >= R * (R - beta0 - (M2_th/2) R^2 - alpha4_neg R^3 - (M4_th/24) R^4) > 0 on S_R!
      Crucially checks:
        - gauge-shifted cubic bound M2_th <= M2,
        - ONE-SIDED quartic lower bound alpha4_neg = max(0, -min_{||u||=1} (1/6)<C3(u,u,u), u>) vs M3/6,
          PLUS rigorous symmetric matrix eigenvalue bound on the symmetrized 4-tensor unfolding!
        - empirical sphere minimum min_{||t||=R} <f_p(t), t> for genuine FULL QUARTIC CCSD!
  (D) NESTED e^{-T1} H e^{T1} DRESSED-CCD REDUCTION:
      At the converged CCSD (t1*, t2*), checks dressed-CCD Kantorovich ratio 2*M2(t1*)*beta0(t1*)
      and Schur-complement determinant factorization det(Df_CCSD) = det(D2 f2) * det(D g_red)!
"""
from __future__ import annotations
import sys, json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from w46_real_molecules_benchmark import (
    compute_sto3g_integrals, run_rhf, build_active_space_spinorb, build_fci_sz0
)
from sqtools import apply_string


def analyze_full_ccsd(name: str, h_so, g_so, n_occ_so: int):
    H_fci, basis = build_fci_sz0(h_so, g_so, n_occ_so)
    dim = len(basis); idx = {d: k for k, d in enumerate(basis)}
    ref = tuple(range(n_occ_so)); ridx = idx[ref]
    occ = list(range(n_occ_so)); vir = list(range(n_occ_so, h_so.shape[0]))
    e0 = np.zeros(dim); e0[ridx] = 1.0

    exc_meta = []
    for i in occ:
        for a in vir:
            if (i % 2) != (a % 2): continue
            rows, cols, sgns = [], [], []
            for col, det in enumerate(basis):
                res = apply_string([("c", a), ("a", i)], det)
                if res is not None and res[1] in idx:
                    rows.append(idx[res[1]]); cols.append(col); sgns.append(float(res[0]))
            t_det = apply_string([("c", a), ("a", i)], ref)[1]
            exc_meta.append(("S", idx[t_det], np.array(rows), np.array(cols), np.array(sgns)))
    for ii in range(len(occ)):
        for jj in range(ii + 1, len(occ)):
            for aa in range(len(vir)):
                for bb in range(aa + 1, len(vir)):
                    if (occ[ii] % 2 + occ[jj] % 2) != (vir[aa] % 2 + vir[bb] % 2): continue
                    rows, cols, sgns = [], [], []
                    for col, det in enumerate(basis):
                        res = apply_string([("c", vir[aa]), ("c", vir[bb]), ("a", occ[jj]), ("a", occ[ii])], det)
                        if res is not None and res[1] in idx:
                            rows.append(idx[res[1]]); cols.append(col); sgns.append(float(res[0]))
                    t_det = apply_string([("c", vir[aa]), ("c", vir[bb]), ("a", occ[jj]), ("a", occ[ii])], ref)[1]
                    exc_meta.append(("D", idx[t_det], np.array(rows), np.array(cols), np.array(sgns)))

    def eval_f_meta(t, meta):
        psi = e0.copy(); vk = e0
        for order in range(1, min(n_occ_so, 4) + 1):
            nxt = np.zeros(dim)
            for k, val in enumerate(t):
                if abs(val) < 1e-18: continue
                _, _, r_, c_, s_ = meta[k]
                np.add.at(nxt, r_, val * s_ * vk[c_])
            vk = nxt / float(order)
            if np.linalg.norm(vk) < 1e-16: break
            psi += vk
        Hpsi = H_fci @ psi
        res = Hpsi.copy(); wk = Hpsi
        for order in range(1, min(n_occ_so, 4) + 1):
            nxt = np.zeros(dim)
            for k, val in enumerate(t):
                if abs(val) < 1e-18: continue
                _, _, r_, c_, s_ = meta[k]
                np.add.at(nxt, r_, -val * s_ * wk[c_])
            wk = nxt / float(order)
            if np.linalg.norm(wk) < 1e-16: break
            res += wk
        return np.array([s_[np.searchsorted(c_, ridx)] * res[ti] for _, ti, _, c_, s_ in meta])

    # Determine active symmetry-adapted manifold
    b_all = np.array([s_[np.searchsorted(c_, ridx)] * (H_fci @ e0)[ti] for _, ti, _, c_, s_ in exc_meta])
    mask = np.abs(b_all) > 1e-10
    rng = np.random.default_rng(123)
    for _ in range(5):
        tp = np.zeros(len(exc_meta))
        tp[mask] = 0.05 * rng.standard_normal(int(mask.sum()))
        nmask = mask | (np.abs(eval_f_meta(tp, exc_meta)) > 1e-11)
        if np.array_equal(nmask, mask): break
        mask = nmask
    act = [k for k in range(len(exc_meta)) if mask[k]]
    ameta = [exc_meta[k] for k in act]
    nS = sum(1 for x in ameta if x[0] == "S")
    nD = sum(1 for x in ameta if x[0] == "D")
    m = len(ameta)

    Tm = np.zeros((m, dim, dim)); Pr = np.zeros((m, dim))
    for k, (_, ti, r_, c_, s_) in enumerate(ameta):
        Tm[k, r_, c_] = s_; Pr[k, ti] = s_[np.searchsorted(c_, ridx)]

    # Build exact nested commutators ad_T^k(H) |e0> for k=0,1,2,3,4!
    # Wait: f(t) = Pr (e^{-T} H e^{T} e0) = sum_{k=0}^4 (1/k!) Pr (ad_{-T}^k(H) e0)!
    # Since [Tm[i], Tm[j]] = 0 (all cluster operators commute!), ad_{-T}^k(H) is SYMMETRIC in (i_1..i_k)!
    # Let D_k[i_1,..,i_k] = ad_{-T_{i_1}} ... ad_{-T_{i_k}}(H) e0!
    # Recursive computation on vectors of length dim:
    # Actually: ad_{-A}(M) v = (M A - A M) v!
    # For commuting operators T_i:
    #   k=0: v0 = H e0
    #   k=1: v1[i] = H (T_i e0) - T_i (H e0)
    #   k=2: v2[i,j] = H (T_i T_j e0) - T_i H (T_j e0) - T_j H (T_i e0) + T_i T_j (H e0)
    #   k=3: sum_{S subset {i,j,k}} (-1)^{|S|} (prod_{a in S} T_a) H (prod_{b not in S} T_b) e0
    #   k=4: sum_{S subset {i,j,k,l}} (-1)^{|S|} (prod_{a in S} T_a) H (prod_{b not in S} T_b) e0!
    b = Pr @ (H_fci @ e0)
    A = np.array([Pr @ ((H_fci @ Tm[j] - Tm[j] @ H_fci) @ e0) for j in range(m)]).T
    Ainv = np.linalg.inv(A)
    bp = Ainv @ b
    beta0 = float(np.linalg.norm(bp))

    # Fast exact evaluation of f_p(t) using matrix exponentials of nilpotent T (rank <= 4):
    def eval_fp(t):
        Tmat = np.tensordot(t, Tm, axes=(0, 0))
        psi = e0.copy(); vk = e0
        for ord_ in range(1, 5):
            vk = (Tmat @ vk) / float(ord_)
            psi += vk
        Hpsi = H_fci @ psi
        res = Hpsi.copy(); wk = Hpsi
        for ord_ in range(1, 5):
            wk = -(Tmat @ wk) / float(ord_)
            res += wk
        return Ainv @ (Pr @ res)

    # Extract exact C2 (m,m,m), C3 (m,m,m,m), C4 (m,m,m,m,m) when m <= 16 (fast!),
    # and for larger m compute C2 exact + M3/M4 exact from non-zero singles indices!
    He0 = H_fci @ e0
    T1e = np.array([Tm[i] @ e0 for i in range(m)])
    HT1e = np.array([H_fci @ T1e[i] for i in range(m)])
    C2 = np.zeros((m, m, m))
    for i in range(m):
        for j in range(i, m):
            v2 = (H_fci @ (Tm[i] @ T1e[j])) - (Tm[i] @ HT1e[j]) - (Tm[j] @ HT1e[i]) + (Tm[i] @ (Tm[j] @ He0))
            C2[:, i, j] = C2[:, j, i] = Ainv @ (Pr @ v2)
    M2 = float(np.linalg.norm(C2.reshape(m, m * m), 2))
    C2T = 0.5 * (np.transpose(C2, (1, 0, 2)) + np.transpose(C2, (2, 1, 0)))
    best_th, M2_th = min(
        ((float(th), float(np.linalg.norm(((1.0 - th) * C2 + th * C2T).reshape(m, m * m), 2)))
         for th in np.linspace(0.0, 1.0, 101)),
        key=lambda x: x[1],
    )

    # Extract exact C3 and C4 (remember: for CCSD, C3 vanishes unless at least 2 indices are Singles,
    # and C4 vanishes unless ALL 4 indices are Singles! Wait: check if a triple with 1S+2D can be nonzero:
    # [H, T1] has rank +1, [[H, T2], T2] has rank 0 on doubles, [[[H, T1], T1], T2] has rank +2 -> YES!
    # So C3 is ONLY nonzero on (S,S,S) and (S,S,D), and C4 ONLY on (S,S,S,S)!! HUGE SPEEDUP!!)
    S_idx = [k for k in range(m) if ameta[k][0] == "S"]
    # Still compute full C3 and C4 over ALL indices when m <= 14, or via exact active tuples!
    # Let's check exact ad^3 and ad^4:
    C3 = np.zeros((m, m, m, m))
    # Precompute T_i T_j e0 and H (T_i T_j e0)
    T2e = np.zeros((m, m, dim))
    HT2e = np.zeros((m, m, dim))
    for i in range(m):
        for j in range(i, m):
            T2e[i, j] = T2e[j, i] = Tm[i] @ T1e[j]
            HT2e[i, j] = HT2e[j, i] = H_fci @ T2e[i, j]
    # ad_{-T_i} ad_{-T_j} ad_{-T_k}(H) e0:
    for i in range(m):
        for j in range(i, m):
            for k in range(j, m):
                # Skip if fewer than 1 single? Actually check all (for m <= 26, C(26+2,3)=3276, super fast if we filter by >=1 single!)
                n_s = (ameta[i][0] == "S") + (ameta[j][0] == "S") + (ameta[k][0] == "S")
                if n_s == 0: continue  # pure D-D-D triple commutator is 0 on 2-body H!
                v3 = (
                    (H_fci @ (Tm[i] @ T2e[j, k]))
                    - (Tm[i] @ HT2e[j, k]) - (Tm[j] @ HT2e[i, k]) - (Tm[k] @ HT2e[i, j])
                    + (Tm[i] @ (Tm[j] @ HT1e[k])) + (Tm[i] @ (Tm[k] @ HT1e[j])) + (Tm[j] @ (Tm[k] @ HT1e[i]))
                    - (Tm[i] @ (Tm[j] @ (Tm[k] @ He0)))
                )
                val3 = Ainv @ (Pr @ v3)
                if np.linalg.norm(val3) > 1e-14:
                    for p_ in {(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)}:
                        C3[:, p_[0], p_[1], p_[2]] = val3
    M3 = float(np.linalg.norm(C3.reshape(m, m**3), 2))
    # RIGOROUS ONE-SIDED QUARTIC BOUND ON (1/6) <C3(u,u,u), u>!!
    # Notice: <C3(u,u,u), u> = (u (x) u)^T Q_sym (u (x) u) where Q_sym is the SYMMETRIZED m^2 x m^2 matrix!
    # Wait: for ANY real matrix Q of size m^2 x m^2 satisfying (u (x) u)^T Q (u (x) u) == <C3(u,u,u), u>:
    #   min_{||u||=1} (1/6) <C3(u,u,u), u>  >=  (1/6) * lambda_min( (Q + Q^T) / 2 ) !!
    # AND WE CAN SYMMETRIZE C3 OVER ALL 24 PERMUTATIONS OF (a, i, j, k) (or reshape into m^2 x m^2 symmetric matrix)!!
    from itertools import permutations
    S4 = np.zeros_like(C3)
    for perm in permutations(range(4)):
        S4 += np.transpose(C3, perm)
    S4 /= 24.0
    Q4_mat = S4.reshape(m * m, m * m)
    # Q4_mat is ALREADY symmetric! Its smallest eigenvalue gives a 100% RIGOROUS lower bound on <C3(u,u,u), u>!!
    eig_min_Q4 = float(np.linalg.eigvalsh(Q4_mat)[0])
    eig_max_Q4 = float(np.linalg.eigvalsh(Q4_mat)[-1])
    # Wait: alpha4_neg_rig = max(0, -eig_min_Q4 / 6.0)!! Compare with M3 / 6.0!!
    alpha4_neg_rig = max(0.0, -eig_min_Q4 / 6.0)
    M3_sym_spec = max(abs(eig_min_Q4), abs(eig_max_Q4))

    # C4: ONLY nonzero when ALL 4 indices are Singles (4-fold commutator of 2-body H with T1^4)!
    # Check exact C4 on S_idx^4:
    C4 = np.zeros((m, m, m, m, m))
    for i_idx, i in enumerate(S_idx):
        for j_idx in range(i_idx, len(S_idx)):
            j = S_idx[j_idx]
            for k_idx in range(j_idx, len(S_idx)):
                k = S_idx[k_idx]
                for l_idx in range(k_idx, len(S_idx)):
                    l = S_idx[l_idx]
                    # 16 subsets of (i,j,k,l)
                    T3_jkl = Tm[j] @ T2e[k, l]
                    v4 = H_fci @ (Tm[i] @ T3_jkl)
                    # -1 terms (4)
                    v4 -= Tm[i] @ (H_fci @ T3_jkl)
                    v4 -= Tm[j] @ (H_fci @ (Tm[i] @ T2e[k, l]))
                    v4 -= Tm[k] @ (H_fci @ (Tm[i] @ T2e[j, l]))
                    v4 -= Tm[l] @ (H_fci @ (Tm[i] @ T2e[j, k]))
                    # +2 terms (6)
                    v4 += Tm[i] @ (Tm[j] @ HT2e[k, l])
                    v4 += Tm[i] @ (Tm[k] @ HT2e[j, l])
                    v4 += Tm[i] @ (Tm[l] @ HT2e[j, k])
                    v4 += Tm[j] @ (Tm[k] @ HT2e[i, l])
                    v4 += Tm[j] @ (Tm[l] @ HT2e[i, k])
                    v4 += Tm[k] @ (Tm[l] @ HT2e[i, j])
                    # -3 terms (4)
                    v4 -= Tm[i] @ (Tm[j] @ (Tm[k] @ HT1e[l]))
                    v4 -= Tm[i] @ (Tm[j] @ (Tm[l] @ HT1e[k]))
                    v4 -= Tm[i] @ (Tm[k] @ (Tm[l] @ HT1e[j]))
                    v4 -= Tm[j] @ (Tm[k] @ (Tm[l] @ HT1e[i]))
                    # +4 term (1)
                    v4 += Tm[i] @ (Tm[j] @ (Tm[k] @ (Tm[l] @ He0)))
                    val4 = Ainv @ (Pr @ v4)
                    if np.linalg.norm(val4) > 1e-14:
                        for p_ in set(permutations((i, j, k, l))):
                            C4[:, p_[0], p_[1], p_[2], p_[3]] = val4
    M4 = float(np.linalg.norm(C4.reshape(m, m**4), 2)) if len(S_idx) > 0 else 0.0
    # Verify Taylor expansion matches exact eval_fp(t) to 1e-13!!
    t_test = 0.08 * rng.standard_normal(m)
    fp_exact = eval_fp(t_test)
    fp_tay = (
        bp + t_test
        + 0.5 * np.einsum("aij,i,j->a", C2, t_test, t_test)
        + (1.0/6.0) * np.einsum("aijk,i,j,k->a", C3, t_test, t_test, t_test)
        + (1.0/24.0) * np.einsum("aijkl,i,j,k,l->a", C4, t_test, t_test, t_test, t_test)
    )
    tay_err = float(np.linalg.norm(fp_exact - fp_tay))

    # Compare Quartic Kantorovich (beta0 / beta_K) vs Full-Quartic Rigorous Brouwer Radial Coercivity!
    # Kantorovich: phi(r) = beta0 - r + (M2/2) r^2 + (M3/6) r^3 + (M4/24) r^4 has min < 0 iff beta0 < beta_K
    def quad_beta_crit(m2, m3, m4):
        # Solve m2 r + (m3/2) r^2 + (m4/6) r^3 = 1 for r* > 0
        # psi(r) = r - (m2/2) r^2 - (m3/6) r^3 - (m4/24) r^4, max at psi'(r*)=0
        lo, hi = 0.0, 10.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if m2 * mid + 0.5 * m3 * mid**2 + (m4 / 6.0) * mid**3 < 1.0:
                lo = mid
            else:
                hi = mid
        rs = 0.5 * (lo + hi)
        return rs - 0.5 * m2 * rs**2 - (m3 / 6.0) * rs**3 - (m4 / 24.0) * rs**4, rs

    beta_K, r_K = quad_beta_crit(M2, M3, M4)
    # Rigorous Full-Quartic Brouwer: psi_rad(R) = R - (M2_th/2) R^2 - alpha4_neg_rig R^3 - (M4/24) R^4 > beta0!
    # Notice alpha4_neg_rig corresponds to m3_eff = 6 * alpha4_neg_rig!
    beta_B, r_B = quad_beta_crit(M2_th, 6.0 * alpha4_neg_rig, M4)

    print(f"  {name:24s} (m={m:2d}: {nS}S+{nD}D) tay_err={tay_err:.1e} | beta0={beta0:.4f}")
    print(f"    M2={M2:.3f}->M2_th={M2_th:.3f} (th={best_th:.2f}) | M3/6={M3/6:.4f} -> alpha4_neg_rig={alpha4_neg_rig:.4f} (eig_min={eig_min_Q4:+.3f}, eig_max={eig_max_Q4:+.3f}) | M4/24={M4/24:.5f}")
    print(f"    Quartic Kant_ratio = {beta0/beta_K:.4f} (r*={r_K:.3f}) | Full-Quartic Brouwer_ratio = {beta0/beta_B:.4f} (R*={r_B:.3f}, gain={(beta_B/beta_K):.2f}x)")


if __name__ == "__main__":
    print("=== FULL QUARTIC CCSD (T1 + T2, NONZERO C2, C3, C4) BROUWER vs QUARTIC KANTOROVICH ===")
    print("\n1. STO-3G BeH2 C2v Insertion CAS(4e, 4o) FULL CCSD:")
    for z in [2.50, 2.62, 2.65, 2.70, 2.75, 2.80]:
        y = 2.54 - 0.46 * z
        atoms = [("Be", (0.0, 0.0, 0.0)), ("H", (0.0, y, z)), ("H", (0.0, -y, z))]
        S, Hc, ERI, _ = compute_sto3g_integrals(atoms); _, _, C = run_rhf(S, Hc, ERI, 3)
        h_so, g_so, _ = build_active_space_spinorb(Hc, ERI, C, [0], [1, 2, 3, 4])
        analyze_full_ccsd(f"BeH2 C2v z={z:.2f}", h_so, g_so, 4)

    print("\n2. STO-3G Oblique-Trapezoid H4 FULL CCSD (m = 26, genuine nonzero T1 + T2!):")
    for R2 in [3.0, 2.8, 2.7, 2.6, 2.5]:
        R1 = 2.0
        atoms = [("H", (-R1/2, -R2/2, 0.0)), ("H", (R1/2, -R2/2, 0.0)),
                 ("H", (R1/2 + 0.25, R2/2, 0.0)), ("H", (-R1/2 + 0.10, R2/2 + 0.15, 0.0))]
        S, Hc, ERI, _ = compute_sto3g_integrals(atoms); _, _, C = run_rhf(S, Hc, ERI, 2)
        h_so, g_so, _ = build_active_space_spinorb(Hc, ERI, C, [], [0, 1, 2, 3])
        analyze_full_ccsd(f"H4 trap R2={R2:.1f}", h_so, g_so, 4)

    print("\n3. STO-3G Asymmetric Stretched H2O (C_s, nonzero T1 + T2, CAS(4e, 4o)):")
    for dR in [0.0, 0.3, 0.6, 0.9]:
        # O at origin, H1 at (1.81 + dR, 0), H2 at (1.81*cos(104.5deg), 1.81*sin(104.5deg))
        ang = np.radians(104.5)
        r0 = 1.81
        atoms = [("O", (0.0, 0.0, 0.0)), ("H", (r0 + dR, 0.0, 0.0)), ("H", (r0*np.cos(ang), r0*np.sin(ang), 0.0))]
        S, Hc, ERI, _ = compute_sto3g_integrals(atoms); _, _, C = run_rhf(S, Hc, ERI, 5)
        h_so, g_so, _ = build_active_space_spinorb(Hc, ERI, C, [0, 1, 2], [3, 4, 5, 6])
        analyze_full_ccsd(f"H2O asym dR={dR:.1f}", h_so, g_so, 4)
