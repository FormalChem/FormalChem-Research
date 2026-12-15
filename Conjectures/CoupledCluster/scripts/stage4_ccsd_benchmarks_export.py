"""
stage4_ccsd_benchmarks_export.py --
Export full-precision Stage 4 Full Quartic CCSD (T1 + T2, nonzero C2, C3, C4) benchmarks AND
Nested e^{-T1} H e^{T1} Dressed-CCD Schur-complement benchmarks to:
  Conjectures/CoupledCluster/data/stage4_ccsd_benchmarks.json
"""
from __future__ import annotations
import json, sys
from itertools import permutations
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from w46_real_molecules_benchmark import (
    compute_sto3g_integrals, run_rhf, build_active_space_spinorb, build_fci_sz0
)
from sqtools import apply_string


def full_ccsd_and_nested_schur(name: str, h_so, g_so, n_occ_so: int):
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
    S_idx = [k for k in range(len(ameta)) if ameta[k][0] == "S"]
    D_idx = [k for k in range(len(ameta)) if ameta[k][0] == "D"]
    m = len(ameta)

    Tm = np.zeros((m, dim, dim)); Pr = np.zeros((m, dim))
    for k, (_, ti, r_, c_, s_) in enumerate(ameta):
        Tm[k, r_, c_] = s_; Pr[k, ti] = s_[np.searchsorted(c_, ridx)]

    b = Pr @ (H_fci @ e0)
    A = np.array([Pr @ ((H_fci @ Tm[j] - Tm[j] @ H_fci) @ e0) for j in range(m)]).T
    Ainv = np.linalg.inv(A)
    bp = Ainv @ b
    beta0 = float(np.linalg.norm(bp))

    He0 = H_fci @ e0
    T1e = np.array([Tm[i] @ e0 for i in range(m)])
    HT1e = np.array([H_fci @ T1e[i] for i in range(m)])
    T2e = np.zeros((m, m, dim)); HT2e = np.zeros((m, m, dim))
    for i in range(m):
        for j in range(i, m):
            T2e[i, j] = T2e[j, i] = Tm[i] @ T1e[j]
            HT2e[i, j] = HT2e[j, i] = H_fci @ T2e[i, j]

    C2 = np.zeros((m, m, m))
    for i in range(m):
        for j in range(i, m):
            v2 = (H_fci @ T2e[i, j]) - (Tm[i] @ HT1e[j]) - (Tm[j] @ HT1e[i]) + (Tm[i] @ (Tm[j] @ He0))
            C2[:, i, j] = C2[:, j, i] = Ainv @ (Pr @ v2)
    M2 = float(np.linalg.norm(C2.reshape(m, m * m), 2))
    C2T = 0.5 * (np.transpose(C2, (1, 0, 2)) + np.transpose(C2, (2, 1, 0)))
    best_th, M2_th = min(
        ((float(th), float(np.linalg.norm(((1.0 - th) * C2 + th * C2T).reshape(m, m * m), 2)))
         for th in np.linspace(0.0, 1.0, 201)),
        key=lambda x: x[1],
    )

    C3 = np.zeros((m, m, m, m))
    for i in range(m):
        for j in range(i, m):
            for k in range(j, m):
                if (ameta[i][0] == "D") and (ameta[j][0] == "D") and (ameta[k][0] == "D"):
                    continue
                v3 = (
                    (H_fci @ (Tm[i] @ T2e[j, k]))
                    - (Tm[i] @ HT2e[j, k]) - (Tm[j] @ HT2e[i, k]) - (Tm[k] @ HT2e[i, j])
                    + (Tm[i] @ (Tm[j] @ HT1e[k])) + (Tm[i] @ (Tm[k] @ HT1e[j])) + (Tm[j] @ (Tm[k] @ HT1e[i]))
                    - (Tm[i] @ (Tm[j] @ (Tm[k] @ He0)))
                )
                val3 = Ainv @ (Pr @ v3)
                if np.linalg.norm(val3) > 1e-14:
                    for p_ in set(permutations((i, j, k))):
                        C3[:, p_[0], p_[1], p_[2]] = val3
    M3 = float(np.linalg.norm(C3.reshape(m, m**3), 2))
    S4 = np.zeros_like(C3)
    for perm in permutations(range(4)):
        S4 += np.transpose(C3, perm)
    S4 /= 24.0
    eigs_Q4 = np.linalg.eigvalsh(S4.reshape(m * m, m * m))
    eig_min_Q4 = float(eigs_Q4[0]); eig_max_Q4 = float(eigs_Q4[-1])
    alpha4_neg_rig = max(0.0, -eig_min_Q4 / 6.0)

    C4 = np.zeros((m, m, m, m, m))
    for i_idx, i in enumerate(S_idx):
        for j_idx in range(i_idx, len(S_idx)):
            j = S_idx[j_idx]
            for k_idx in range(j_idx, len(S_idx)):
                k = S_idx[k_idx]
                for l_idx in range(k_idx, len(S_idx)):
                    l = S_idx[l_idx]
                    T3_jkl = Tm[j] @ T2e[k, l]
                    v4 = H_fci @ (Tm[i] @ T3_jkl)
                    v4 -= Tm[i] @ (H_fci @ T3_jkl) + Tm[j] @ (H_fci @ (Tm[i] @ T2e[k, l])) + Tm[k] @ (H_fci @ (Tm[i] @ T2e[j, l])) + Tm[l] @ (H_fci @ (Tm[i] @ T2e[j, k]))
                    v4 += Tm[i] @ (Tm[j] @ HT2e[k, l]) + Tm[i] @ (Tm[k] @ HT2e[j, l]) + Tm[i] @ (Tm[l] @ HT2e[j, k]) + Tm[j] @ (Tm[k] @ HT2e[i, l]) + Tm[j] @ (Tm[l] @ HT2e[i, k]) + Tm[k] @ (Tm[l] @ HT2e[i, j])
                    v4 -= Tm[i] @ (Tm[j] @ (Tm[k] @ HT1e[l])) + Tm[i] @ (Tm[j] @ (Tm[l] @ HT1e[k])) + Tm[i] @ (Tm[k] @ (Tm[l] @ HT1e[j])) + Tm[j] @ (Tm[k] @ (Tm[l] @ HT1e[i]))
                    v4 += Tm[i] @ (Tm[j] @ (Tm[k] @ (Tm[l] @ He0)))
                    val4 = Ainv @ (Pr @ v4)
                    if np.linalg.norm(val4) > 1e-14:
                        for p_ in set(permutations((i, j, k, l))):
                            C4[:, p_[0], p_[1], p_[2], p_[3]] = val4
    M4 = float(np.linalg.norm(C4.reshape(m, m**4), 2)) if len(S_idx) > 0 else 0.0

    def quad_beta_crit(m2, m3, m4):
        lo, hi = 0.0, 10.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if m2 * mid + 0.5 * m3 * mid**2 + (m4 / 6.0) * mid**3 < 1.0:
                lo = mid
            else:
                hi = mid
        rs = 0.5 * (lo + hi)
        return float(rs - 0.5 * m2 * rs**2 - (m3 / 6.0) * rs**3 - (m4 / 24.0) * rs**4), float(rs)

    beta_K, r_K = quad_beta_crit(M2, M3, M4)
    beta_B, r_B = quad_beta_crit(M2_th, 6.0 * alpha4_neg_rig, M4)

    # Also solve exact CCSD (t1*, t2*) by Newton's method & check e^{-T1*} H e^{T1*} dressed-CCD Schur complement!
    def eval_f_and_J(t):
        f_val = (
            bp + t
            + 0.5 * np.einsum("aij,i,j->a", C2, t, t)
            + (1.0/6.0) * np.einsum("aijk,i,j,k->a", C3, t, t, t)
            + (1.0/24.0) * np.einsum("aijkl,i,j,k,l->a", C4, t, t, t, t)
        )
        J_val = (
            np.eye(m)
            + np.einsum("aij,j->ai", C2, t)
            + 0.5 * np.einsum("aijk,j,k->ai", C3, t, t)
            + (1.0/6.0) * np.einsum("aijkl,j,k,l->ai", C4, t, t, t)
        )
        return A @ f_val, A @ J_val

    t_sol = np.zeros(m)
    for _ in range(30):
        fv, Jv = eval_f_and_J(t_sol)
        if np.linalg.norm(fv) < 1e-13: break
        t_sol -= np.linalg.solve(Jv, fv)
    fv_sol, Jv_sol = eval_f_and_J(t_sol)
    # Schur complement factorization at (t1*, t2*):
    J_SS = Jv_sol[np.ix_(S_idx, S_idx)]
    J_SD = Jv_sol[np.ix_(S_idx, D_idx)]
    J_DS = Jv_sol[np.ix_(D_idx, S_idx)]
    J_DD = Jv_sol[np.ix_(D_idx, D_idx)]
    S_schur = J_SS - J_SD @ np.linalg.solve(J_DD, J_DS)
    det_full = float(np.linalg.det(Jv_sol))
    det_prod = float(np.linalg.det(J_DD) * np.linalg.det(S_schur))
    schur_rel_err = abs(det_full - det_prod) / max(1.0, abs(det_full))

    # Dressed Hamiltonian Hbar(t1*) = e^{-T1*} H e^{T1*} CCD Kantorovich ratio at t2=0!
    T1mat = sum(t_sol[k] * Tm[k] for k in S_idx)
    expT1 = np.eye(dim); expmT1 = np.eye(dim); tk = np.eye(dim); mtk = np.eye(dim)
    for ord_ in range(1, 5):
        tk = (tk @ T1mat) / float(ord_); expT1 += tk
        mtk = -(mtk @ T1mat) / float(ord_); expmT1 += mtk
    Hbar = expmT1 @ H_fci @ expT1
    # Pure CCD for Hbar in doubles D_idx:
    nD = len(D_idx)
    PrD = Pr[D_idx]; TmD = Tm[D_idx]
    bD = PrD @ (Hbar @ e0)
    AD = np.array([PrD @ ((Hbar @ TmD[j] - TmD[j] @ Hbar) @ e0) for j in range(nD)]).T
    ADinv = np.linalg.inv(AD)
    betaD = float(np.linalg.norm(ADinv @ bD))
    Hbe0 = Hbar @ e0; TDe0 = [TmD[i] @ e0 for i in range(nD)]; HbTDe0 = [Hbar @ TDe0[i] for i in range(nD)]
    CD2 = np.zeros((nD, nD, nD))
    for i in range(nD):
        for j in range(i, nD):
            v2 = (Hbar @ (TmD[i] @ TDe0[j])) - (TmD[i] @ HbTDe0[j]) - (TmD[j] @ HbTDe0[i]) + (TmD[i] @ (TmD[j] @ Hbe0))
            CD2[:, i, j] = CD2[:, j, i] = ADinv @ (PrD @ v2)
    MD2 = float(np.linalg.norm(CD2.reshape(nD, nD * nD), 2))
    dressed_ccd_kant = 2.0 * MD2 * betaD

    return {
        "name": name, "m": m, "nS": len(S_idx), "nD": nD,
        "beta0": beta0, "M2": M2, "best_th": best_th, "M2_th": M2_th,
        "M3": M3, "eig_min_Q4": eig_min_Q4, "eig_max_Q4": eig_max_Q4, "alpha4_neg_rig": alpha4_neg_rig,
        "M4": M4, "beta_K": beta_K, "r_K": r_K, "beta_B": beta_B, "r_B": r_B,
        "kant_ratio": beta0 / beta_K, "brouwer_ratio": beta0 / beta_B, "gain": beta_B / beta_K,
        "t1_norm": float(np.linalg.norm(t_sol[S_idx])), "t2_norm": float(np.linalg.norm(t_sol[D_idx])),
        "t_total_norm": float(np.linalg.norm(t_sol)),
        "dressed_ccd_beta0": betaD, "dressed_ccd_M2": MD2, "dressed_ccd_kant": dressed_ccd_kant,
        "schur_det_rel_err": schur_rel_err,
    }


def main():
    out = {"beh2_c2v_ccsd": [], "h4_trap15_ccsd": []}
    for z in [2.50, 2.62, 2.65, 2.70, 2.72, 2.74, 2.75, 2.80]:
        y = 2.54 - 0.46 * z
        atoms = [("Be", (0.0, 0.0, 0.0)), ("H", (0.0, y, z)), ("H", (0.0, -y, z))]
        S, Hc, ERI, _ = compute_sto3g_integrals(atoms); _, _, C = run_rhf(S, Hc, ERI, 3)
        h_so, g_so, _ = build_active_space_spinorb(Hc, ERI, C, [0], [1, 2, 3, 4])
        r = full_ccsd_and_nested_schur(f"BeH2_z={z:.2f}", h_so, g_so, 4)
        r["z"] = z; out["beh2_c2v_ccsd"].append(r)
        print(f"  {r['name']:14s}: Kant={r['kant_ratio']:.4f}, Brouwer={r['brouwer_ratio']:.4f} ({r['gain']:.2f}x) | ||t1*||={r['t1_norm']:.4f}, dressed_CCD_Kant={r['dressed_ccd_kant']:.4f}, schur_err={r['schur_det_rel_err']:.1e}")

    for R2 in [2.6, 2.4, 2.2, 2.0, 1.9]:
        R1 = 1.5
        atoms = [("H", (-R1/2, -R2/2, 0.0)), ("H", (R1/2, -R2/2, 0.0)),
                 ("H", (R1/2 + 0.15, R2/2, 0.0)), ("H", (-R1/2 + 0.06, R2/2 + 0.10, 0.0))]
        S, Hc, ERI, _ = compute_sto3g_integrals(atoms); _, _, C = run_rhf(S, Hc, ERI, 2)
        h_so, g_so, _ = build_active_space_spinorb(Hc, ERI, C, [], [0, 1, 2, 3])
        r = full_ccsd_and_nested_schur(f"H4_trap_R2={R2:.1f}", h_so, g_so, 4)
        r["R2"] = R2; out["h4_trap15_ccsd"].append(r)
        print(f"  {r['name']:14s}: Kant={r['kant_ratio']:.4f}, Brouwer={r['brouwer_ratio']:.4f} ({r['gain']:.2f}x) | ||t1*||={r['t1_norm']:.4f}, dressed_CCD_Kant={r['dressed_ccd_kant']:.4f}, schur_err={r['schur_det_rel_err']:.1e}")

    p = Path("Conjectures/CoupledCluster/data/stage4_ccsd_benchmarks.json")
    p.write_text(json.dumps(out, indent=2))
    print(f"Saved {p}")


if __name__ == "__main__":
    main()
