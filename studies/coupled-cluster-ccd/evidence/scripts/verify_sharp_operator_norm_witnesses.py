"""
verify_sharp_operator_norm_witnesses.py --
Reproducibly compute and save explicit unit witness vectors u* (||u*||_2 = 1)
establishing strict lower bounds L_op >= ||C2(u*, u*)||_2 for the preconditioned
quadratic CCSD tensor C2 on STO-3G BeH2 (z=2.74) and 26D oblique-trapezoid H4
(R2=1.9), plus BeH2 (z=2.70) and H4 (R2=2.2) for comparison.

Output: Conjectures/CoupledCluster/data/stage4_sharp_norm_witnesses.json
"""
from __future__ import annotations
import json, math, sys
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from w46_real_molecules_benchmark import (
    compute_sto3g_integrals, run_rhf, build_active_space_spinorb, build_fci_sz0
)
from sqtools import apply_string


def build_preconditioned_C2(h_so, g_so, n_occ_so: int):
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
    ameta = [exc_meta[k] for k in range(len(exc_meta)) if mask[k]]
    m = len(ameta)

    Tm = np.zeros((m, dim, dim)); Pr = np.zeros((m, dim))
    for k, (_, ti, r_, c_, s_) in enumerate(ameta):
        Tm[k, r_, c_] = s_; Pr[k, ti] = s_[np.searchsorted(c_, ridx)]

    b = Pr @ (H_fci @ e0)
    A = np.array([Pr @ ((H_fci @ Tm[j] - Tm[j] @ H_fci) @ e0) for j in range(m)]).T
    Ainv = np.linalg.inv(A)
    beta0 = float(np.linalg.norm(Ainv @ b))

    He0 = H_fci @ e0
    T1e = np.array([Tm[i] @ e0 for i in range(m)])
    HT1e = np.array([H_fci @ T1e[i] for i in range(m)])
    T2e = np.zeros((m, m, dim))
    for i in range(m):
        for j in range(i, m):
            T2e[i, j] = T2e[j, i] = Tm[i] @ T1e[j]

    C2 = np.zeros((m, m, m))
    for i in range(m):
        for j in range(i, m):
            v2 = (H_fci @ T2e[i, j]) - (Tm[i] @ HT1e[j]) - (Tm[j] @ HT1e[i]) + (Tm[i] @ (Tm[j] @ He0))
            C2[:, i, j] = C2[:, j, i] = Ainv @ (Pr @ v2)
    M2_flat = float(np.linalg.norm(C2.reshape(m, m * m), 2))
    return C2, beta0, M2_flat


def find_sharp_witness(C2: np.ndarray, n_starts: int = 40, seed: int = 2026):
    m = C2.shape[0]
    rng = np.random.default_rng(seed)

    def neg_val_and_grad(x):
        nrm = np.linalg.norm(x)
        u = x / nrm
        w = np.einsum("ijk,j,k->i", C2, u, u)
        val = float(np.linalg.norm(w))
        if val < 1e-15:
            return 0.0, np.zeros_like(x)
        # d/du (||C2(u,u)||) = 2 * C2[:, :, :] contracted with w/||w|| and u
        g_u = 2.0 * np.einsum("i,ijk,k->j", w / val, C2, u)
        # Chain rule for u = x / ||x||
        g_x = (g_u - float(np.dot(g_u, u)) * u) / nrm
        return -val, -g_x

    best_val = -1.0
    best_u = None
    for s in range(n_starts):
        x0 = rng.standard_normal(m)
        x0 /= np.linalg.norm(x0)
        res = minimize(neg_val_and_grad, x0, jac=True, method="BFGS", options={"gtol": 1e-12, "maxiter": 500})
        u = res.x / np.linalg.norm(res.x)
        val = float(np.linalg.norm(np.einsum("ijk,j,k->i", C2, u, u)))
        if val > best_val:
            best_val = val
            best_u = u
    return best_u, best_val


def main():
    results = []
    cases = [
        ("BeH2_z=2.70", "beh2", 2.70),
        ("BeH2_z=2.74", "beh2", 2.74),
        ("H4_trap_R2=2.2", "h4", 2.2),
        ("H4_trap_R2=1.9", "h4", 1.9),
    ]
    for name, kind, param in cases:
        if kind == "beh2":
            z = param
            y = 2.54 - 0.46 * z
            atoms = [("Be", (0.0, 0.0, 0.0)), ("H", (0.0, y, z)), ("H", (0.0, -y, z))]
            S, Hc, ERI, _ = compute_sto3g_integrals(atoms); _, _, C = run_rhf(S, Hc, ERI, 3)
            h_so, g_so, _ = build_active_space_spinorb(Hc, ERI, C, [0], [1, 2, 3, 4])
        else:
            R1, R2 = 1.5, param
            atoms = [("H", (-R1/2, -R2/2, 0.0)), ("H", (R1/2, -R2/2, 0.0)),
                     ("H", (R1/2 + 0.15, R2/2, 0.0)), ("H", (-R1/2 + 0.06, R2/2 + 0.10, 0.0))]
            S, Hc, ERI, _ = compute_sto3g_integrals(atoms); _, _, C = run_rhf(S, Hc, ERI, 2)
            h_so, g_so, _ = build_active_space_spinorb(Hc, ERI, C, [], [0, 1, 2, 3])
        C2, beta0, M2_flat = build_preconditioned_C2(h_so, g_so, 4)
        u_star, L_witness = find_sharp_witness(C2)
        thresh = 1.0 / (2.0 * beta0)
        # Conservative downward rounding to 4 decimal places
        L_lo_4dp = math.floor(L_witness * 1e4) / 1e4
        rec = {
            "name": name,
            "dim": int(C2.shape[0]),
            "beta0": beta0,
            "M2_flat": M2_flat,
            "kantorovich_quad_threshold_1_over_2beta0": thresh,
            "L_op_witness_lower_bound": L_witness,
            "L_op_lower_bound_4dp_floor": L_lo_4dp,
            "two_L_witness_beta0": 2.0 * L_witness * beta0,
            "exceeds_sharp_quad_kantorovich": bool(2.0 * L_witness * beta0 > 1.0),
            "u_witness_norm": float(np.linalg.norm(u_star)),
            "u_witness": [float(v) for v in u_star],
        }
        results.append(rec)
        print(
            f"{name:15s}: L_wit={L_witness:.10f} (floor4={L_lo_4dp:.4f}), "
            f"1/(2*beta0)={thresh:.10f}, 2*L_wit*beta0={2*L_witness*beta0:.6f}, "
            f"exceeds_sharp={rec['exceeds_sharp_quad_kantorovich']}"
        )

    out_path = Path("Conjectures/CoupledCluster/data/stage4_sharp_norm_witnesses.json")
    out_path.write_text(json.dumps({"witnesses": results}, indent=2))
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
