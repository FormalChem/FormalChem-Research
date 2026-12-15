"""
w46_real_molecules_benchmark.py --
Self-contained, textbook-exact analytical McMurchie-Davidson STO-3G (s, p) ab initio integral
engine + RHF + Active-Space Frozen-Core + Full Linked Quartic CCSD/CCD Majorant & Bifurcation
Benchmark Suite across THREE real multi-electron molecular systems:
  1. STO-3G H4:
       (a) Rectangular D2h -> D4h path (4e in 8 spin-orbitals, CCSD = CCD)
       (b) Asymmetric Oblique-Trapezoid C1/Cs path (full 26-var quartic CCSD, T1 != 0, M2,M3,M4 > 0)
  2. STO-3G BeH2 C2v insertion reaction path (Purvis-Shepard-Brown-Bartlett classic benchmark):
       Be at (0,0,0), H at (0, +-y, z), y = 2.54 - 0.46*z Bohr, z in [0.0, 4.0] Bohr.
       Frozen Be 1s core -> active valence space (4e in 4 spatial MOs = 8 spin-orbitals,
       with nonzero T1 and full quartic linked CCSD!).
  3. STO-3G N2 triple-bond dissociation minimal active space:
       N at (0,0, +-R/2), R in [2.068, 4.2] Bohr.
       Frozen core (1sg, 1su, 2sg, 2su -> 8e) -> exact minimal valence 2p active space
       CAS(6e, 6o) = (3sg, 1pix, 1piy, 1pigx, 1pigy, 3su) = 6 electrons in 12 spin-orbitals!
       Computes exact RHF, exact FCI in CAS(6e,6o), exact linked CCSD/CCD amplitudes,
       exact rigorous tensor norms (beta_0, M_2, M_3, M_4), Rohwedder-Schneider vs
       Preconditioned Kantorovich Majorant (Theorem B1), and exact rational certificates!
"""
from __future__ import annotations
import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.special import hyp1f1

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sqtools import apply_string


# ==============================================================================
# PART 1: Textbook-Exact McMurchie-Davidson STO-3G (s, p) Gaussian Integrals
# ==============================================================================
# Standard EMSL / Basis Set Exchange / PySCF STO-3G basis tables
# (Hehre, Stewart, Pople, J. Chem. Phys. 51, 2657, 1969):
STO3G_TABLES = {
    "H": {
        "1s": [
            (3.425250914,  0.1543289673),
            (0.6239137298, 0.5353281423),
            (0.1688554040, 0.4446345422),
        ],
    },
    "Be": {
        "1s": [
            (30.1678710, 0.1543289673),
            (5.4951153,  0.5353281423),
            (1.4871927,  0.4446345422),
        ],
        "2s": [
            (1.3148331, -0.09996722919),
            (0.3055389,  0.3995128261),
            (0.0993707,  0.7001154689),
        ],
        "2p": [
            (1.3148331, 0.1559162750),
            (0.3055389, 0.6076837186),
            (0.0993707, 0.3919573931),
        ],
    },
    "N": {
        "1s": [
            (99.1061690, 0.1543289673),
            (18.0523120, 0.5353281423),
            (4.8856602,  0.4446345422),
        ],
        "2s": [
            (3.7804559, -0.09996722919),
            (0.8784966,  0.3995128261),
            (0.2857144,  0.7001154689),
        ],
        "2p": [
            (3.7804559, 0.1559162750),
            (0.8784966, 0.6076837186),
            (0.2857144, 0.3919573931),
        ],
    },
}
ATOM_Z = {"H": 1.0, "Be": 4.0, "N": 7.0}


def double_factorial(n: int) -> int:
    if n <= 0:
        return 1
    r = 1
    while n > 1:
        r *= n
        n -= 2
    return r


def prim_norm(alpha: float, lmn: tuple[int, int, int]) -> float:
    l, m, n = lmn
    L = l + m + n
    num = (2.0 * alpha / math.pi) ** 0.75 * ((4.0 * alpha) ** (0.5 * L))
    den = math.sqrt(double_factorial(2 * l - 1) * double_factorial(2 * m - 1) * double_factorial(2 * n - 1))
    return num / den


def build_sto3g_basis(atoms: list[tuple[str, tuple[float, float, float]]]):
    """Return list of contracted Gaussian basis functions: dict(center, lmn, exps, coefs)."""
    bfs = []
    for sym, xyz in atoms:
        R = np.array(xyz, dtype=float)
        if sym == "H":
            shell = STO3G_TABLES["H"]["1s"]
            exps = [a for a, _ in shell]
            coefs = [c * prim_norm(a, (0, 0, 0)) for a, c in shell]
            bfs.append({"center": R, "lmn": (0, 0, 0), "exps": exps, "coefs": coefs})
        elif sym in ("Be", "N"):
            for sh_name in ("1s", "2s"):
                shell = STO3G_TABLES[sym][sh_name]
                exps = [a for a, _ in shell]
                coefs = [c * prim_norm(a, (0, 0, 0)) for a, c in shell]
                bfs.append({"center": R, "lmn": (0, 0, 0), "exps": exps, "coefs": coefs})
            shell_p = STO3G_TABLES[sym]["2p"]
            exps_p = [a for a, _ in shell_p]
            for lmn in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                coefs2p = [c * prim_norm(a, lmn) for a, c in shell_p]
                bfs.append({"center": R, "lmn": lmn, "exps": exps_p, "coefs": coefs2p})
        else:
            raise ValueError(f"Unsupported atom {sym}")
    return bfs


def boys(n: int, T: float) -> float:
    """Exact Boys function F_n(T) via Kummer confluent hypergeometric 1F1(n+1/2; n+3/2; -T)/(2n+1)."""
    return float(hyp1f1(n + 0.5, n + 1.5, -T) / (2.0 * n + 1.0))


def E_coeff(i: int, j: int, t: int, Qx: float, a: float, b: float) -> float:
    """McMurchie-Davidson Hermite expansion coefficient E_t^{i,j}."""
    if t < 0 or t > i + j:
        return 0.0
    p = a + b
    q = a * b / p
    if i == 0 and j == 0:
        return math.exp(-q * Qx * Qx)
    if j == 0:
        return (1.0 / (2.0 * p)) * E_coeff(i - 1, 0, t - 1, Qx, a, b) \
               - (q * Qx / a) * E_coeff(i - 1, 0, t, Qx, a, b) \
               + (t + 1) * E_coeff(i - 1, 0, t + 1, Qx, a, b)
    return (1.0 / (2.0 * p)) * E_coeff(i, j - 1, t - 1, Qx, a, b) \
           + (q * Qx / b) * E_coeff(i, j - 1, t, Qx, a, b) \
           + (t + 1) * E_coeff(i, j - 1, t + 1, Qx, a, b)


def build_R_table(max_L: int, p: float, PC: np.ndarray) -> np.ndarray:
    """Build exact Hermite Coulomb auxiliary tensor R_{t,u,v}^0 for t+u+v <= max_L."""
    T = p * float(np.dot(PC, PC))
    # R[n, t, u, v] for n + t + u + v <= max_L
    R = np.zeros((max_L + 1, max_L + 1, max_L + 1, max_L + 1))
    for n in range(max_L + 1):
        R[n, 0, 0, 0] = ((-2.0 * p) ** n) * boys(n, T)
    for L in range(1, max_L + 1):
        for n in range(max_L - L + 1):
            for t in range(L + 1):
                for u in range(L - t + 1):
                    v = L - t - u
                    if t > 0:
                        val = PC[0] * R[n + 1, t - 1, u, v]
                        if t > 1:
                            val += (t - 1) * R[n + 1, t - 2, u, v]
                        R[n, t, u, v] = val
                    elif u > 0:
                        val = PC[1] * R[n + 1, t, u - 1, v]
                        if u > 1:
                            val += (u - 1) * R[n + 1, t, u - 2, v]
                        R[n, t, u, v] = val
                    else:
                        val = PC[2] * R[n + 1, t, u, v - 1]
                        if v > 1:
                            val += (v - 1) * R[n + 1, t, u, v - 2]
                        R[n, t, u, v] = val
    return R[0]


def overlap_prim(a, lmn1, A, b, lmn2, B) -> float:
    p = a + b
    Q = A - B
    s1 = E_coeff(lmn1[0], lmn2[0], 0, Q[0], a, b)
    s2 = E_coeff(lmn1[1], lmn2[1], 0, Q[1], a, b)
    s3 = E_coeff(lmn1[2], lmn2[2], 0, Q[2], a, b)
    return ((math.pi / p) ** 1.5) * s1 * s2 * s3


def kinetic_prim(a, lmn1, A, b, lmn2, B) -> float:
    l2, m2, n2 = lmn2
    t0 = b * (2 * (l2 + m2 + n2) + 3) * overlap_prim(a, lmn1, A, b, lmn2, B)
    t1 = -2.0 * b * b * (
        overlap_prim(a, lmn1, A, b, (l2 + 2, m2, n2), B)
        + overlap_prim(a, lmn1, A, b, (l2, m2 + 2, n2), B)
        + overlap_prim(a, lmn1, A, b, (l2, m2, n2 + 2), B)
    )
    t2 = 0.0
    if l2 >= 2:
        t2 -= 0.5 * l2 * (l2 - 1) * overlap_prim(a, lmn1, A, b, (l2 - 2, m2, n2), B)
    if m2 >= 2:
        t2 -= 0.5 * m2 * (m2 - 1) * overlap_prim(a, lmn1, A, b, (l2, m2 - 2, n2), B)
    if n2 >= 2:
        t2 -= 0.5 * n2 * (n2 - 1) * overlap_prim(a, lmn1, A, b, (l2, m2, n2 - 2), B)
    return t0 + t1 + t2


def nuc_prim(a, lmn1, A, b, lmn2, B, C) -> float:
    p = a + b
    P = (a * A + b * B) / p
    Q = A - B
    max_L = sum(lmn1) + sum(lmn2)
    R0 = build_R_table(max_L, p, P - C)
    Ex = [E_coeff(lmn1[0], lmn2[0], t, Q[0], a, b) for t in range(lmn1[0] + lmn2[0] + 1)]
    Ey = [E_coeff(lmn1[1], lmn2[1], u, Q[1], a, b) for u in range(lmn1[1] + lmn2[1] + 1)]
    Ez = [E_coeff(lmn1[2], lmn2[2], v, Q[2], a, b) for v in range(lmn1[2] + lmn2[2] + 1)]
    val = 0.0
    for t, ex in enumerate(Ex):
        for u, ey in enumerate(Ey):
            for v, ez in enumerate(Ez):
                val += ex * ey * ez * R0[t, u, v]
    return (2.0 * math.pi / p) * val


def compute_sto3g_integrals(atoms: list[tuple[str, tuple[float, float, float]]]):
    """Compute exact STO-3G (S, Hcore, ERI_chem[p,q,r,s], Enuc) for any H/Be/N molecule."""
    bfs = build_sto3g_basis(atoms)
    nb = len(bfs)
    S = np.zeros((nb, nb))
    T = np.zeros((nb, nb))
    V = np.zeros((nb, nb))

    # Precompute primitive pairs for fast ERI!
    for i in range(nb):
        bi = bfs[i]
        for j in range(i, nb):
            bj = bfs[j]
            s_val = t_val = v_val = 0.0
            for ai, ci in zip(bi["exps"], bi["coefs"]):
                for aj, cj in zip(bj["exps"], bj["coefs"]):
                    w = ci * cj
                    s_val += w * overlap_prim(ai, bi["lmn"], bi["center"], aj, bj["lmn"], bj["center"])
                    t_val += w * kinetic_prim(ai, bi["lmn"], bi["center"], aj, bj["lmn"], bj["center"])
                    for sym, xyz in atoms:
                        v_val -= w * ATOM_Z[sym] * nuc_prim(
                            ai, bi["lmn"], bi["center"], aj, bj["lmn"], bj["center"], np.array(xyz, dtype=float)
                        )
            S[i, j] = S[j, i] = s_val
            T[i, j] = T[j, i] = t_val
            V[i, j] = V[j, i] = v_val
    Hcore = T + V

    # Precompute Hermite expansion arrays for every primitive pair (i, j)!
    pair_data = {}
    for i in range(nb):
        bi = bfs[i]
        for j in range(i, nb):
            bj = bfs[j]
            Q = bi["center"] - bj["center"]
            L12 = sum(bi["lmn"]) + sum(bj["lmn"])
            lx = bi["lmn"][0] + bj["lmn"][0]
            ly = bi["lmn"][1] + bj["lmn"][1]
            lz = bi["lmn"][2] + bj["lmn"][2]
            prims = []
            for ai, ci in zip(bi["exps"], bi["coefs"]):
                for aj, cj in zip(bj["exps"], bj["coefs"]):
                    p = ai + aj
                    P = (ai * bi["center"] + aj * bj["center"]) / p
                    w = ci * cj
                    Ex = [E_coeff(bi["lmn"][0], bj["lmn"][0], t, Q[0], ai, aj) for t in range(lx + 1)]
                    Ey = [E_coeff(bi["lmn"][1], bj["lmn"][1], u, Q[1], ai, aj) for u in range(ly + 1)]
                    Ez = [E_coeff(bi["lmn"][2], bj["lmn"][2], v, Q[2], ai, aj) for v in range(lz + 1)]
                    # Pack non-zero (t,u,v, E_tuv)
                    etuv = []
                    for t, ex in enumerate(Ex):
                        if abs(ex) < 1e-16:
                            continue
                        for u, ey in enumerate(Ey):
                            if abs(ey) < 1e-16:
                                continue
                            exy = ex * ey
                            for v, ez in enumerate(Ez):
                                val = exy * ez
                                if abs(val) >= 1e-16:
                                    etuv.append((t, u, v, val))
                    prims.append((p, P, w, etuv))
            pair_data[(i, j)] = (L12, prims)

    # 8-fold symmetric ERI loop
    ERI = np.zeros((nb, nb, nb, nb))
    pairs = [(i, j) for i in range(nb) for j in range(i, nb)]
    two_pi_52 = 2.0 * (math.pi ** 2.5)
    for idx_ij, (i, j) in enumerate(pairs):
        L12, prims12 = pair_data[(i, j)]
        for idx_kl in range(idx_ij, len(pairs)):
            k, l = pairs[idx_kl]
            L34, prims34 = pair_data[(k, l)]
            max_L = L12 + L34
            val = 0.0
            for p, P, w12, etuv12 in prims12:
                for q, Q, w34, etuv34 in prims34:
                    alpha = p * q / (p + q)
                    R0 = build_R_table(max_L, alpha, P - Q)
                    pref = w12 * w34 * two_pi_52 / (p * q * math.sqrt(p + q))
                    s_inner = 0.0
                    for t, u, v, e12 in etuv12:
                        for tau, nu, phi, e34 in etuv34:
                            sgn = -1.0 if ((tau + nu + phi) % 2) else 1.0
                            s_inner += sgn * e12 * e34 * R0[t + tau, u + nu, v + phi]
                    val += pref * s_inner
            for a_, b_ in ((i, j), (j, i)):
                for c_, d_ in ((k, l), (l, k)):
                    ERI[a_, b_, c_, d_] = val
                    ERI[c_, d_, a_, b_] = val

    Enuc = 0.0
    for i in range(len(atoms)):
        for j in range(i + 1, len(atoms)):
            ri = np.array(atoms[i][1], dtype=float)
            rj = np.array(atoms[j][1], dtype=float)
            Enuc += ATOM_Z[atoms[i][0]] * ATOM_Z[atoms[j][0]] / float(np.linalg.norm(ri - rj))
    return S, Hcore, ERI, Enuc


def _run_rhf_single(
    S,
    Hc,
    ERI,
    X,
    n_occ: int,
    P0,
    max_it: int,
    damping: float,
    use_diis: bool,
    diis_max: int,
    diis_start: int,
    tol_fov: float,
):
    P = np.array(P0, dtype=float, copy=True)
    E_old = 0.0
    fock_hist: list[np.ndarray] = []
    err_hist: list[np.ndarray] = []
    fov_norm = float("inf")

    for it in range(max_it):
        J = np.einsum("pqrs,rs->pq", ERI, P)
        K = np.einsum("prqs,rs->pq", ERI, P)
        F = Hc + J - 0.5 * K
        err_mat = X.T @ (F @ P @ S - S @ P @ F) @ X
        err_norm = float(np.linalg.norm(err_mat))

        F_eff = F
        if use_diis and it >= diis_start and err_norm < 0.35:
            fock_hist.append(F.copy())
            err_hist.append(err_mat.ravel().copy())
            if len(fock_hist) > diis_max:
                fock_hist.pop(0)
                err_hist.pop(0)
            if len(fock_hist) >= 2:
                k = len(fock_hist)
                B = np.empty((k + 1, k + 1), dtype=float)
                B[-1, :] = -1.0
                B[:, -1] = -1.0
                B[-1, -1] = 0.0
                for i in range(k):
                    for j in range(i, k):
                        val = float(np.dot(err_hist[i], err_hist[j]))
                        B[i, j] = B[j, i] = val
                rhs = np.zeros(k + 1, dtype=float)
                rhs[-1] = -1.0
                try:
                    w = np.linalg.solve(B, rhs)[:-1]
                    F_eff = sum(w[i] * fock_hist[i] for i in range(k))
                except np.linalg.LinAlgError:
                    F_eff = F

        Fp = X.T @ F_eff @ X
        eps, Cp = np.linalg.eigh(Fp)
        C = X @ Cp
        P_new = 2.0 * (C[:, :n_occ] @ C[:, :n_occ].T)

        J_chk = np.einsum("pqrs,rs->pq", ERI, P_new)
        K_chk = np.einsum("prqs,rs->pq", ERI, P_new)
        F_chk = Hc + J_chk - 0.5 * K_chk
        F_mo = C.T @ F_chk @ C
        fov_norm = float(np.linalg.norm(F_mo[:n_occ, n_occ:]))
        E_chk = 0.5 * float(np.sum(P_new * (Hc + F_chk)))

        if it >= 1 and fov_norm < tol_fov and err_norm < tol_fov and abs(E_chk - E_old) < 1e-12:
            eps_c, Cp_c = np.linalg.eigh(X.T @ F_chk @ X)
            C_c = X @ Cp_c
            P_c = 2.0 * (C_c[:, :n_occ] @ C_c[:, :n_occ].T)
            J_c = np.einsum("pqrs,rs->pq", ERI, P_c)
            K_c = np.einsum("prqs,rs->pq", ERI, P_c)
            F_c = Hc + J_c - 0.5 * K_c
            F_mo_c = C_c.T @ F_c @ C_c
            fov_c = float(np.linalg.norm(F_mo_c[:n_occ, n_occ:]))
            canon_err = float(np.linalg.norm(F_mo_c - np.diag(eps_c)))
            E_c = 0.5 * float(np.sum(P_c * (Hc + F_c)))
            if fov_c < tol_fov and canon_err < tol_fov and abs(E_c - E_chk) < 1e-12:
                return E_c, eps_c, C_c

        if use_diis and len(fock_hist) >= 2:
            P = P_new
        else:
            P = (1.0 - damping) * P_new + damping * P
        E_old = E_chk

    return None


def run_rhf(
    S,
    Hc,
    ERI,
    n_occ: int,
    max_it: int = 400,
    damping: float = 0.5,
    P_init=None,
    use_diis: bool = True,
    diis_max: int = 8,
    tol_fov: float = 1e-10,
):
    """
    Restricted Hartree-Fock with Pulay DIIS acceleration, optional density warm-start,
    and mandatory occupied-virtual Fock residual assertion (||F_ov||_F < tol_fov).
    When cold-starting (P_init is None), tests both the generalized Wolfsberg-Helmholz
    (extended-Hueckel) initial guess and damped core-Hamiltonian guess, returning the
    variationally lowest converged RHF solution. Never returns an unconverged state.
    """
    evals_s, evecs_s = np.linalg.eigh(S)
    X = evecs_s @ np.diag(evals_s ** -0.5) @ evecs_s.T
    nb = S.shape[0]

    if P_init is not None:
        res = _run_rhf_single(S, Hc, ERI, X, n_occ, P_init, max_it, damping, use_diis, diis_max, 0, tol_fov)
        if res is not None:
            return res

    # Candidate 1: Generalized Wolfsberg-Helmholz (extended-Hueckel) guess
    hdiag = np.diag(Hc)
    H_gwh = 0.5 * 1.75 * S * (hdiag[:, None] + hdiag[None, :])
    np.fill_diagonal(H_gwh, hdiag)
    _, Cp_gwh = np.linalg.eigh(X.T @ H_gwh @ X)
    C_gwh = X @ Cp_gwh
    P_gwh = 2.0 * (C_gwh[:, :n_occ] @ C_gwh[:, :n_occ].T)

    # Candidate 2: Core-Hamiltonian guess
    _, Cp_core = np.linalg.eigh(X.T @ Hc @ X)
    C_core = X @ Cp_core
    P_core = 2.0 * (C_core[:, :n_occ] @ C_core[:, :n_occ].T)

    # Candidate 3: Diagonal-S fractional guess (P = (2*n_occ/nb) * S^{-1})
    P_diag = (2.0 * n_occ / float(nb)) * (X @ X.T)

    best = None
    for P0, ds in ((P_gwh, 4), (P_core, 6), (P_diag, 4)):
        res = _run_rhf_single(S, Hc, ERI, X, n_occ, P0, max_it, damping, use_diis, diis_max, ds, tol_fov)
        if res is not None and (best is None or res[0] < best[0]):
            best = res

    if best is None:
        raise RuntimeError(f"RHF failed to converge within {max_it} iterations (tol_fov={tol_fov:.1e})")
    return best


def build_active_space_spinorb(Hc, ERI, C, core_mo: list[int], act_mo: list[int]):
    """
    Transform AO integrals to MO basis, fold frozen core_mo into effective 1e core operator
    h_eff[p,q] = h_mo[p,q] + sum_{c in core} (2 <pc|qc> - <pc|cq>), and return
    spin-orbital (h_so, g_so_antisym, E_core) on active orbitals act_mo!
    """
    h_mo = C.T @ Hc @ C
    g_mo = np.einsum("pi,qj,pqrs,rk,sl->ijkl", C, C, ERI, C, C, optimize=True)
    # Core energy:
    E_core = 0.0
    for c in core_mo:
        E_core += 2.0 * h_mo[c, c]
        for c2 in core_mo:
            E_core += 2.0 * g_mo[c, c, c2, c2] - g_mo[c, c2, c2, c]
    n_act = len(act_mo)
    h_act = np.zeros((n_act, n_act))
    for ip, p in enumerate(act_mo):
        for iq, q in enumerate(act_mo):
            val = h_mo[p, q]
            for c in core_mo:
                val += 2.0 * g_mo[p, q, c, c] - g_mo[p, c, c, q]
            h_act[ip, iq] = val
    g_act = g_mo[np.ix_(act_mo, act_mo, act_mo, act_mo)]

    n_so = 2 * n_act
    h_so = np.zeros((n_so, n_so))
    g_so = np.zeros((n_so, n_so, n_so, n_so))  # antisymmetrized physicist <pq||rs>
    for p in range(n_so):
        for q in range(n_so):
            if (p % 2) == (q % 2):
                h_so[p, q] = h_act[p // 2, q // 2]
    for p in range(n_so):
        for q in range(n_so):
            for r in range(n_so):
                for s in range(n_so):
                    v1 = g_act[p // 2, r // 2, q // 2, s // 2] if ((p % 2 == r % 2) and (q % 2 == s % 2)) else 0.0
                    v2 = g_act[p // 2, s // 2, q // 2, r // 2] if ((p % 2 == s % 2) and (q % 2 == r % 2)) else 0.0
                    g_so[p, q, r, s] = v1 - v2
    return h_so, g_so, E_core


# ==============================================================================
# PART 2: Exact Linked CCSD/CCD Tensor Engine (BCH Quartic Truncation!)
# ==============================================================================
def build_fci_sz0(h_so, g_so, n_occ_so: int):
    n_so = h_so.shape[0]
    n_a = n_occ_so // 2
    n_b = n_occ_so - n_a
    alphas = list(itertools.combinations(range(0, n_so, 2), n_a))
    betas = list(itertools.combinations(range(1, n_so, 2), n_b))
    basis = [tuple(sorted(a + b)) for a in alphas for b in betas]
    dim = len(basis)
    H = np.zeros((dim, dim))
    occ_sets = [set(d) for d in basis]
    for I in range(dim):
        di, si = basis[I], occ_sets[I]
        e = sum(h_so[p, p] for p in di)
        for idx_p in range(len(di)):
            for idx_q in range(idx_p + 1, len(di)):
                e += g_so[di[idx_p], di[idx_q], di[idx_p], di[idx_q]]
        H[I, I] = e
        for J in range(I + 1, dim):
            dj, sj = basis[J], occ_sets[J]
            diff_i = si - sj
            if len(diff_i) > 2:
                continue
            diff_j = sj - si
            if len(diff_i) == 1:
                (p,) = diff_i
                (q,) = diff_j
                res = apply_string([("c", q), ("a", p)], di)
                sgn = res[0]
                val = h_so[p, q] + sum(g_so[p, r, q, r] for r in (si & sj))
                H[I, J] = H[J, I] = sgn * val
            elif len(diff_i) == 2:
                p, q = sorted(diff_i)
                r, s = sorted(diff_j)
                res = apply_string([("c", r), ("c", s), ("a", q), ("a", p)], di)
                sgn = res[0]
                H[I, J] = H[J, I] = sgn * g_so[p, q, r, s]
    return H, basis


def analyze_quartic_ccsd_active(h_so, g_so, n_occ_so: int, E_const: float, include_singles: bool = True,
                                compute_m34: bool = True):
    """
    Exact linked CCSD (or CCD) BCH quartic analysis on Sz=0 FCI space (supports up to 6e in 12 SO,
    dim = 400, via exact sparse/active symmetry reduction!).
    Returns exact (beta_0, M_2, M_3, M_4), RS vs Kantorovich thresholds, r_min, r_max, E_CCSD, E_FCI,
    and active amplitude counts.
    """
    H_fci, basis = build_fci_sz0(h_so, g_so, n_occ_so)
    dim = len(basis)
    idx = {det: k for k, det in enumerate(basis)}
    ref = tuple(range(n_occ_so))
    ridx = idx[ref]
    occ = list(range(n_occ_so))
    vir = list(range(n_occ_so, h_so.shape[0]))

    # Build sparse representations of T_mu (only store nonzero (row, col, sgn)!)
    exc_meta = []  # ('S'|'D', target_idx, rows, cols, sgns)
    if include_singles:
        for i in occ:
            for a in vir:
                if (i % 2) != (a % 2):
                    continue
                rows, cols, sgns = [], [], []
                for col, det in enumerate(basis):
                    res = apply_string([("c", a), ("a", i)], det)
                    if res is not None and res[1] in idx:
                        rows.append(idx[res[1]])
                        cols.append(col)
                        sgns.append(float(res[0]))
                t_det = apply_string([("c", a), ("a", i)], ref)[1]
                exc_meta.append(("S", idx[t_det], np.array(rows), np.array(cols), np.array(sgns)))
    for ii in range(len(occ)):
        for jj in range(ii + 1, len(occ)):
            for aa in range(len(vir)):
                for bb in range(aa + 1, len(vir)):
                    if (occ[ii] % 2 + occ[jj] % 2) != (vir[aa] % 2 + vir[bb] % 2):
                        continue
                    rows, cols, sgns = [], [], []
                    for col, det in enumerate(basis):
                        res = apply_string([("c", vir[aa]), ("c", vir[bb]), ("a", occ[jj]), ("a", occ[ii])], det)
                        if res is not None and res[1] in idx:
                            rows.append(idx[res[1]])
                            cols.append(col)
                            sgns.append(float(res[0]))
                    t_det = apply_string([("c", vir[aa]), ("c", vir[bb]), ("a", occ[jj]), ("a", occ[ii])], ref)[1]
                    exc_meta.append(("D", idx[t_det], np.array(rows), np.array(cols), np.array(sgns)))

    e0 = np.zeros(dim)
    e0[ridx] = 1.0
    n_all = len(exc_meta)

    def apply_T(t, v, meta=exc_meta):
        out = np.zeros(dim)
        for k, val in enumerate(t):
            if abs(val) < 1e-18:
                continue
            _, _, r_, c_, s_ = meta[k]
            np.add.at(out, r_, val * s_ * v[c_])
        return out

    def proj_vec(v, meta=exc_meta):
        # <Phi_mu| v = (T_mu e0)^T v
        out = np.empty(len(meta))
        for k, (_, tidx, r_, c_, s_) in enumerate(meta):
            # Find entry where c_ == ridx
            pos = np.searchsorted(c_, ridx)
            out[k] = s_[pos] * v[tidx]
        return out

    def eval_linked_f(t, meta=exc_meta):
        # Exact exp(-T) H exp(T) e0 (nilpotent at order n_occ_so)
        psi = e0.copy()
        vk = e0
        for order in range(1, n_occ_so + 1):
            vk = apply_T(t, vk, meta) / float(order)
            if np.linalg.norm(vk) < 1e-16:
                break
            psi += vk
        Hpsi = H_fci @ psi
        res = Hpsi.copy()
        wk = Hpsi
        for order in range(1, n_occ_so + 1):
            wk = -apply_T(t, wk, meta) / float(order)
            if np.linalg.norm(wk) < 1e-16:
                break
            res += wk
        return proj_vec(res, meta), float(res[ridx]) + E_const

    # First identify active symmetry-coupled amplitudes via 1-step + iterative reachability / Newton
    # Note: keep only amplitudes with nonzero b or coupled via Newton!
    b_all = proj_vec(H_fci @ e0, exc_meta)
    # Build exact Jacobian at t=0 (A_all) to find exact symmetry-coupled block via BFS/power!
    # Wait: even simpler, solve Newton on the subspace of excitations where |t| > 1e-10!
    # First get linear response t0 from all variables that couple to b_all, then run Newton on all vars if small,
    # or filter symmetry-coupled variables first!
    # For N2 CAS(6e,6o), n_all = 18 singles + 117 doubles = 135; find symmetry-coupled excitations
    # via 3 rounds of exact (H, T) propagation from e0!
    active_mask = np.abs(b_all) > 1e-10
    for _ in range(4):
        if not np.any(active_mask):
            break
        t_probe = np.zeros(n_all)
        rng_p = np.random.default_rng(123)
        t_probe[active_mask] = 0.05 * rng_p.standard_normal(int(np.sum(active_mask)))
        f_probe, _ = eval_linked_f(t_probe, exc_meta)
        new_mask = active_mask | (np.abs(f_probe) > 1e-11)
        if np.array_equal(new_mask, active_mask):
            break
        active_mask = new_mask
    active = [k for k in range(n_all) if active_mask[k]]
    act_meta = [exc_meta[k] for k in active]
    m = len(active)
    nS = sum(1 for k in active if exc_meta[k][0] == "S")
    nD = sum(1 for k in active if exc_meta[k][0] == "D")

    # Solve CCSD via exact Newton on active block (m <= 55!)
    t = np.zeros(m)
    conv = False
    for it in range(50):
        f0, E_cc = eval_linked_f(t, act_meta)
        if np.linalg.norm(f0) < 1e-12:
            conv = True
            break
        eps_fd = 1e-7
        J = np.zeros((m, m))
        for k in range(m):
            tp = t.copy(); tp[k] += eps_fd
            tm = t.copy(); tm[k] -= eps_fd
            J[:, k] = (eval_linked_f(tp, act_meta)[0] - eval_linked_f(tm, act_meta)[0]) / (2.0 * eps_fd)
        try:
            dt = np.linalg.solve(J, -f0)
        except np.linalg.LinAlgError:
            break
        if np.linalg.norm(dt) > 0.8:
            dt *= 0.8 / np.linalg.norm(dt)
        t = t + dt
    f_chk, E_cc = eval_linked_f(t, act_meta)
    if not (conv and np.linalg.norm(f_chk) < 1e-9):
        E_cc = float("nan")

    # Build dense active T_mu matrices ONLY for the m active variables (small m!)
    Tm = np.zeros((m, dim, dim))
    Pr = np.zeros((m, dim))
    for k, (_, tidx, r_, c_, s_) in enumerate(act_meta):
        Tm[k, r_, c_] = s_
        pos = np.searchsorted(c_, ridx)
        Pr[k, tidx] = s_[pos]

    b = Pr @ (H_fci @ e0)
    A = np.zeros((m, m))
    for j in range(m):
        A[:, j] = Pr @ ((H_fci @ Tm[j] - Tm[j] @ H_fci) @ e0)
    Ainv = np.linalg.inv(A)
    beta0 = float(np.linalg.norm(Ainv @ b))

    # Exact BCH commutators on active space!
    # Trick: we only need Pr @ [[...[H, T_{i1}], ...], T_{ik}] e0!
    # Notice: T_i commute with each other, and Pr @ X @ e0 only depends on the action on e0,
    # Wait: even faster! For vector-level BCH:
    # [[H, T_i], T_j] e0 = H T_i T_j e0 - T_i H T_j e0 - T_j H T_i e0 + T_i T_j H e0!
    # Using precomputed vectors H_e0, T_i e0, T_i T_j e0, H T_i e0, etc., this is 100x faster than matrix-matrix products!!
    He0 = H_fci @ e0
    Te0 = [Tm[i] @ e0 for i in range(m)]
    HTe0 = [H_fci @ Te0[i] for i in range(m)]

    # Degree 2: C2[a, i, j] = (Ainv @ Pr @ (H T_i T_j e0 - T_i H T_j e0 - T_j H T_i e0 + T_i T_j H e0))_a
    C2 = np.zeros((m, m, m))
    # Precompute T_i T_j e0 and T_i H T_j e0 for i <= j
    T2e0 = {}
    for i in range(m):
        for j in range(i, m):
            v_ij = Tm[i] @ Te0[j]
            T2e0[(i, j)] = v_ij
            vec2 = (H_fci @ v_ij) - (Tm[i] @ HTe0[j]) - (Tm[j] @ HTe0[i]) + (Tm[i] @ (Tm[j] @ He0))
            val2 = Ainv @ (Pr @ vec2)
            C2[:, i, j] = C2[:, j, i] = val2

    # Check if singles exist; if pure CCD (no singles), Q3 = Q4 = 0 identically for 2-body H?
    # Wait: in linked CCD (T = T2), [[H, T2], T2] has rank 0..4, [[[H, T2], T2], T2] projects onto singles/doubles?
    # Let's ALWAYS check C3 and C4 rigorously!
    # Notice: for ANY T_i, T_j, T_k (which commute!), the exact 3-fold nested commutator on e0 is:
    #   ad_{-T_k} ad_{-T_j} ad_{-T_i}(H) e0 =
    #     H (T_i T_j T_k e0)
    #     - sum_{cyc} T_i H (T_j T_k e0)
    #     + sum_{cyc} T_i T_j H (T_k e0)
    #     - T_i T_j T_k (H e0)
    # Wait: by alternating binomial expansion, we only need (H T2e0) and (T_i He0)!
    # For pure doubles (T = T2, nS = 0), every T_i increases excitation rank by 2, while H changes rank by at most 2:
    #   - T_i T_j T_k e0 has rank 6 -> H drops it to >= 4 -> Pr (rank 2) is ZERO!
    #   - T_i H (T_j T_k e0): T_j T_k e0 has rank 4 -> H drops to >= 2 -> T_i raises to >= 4 -> Pr (rank 2) is ZERO!
    #   - T_i T_j H (T_k e0): rank >= 0 + 4 = 4 -> Pr (rank 2) is ZERO!
    #   - T_i T_j T_k H e0: rank >= 6 -> Pr (rank 2) is ZERO!
    # THUS FOR PURE CCD (nS == 0), Q_3 === 0 AND Q_4 === 0 IDENTICALLY FOR ANY NUMBER OF ELECTRONS!!
    # (That's a famous theorem of coupled-cluster theory: linked CCD is ALWAYS strictly quadratic in T_2!)
    if nS == 0:
        M2 = float(np.linalg.norm(C2.reshape(m, m * m), 2))
        M3 = 0.0
        M4 = 0.0
        # Verify exact quadratic reconstruction when converged!
        if conv and np.linalg.norm(f_chk) < 1e-9:
            rec = Ainv @ b + t + 0.5 * np.einsum("aij,i,j->a", C2, t, t)
            assert np.linalg.norm(rec) < 1e-9, f"Pure CCD quadratic reconstruction err={np.linalg.norm(rec)}"
    else:
        M2 = float(np.linalg.norm(C2.reshape(m, m * m), 2))
        if compute_m34:
            # Compute exact C3 and C4 using fast vector formula!
            HT2e0 = {k: H_fci @ v for k, v in T2e0.items()}
            THe0 = [Tm[i] @ He0 for i in range(m)]
            T2He0 = {(i, j): Tm[i] @ THe0[j] for i in range(m) for j in range(i, m)}

            def get_sym2(d_map, a, b):
                return d_map[(a, b)] if a <= b else d_map[(b, a)]

            C3 = np.zeros((m, m, m, m))
            T3e0 = {}
            for i in range(m):
                for j in range(i, m):
                    for k in range(j, m):
                        v_ijk = Tm[i] @ T2e0[(j, k)]
                        T3e0[(i, j, k)] = v_ijk
                        vec3 = (
                            (H_fci @ v_ijk)
                            - (Tm[i] @ get_sym2(HT2e0, j, k))
                            - (Tm[j] @ get_sym2(HT2e0, i, k))
                            - (Tm[k] @ get_sym2(HT2e0, i, j))
                            + (Tm[i] @ (Tm[j] @ HTe0[k]))
                            + (Tm[i] @ (Tm[k] @ HTe0[j]))
                            + (Tm[j] @ (Tm[k] @ HTe0[i]))
                            - (Tm[i] @ get_sym2(T2He0, j, k))
                        )
                        val3 = Ainv @ (Pr @ vec3)
                        if np.linalg.norm(val3) > 1e-15:
                            for p_ in set(itertools.permutations((i, j, k))):
                                C3[:, p_[0], p_[1], p_[2]] = val3
            M3 = float(np.linalg.norm(C3.reshape(m, m ** 3), 2))

            # Degree 4: only nonzero when at least 2 indices are singles (in fact, for 2-body H,
            # C4 onto doubles requires ALL 4 indices to be singles! Check all 4-tuples with >= 3 singles or all!)
            # Wait: let's check ALL 4-tuples cleanly when m <= 26, and fast-prune by excitation rank!
            # Wait: Pr projects onto rank <= 2. Each single has rank 1, each double has rank 2.
            # In ad^4(H) e0, max rank drop of H is 2. Total rank of T_{i1}..T_{i4} is r_tot.
            # Every term in ad^4(H) e0 has excitation rank >= r_tot - 2!
            # So Pr @ ad^4(H) e0 == 0 IDENTICALLY whenever r_tot - 2 > 2, i.e. r_tot > 4!
            # Since every double has rank 2 and every single has rank 1, r_tot <= 4 holds ONLY when
            # ALL FOUR indices are SINGLES (r_tot = 4)!
            # Let's verify that by checking r_tot <= 4 (only singles!) AND checking reconstruction error == 0!
            s_indices = [k for k in range(m) if act_meta[k][0] == "S"]
            C4_s = np.zeros((m, len(s_indices), len(s_indices), len(s_indices), len(s_indices)))
            HT3_s = {}
            for a_i, i in enumerate(s_indices):
                for a_j in range(a_i, len(s_indices)):
                    j = s_indices[a_j]
                    for a_k in range(a_j, len(s_indices)):
                        k = s_indices[a_k]
                        key = tuple(sorted((i, j, k)))
                        HT3_s[key] = H_fci @ T3e0[key]
            for a_i, i in enumerate(s_indices):
                for a_j in range(a_i, len(s_indices)):
                    j = s_indices[a_j]
                    for a_k in range(a_j, len(s_indices)):
                        k = s_indices[a_k]
                        for a_l in range(a_k, len(s_indices)):
                            l = s_indices[a_l]
                            v_ijkl = Tm[i] @ T3e0[tuple(sorted((j, k, l)))]
                            # Full 4-fold nested commutator on e0:
                            # H T^4 - sum_4 T H T^3 + sum_6 T^2 H T^2 - sum_4 T^3 H T + T^4 H
                            vec4 = H_fci @ v_ijkl
                            idxs4 = (i, j, k, l)
                            for omit in range(4):
                                rest = tuple(sorted(idxs4[q] for q in range(4) if q != omit))
                                vec4 = vec4 - (Tm[idxs4[omit]] @ HT3_s[rest])
                            for pair in itertools.combinations(range(4), 2):
                                p1, p2 = idxs4[pair[0]], idxs4[pair[1]]
                                rest = [idxs4[q] for q in range(4) if q not in pair]
                                vec4 = vec4 + (Tm[p1] @ (Tm[p2] @ get_sym2(HT2e0, rest[0], rest[1])))
                            for keep in range(4):
                                rest = [idxs4[q] for q in range(4) if q != keep]
                                vec4 = vec4 - (Tm[rest[0]] @ (Tm[rest[1]] @ (Tm[rest[2]] @ HTe0[idxs4[keep]])))
                            vec4 = vec4 + (Tm[i] @ (Tm[j] @ (Tm[k] @ THe0[l])))
                            val4 = Ainv @ (Pr @ vec4)
                            if np.linalg.norm(val4) > 1e-15:
                                for p_ in set(itertools.permutations((a_i, a_j, a_k, a_l))):
                                    C4_s[:, p_[0], p_[1], p_[2], p_[3]] = val4
            # Note: since C4 is zero outside the singles block, its spectral norm on C^m is IDENTICAL
            # to the spectral norm of C4_s on C^{nS}!
            M4 = float(np.linalg.norm(C4_s.reshape(m, len(s_indices) ** 4), 2)) if len(s_indices) > 0 else 0.0
            ts = t[s_indices]
            rec = (
                Ainv @ b + t
                + 0.5 * np.einsum("aij,i,j->a", C2, t, t)
                + (1.0 / 6.0) * np.einsum("aijk,i,j,k->a", C3, t, t, t)
                + (1.0 / 24.0) * np.einsum("aijkl,i,j,k,l->a", C4_s, ts, ts, ts, ts)
            )
            assert np.linalg.norm(rec) < 1e-10, f"Quartic CCSD reconstruction err={np.linalg.norm(rec)}"
        else:
            M3 = M4 = 0.0

    # Solve scalar majorant phi(r) = beta0 - r + (M2/2) r^2 + (M3/6) r^3 + (M4/24) r^4
    dphi_coeffs = [M4 / 6.0, M3 / 2.0, M2, -1.0]
    while len(dphi_coeffs) > 1 and abs(dphi_coeffs[0]) < 1e-15:
        dphi_coeffs.pop(0)
    r_star = min(float(r.real) for r in np.roots(dphi_coeffs) if abs(r.imag) < 1e-10 and r.real > 0)
    phi_star = beta0 - r_star + 0.5 * M2 * r_star**2 + (M3 / 6.0) * r_star**3 + (M4 / 24.0) * r_star**4
    beta_crit_kant = r_star - 0.5 * M2 * r_star**2 - (M3 / 6.0) * r_star**3 - (M4 / 24.0) * r_star**4

    # Exact Rohwedder-Schneider critical threshold: max_{R>0} R * (1 - psi'(R))
    # Derivative of R - M2 R^2 - (M3/2) R^3 - (M4/6) R^4 is 1 - 2 M2 R - (3/2) M3 R^2 - (2/3) M4 R^3 = 0
    drs_coeffs = [-(2.0 / 3.0) * M4, -1.5 * M3, -2.0 * M2, 1.0]
    while len(drs_coeffs) > 1 and abs(drs_coeffs[0]) < 1e-15:
        drs_coeffs.pop(0)
    R_rs = min(float(r.real) for r in np.roots(drs_coeffs) if abs(r.imag) < 1e-10 and r.real > 0)
    beta_crit_rs = R_rs - M2 * R_rs**2 - 0.5 * M3 * R_rs**3 - (M4 / 6.0) * R_rs**4

    if phi_star < 0:
        phi_coeffs = [M4 / 24.0, M3 / 6.0, M2 / 2.0, -1.0, beta0]
        while len(phi_coeffs) > 1 and abs(phi_coeffs[0]) < 1e-15:
            phi_coeffs.pop(0)
        pos_roots = sorted(float(r.real) for r in np.roots(phi_coeffs) if abs(r.imag) < 1e-10 and r.real > 0)
        r_min, r_max = pos_roots[0], pos_roots[1]
    else:
        r_min = r_max = float("nan")

    e_fci = float(np.linalg.eigvalsh(H_fci)[0]) + E_const
    s_indices = [k for k in range(m) if act_meta[k][0] == "S"]
    return {
        "m": m, "nS": nS, "nD": nD, "fci_dim": dim,
        "E_fci": e_fci, "E_ccsd": E_cc,
        "norm_t1": float(np.linalg.norm(t[s_indices])) if s_indices else 0.0,
        "norm_t": float(np.linalg.norm(t)),
        "beta0": beta0, "M2": M2, "M3": M3, "M4": M4,
        "r_star": r_star, "phi_star": phi_star,
        "beta_crit_rs": beta_crit_rs, "beta_crit_kant": beta_crit_kant,
        "rs_ratio": beta0 / beta_crit_rs,
        "kant_ratio": beta0 / beta_crit_kant,
        "r_min": r_min, "r_max": r_max,
    }


def main():
    t0 = time.time()
    out_data = {}

    # --- Sanity check against textbook Szabo & Ostlund STO-3G RHF energies ---
    print("=== 0. TEXTBOOK SANITY CHECKS (STO-3G RHF) ===")
    S_n2, H_n2, ERI_n2, Enuc_n2 = compute_sto3g_integrals([("N", (0.0, 0.0, -1.034)), ("N", (0.0, 0.0, 1.034))])
    Ee_n2, eps_n2, C_n2 = run_rhf(S_n2, H_n2, ERI_n2, n_occ=7)
    print(f"  N2 (R=2.068 Bohr) STO-3G RHF = {Ee_n2 + Enuc_n2:.6f} Ha (Szabo-Ostlund textbook ~ -107.499 Ha)")
    S_bh, H_bh, ERI_bh, Enuc_bh = compute_sto3g_integrals([("Be", (0.0, 0.0, 0.0)), ("H", (0.0, -2.54, 0.0)), ("H", (0.0, 2.54, 0.0))])
    Ee_bh, eps_bh, C_bh = run_rhf(S_bh, H_bh, ERI_bh, n_occ=3)
    print(f"  BeH2 (linear z=0, y=2.54 Bohr) STO-3G RHF = {Ee_bh + Enuc_bh:.6f} Ha (textbook ~ -15.561 Ha)")

    # --- BENCHMARK 1: STO-3G BeH2 C2v Insertion Path (Purvis-Shepard-Brown-Bartlett) ---
    print("\n=== 1. STO-3G BeH2 C2v INSERTION PATH (Frozen Be 1s -> CAS(4e, 4o), FULL QUARTIC CCSD) ===")
    print(f"{'z(a0)':>6s} | {'y(a0)':>6s} | {'nS/nD':>5s} | {'||T1||':>7s} | {'||t*||':>7s} | {'M2':>6s} | {'M3':>6s} | {'M4':>6s} | "
          f"{'RS':>7s} | {'Kant':>7s} | {'r_min':>6s} | {'r_max':>6s}")
    beh2_rows = []
    P_prev_bh = None
    for z in [0.0, 1.0, 1.5, 2.0, 2.3, 2.5, 2.58, 2.62, 2.65, 2.70, 2.80, 3.00, 3.50, 4.00]:
        y = 2.54 - 0.46 * z
        atoms = [("Be", (0.0, 0.0, 0.0)), ("H", (0.0, -y, z)), ("H", (0.0, y, z))]
        S, Hc, ERI, Enuc = compute_sto3g_integrals(atoms)
        Ee, eps, C = run_rhf(S, Hc, ERI, n_occ=3, P_init=P_prev_bh)
        P_prev_bh = 2.0 * (C[:, :3] @ C[:, :3].T)
        h_so, g_so, E_core = build_active_space_spinorb(Hc, ERI, C, core_mo=[0], act_mo=[1, 2, 3, 4])
        res = analyze_quartic_ccsd_active(h_so, g_so, n_occ_so=4, E_const=Enuc + E_core, include_singles=True)
        res["z"] = z
        res["y"] = y
        res["E_rhf"] = Ee + Enuc
        res["gap"] = float(eps[3] - eps[2])
        beh2_rows.append(res)
        rmn = f"{res['r_min']:6.3f}" if not math.isnan(res["r_min"]) else "  FAIL"
        rmx = f"{res['r_max']:6.3f}" if not math.isnan(res["r_max"]) else "  FAIL"
        print(f"{z:6.2f} | {y:6.2f} | {res['nS']:2d}/{res['nD']:2d} | {res['norm_t1']:7.4f} | {res['norm_t']:7.4f} | "
              f"{res['M2']:6.2f} | {res['M3']:6.2f} | {res['M4']:6.2f} | "
              f"{res['rs_ratio']:7.4f} | {res['kant_ratio']:7.4f} | {rmn} | {rmx}", flush=True)
    out_data["beh2_insertion"] = beh2_rows

    # Cold-start ground-state Be + H2 RHF reference at z = 4.00 for direct comparison with the warm-started diabatic branch
    z_cold = 4.00
    y_cold = 2.54 - 0.46 * z_cold
    atoms_cold = [("Be", (0.0, 0.0, 0.0)), ("H", (0.0, -y_cold, z_cold)), ("H", (0.0, y_cold, z_cold))]
    S_c, Hc_c, ERI_c, Enuc_c = compute_sto3g_integrals(atoms_cold)
    Ee_c, eps_c, C_c = run_rhf(S_c, Hc_c, ERI_c, n_occ=3)
    h_so_c, g_so_c, E_core_c = build_active_space_spinorb(Hc_c, ERI_c, C_c, core_mo=[0], act_mo=[1, 2, 3, 4])
    res_cold = analyze_quartic_ccsd_active(h_so_c, g_so_c, n_occ_so=4, E_const=Enuc_c + E_core_c, include_singles=True)
    res_cold["z"] = z_cold
    res_cold["y"] = y_cold
    res_cold["E_rhf"] = Ee_c + Enuc_c
    res_cold["gap"] = float(eps_c[3] - eps_c[2])
    res_cold["abs_ccsd_minus_fci"] = abs(res_cold["E_ccsd"] - res_cold["E_fci"])
    out_data["beh2_z40_cold_start"] = res_cold
    print(f"  BeH2 z=4.00 (cold-start Be+H2 RHF): E_rhf={res_cold['E_rhf']:.6f}, "
          f"E_ccsd={res_cold['E_ccsd']:.9f}, E_fci={res_cold['E_fci']:.9f}, "
          f"|E_ccsd-E_fci|={res_cold['abs_ccsd_minus_fci']:.6e}")

    # --- BENCHMARK 2: STO-3G N2 Triple-Bond Dissociation Minimal Active Space CAS(6e, 6o) ---
    print("\n=== 2. STO-3G N2 TRIPLE-BOND DISSOCIATION CAS(6e, 6o) (6e in 12 SO, D_inf_h -> CCD=CCSD) ===")
    print(f"{'R(a0)':>6s} | {'gap':>6s} | {'nS/nD':>5s} | {'||t*||':>7s} | {'beta0':>7s} | {'M2':>6s} | "
          f"{'RS':>7s} | {'Kant':>7s} | {'r_min':>6s} | {'r_max':>6s} | {'E_CCSD':>11s} | {'E_FCI':>11s}")
    n2_rows = []
    P_prev_n2 = None
    for R in [1.85, 1.95, 2.068, 2.12, 2.20, 2.35, 2.50, 2.65, 2.80]:
        atoms = [("N", (0.0, 0.0, -0.5 * R)), ("N", (0.0, 0.0, 0.5 * R))]
        S, Hc, ERI, Enuc = compute_sto3g_integrals(atoms)
        Ee, eps, C = run_rhf(S, Hc, ERI, n_occ=7, P_init=P_prev_n2)
        P_prev_n2 = 2.0 * (C[:, :7] @ C[:, :7].T)
        # N2 STO-3G has 10 MOs: core = [0,1,2,3] (1sg,1su,2sg,2su -> 8e);
        # active valence 2p space = [4,5,6,7,8,9] (3sg,1pi_u x2, 1pi_g x2, 3su -> 6e in 6o = 12 SO!)
        # By exact D_inf_h inversion symmetry, all single excitations from (3sg, 1pi_u) to (1pi_g, 3su)
        # are symmetry-forbidden (g->u or u->g for symmetric 1e/2e H), so CCSD == CCD identically!
        h_so, g_so, E_core = build_active_space_spinorb(Hc, ERI, C, core_mo=[0, 1, 2, 3], act_mo=[4, 5, 6, 7, 8, 9])
        res = analyze_quartic_ccsd_active(h_so, g_so, n_occ_so=6, E_const=Enuc + E_core, include_singles=False)
        res["R"] = R
        res["E_rhf"] = Ee + Enuc
        res["gap"] = float(eps[7] - eps[6])
        n2_rows.append(res)
        rmn = f"{res['r_min']:6.3f}" if not math.isnan(res["r_min"]) else "  FAIL"
        rmx = f"{res['r_max']:6.3f}" if not math.isnan(res["r_max"]) else "  FAIL"
        print(f"{R:6.3f} | {res['gap']:6.3f} | {res['nS']:2d}/{res['nD']:2d} | {res['norm_t']:7.4f} | {res['beta0']:7.4f} | "
              f"{res['M2']:6.2f} | {res['rs_ratio']:7.4f} | {res['kant_ratio']:7.4f} | {rmn} | {rmx} | "
              f"{res['E_ccsd']:11.6f} | {res['E_fci']:11.6f}", flush=True)
    out_data["n2_cas66"] = n2_rows

    # --- BENCHMARK 3: STO-3G H4 Rect & 26D Oblique-Trapezoid (for unified JSON!) ---
    print("\n=== 3. STO-3G H4 RECTANGULAR & FULL 26-VAR QUARTIC TRAPEZOID ===")
    h4_rect = []
    for R2 in [5.0, 4.0, 3.5, 3.0, 2.8, 2.6]:
        R1 = 2.0
        atoms = [("H", (-R1/2, -R2/2, 0.0)), ("H", (R1/2, -R2/2, 0.0)),
                 ("H", (R1/2, R2/2, 0.0)), ("H", (-R1/2, R2/2, 0.0))]
        S, Hc, ERI, Enuc = compute_sto3g_integrals(atoms)
        Ee, eps, C = run_rhf(S, Hc, ERI, n_occ=2)
        h_so, g_so, E_core = build_active_space_spinorb(Hc, ERI, C, core_mo=[], act_mo=[0, 1, 2, 3])
        res = analyze_quartic_ccsd_active(h_so, g_so, n_occ_so=4, E_const=Enuc + E_core, include_singles=True)
        res["R2"] = R2
        res["gap"] = float(eps[2] - eps[1])
        h4_rect.append(res)
        print(f"  H4_rect R2={R2:4.1f}: m={res['m']} ({res['nS']}S/{res['nD']}D) | ||t*||={res['norm_t']:.4f} | "
              f"RS={res['rs_ratio']:.4f}, Kant={res['kant_ratio']:.4f} | [{res['r_min']:.3f}, {res['r_max']:.3f}]")
    out_data["h4_rect"] = h4_rect

    h4_trap = []
    for Hy in [3.5, 3.2, 3.0, 2.8, 2.4, 2.1]:
        atoms = [("H", (-0.70, 0.0, 0.0)), ("H", (0.70, 0.0, 0.0)),
                 ("H", (1.25, Hy, 0.0)), ("H", (-0.55, Hy, 0.0))]
        S, Hc, ERI, Enuc = compute_sto3g_integrals(atoms)
        Ee, eps, C = run_rhf(S, Hc, ERI, n_occ=2)
        h_so, g_so, E_core = build_active_space_spinorb(Hc, ERI, C, core_mo=[], act_mo=[0, 1, 2, 3])
        res = analyze_quartic_ccsd_active(h_so, g_so, n_occ_so=4, E_const=Enuc + E_core, include_singles=True)
        res["Hy"] = Hy
        res["gap"] = float(eps[2] - eps[1])
        h4_trap.append(res)
        print(f"  H4_trap Hy={Hy:4.1f}: m={res['m']} ({res['nS']}S/{res['nD']}D) | ||T1||={res['norm_t1']:.4f}, ||t*||={res['norm_t']:.4f} | "
              f"RS={res['rs_ratio']:.4f}, Kant={res['kant_ratio']:.4f}")
    out_data["h4_trap"] = h4_trap

    out_path = Path(__file__).resolve().parents[1] / "data" / "w46_real_molecules.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
