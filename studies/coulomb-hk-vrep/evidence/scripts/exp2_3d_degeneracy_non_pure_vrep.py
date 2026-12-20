#!/usr/bin/env python3
"""
Experiment 2 (Cut B - 3D Obstructions: Symmetry Degeneracy & Finite Gaussian Basis):
  Part A: Quantitative breakdown of 3D Hohenberg-Kohn / Kohn-Sham stability near the
          3-fold p-shell degeneracy on T^3 (N = 2 spinless fermions in 1s + 1p shell,
          the periodic analogue of Levy 1982 / Lieb 1983's non-pure-state v-rep density).
          Tracks ||chi_v||, ||A_v^{-1}||, and the exact O(1/delta) spectral divergence as
          symmetry-breaking perturbation delta -> 0.
  Part B: Finite 3D Gaussian basis Kohn-Sham response matrix chi_basis vs continuum H^2 -> L^2
          isomorphism: demonstrates exact finite-basis ill-conditioning (near-null potentials)
          even for a strictly positive, non-degenerate 3D ground state (He-like 2e closed shell).
"""

import os
import json
import time
import numpy as np

os.environ.setdefault("OMP_NUM_THREADS", "16")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "16")
os.environ.setdefault("MKL_NUM_THREADS", "16")

from exp1_3d_hk_fredholm_spectrum import (
    solve_ks_ground_state,
    build_response_operators,
)


def make_cubic_perturbed_3d(M, V0=2.0, delta=0.1):
    """
    Cubic symmetric 3D potential on T^3: -V0*(cos x + cos y + cos z)
    has 1 non-degenerate s-like ground state and a 3-fold degenerate p-like shell!
    Adding -delta*(cos z + 0.5*cos y) splits the 3-fold degeneracy linearly in delta.
    """
    x = np.linspace(0.0, 2.0 * np.pi, M, endpoint=False)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")
    v = -V0 * (np.cos(X) + np.cos(Y) + np.cos(Z)) - delta * (np.cos(Z) + 0.3 * np.cos(Y))
    v -= np.mean(v)
    return v


def gaussian_3d_s_response(exponents, Z_nuc=2.0):
    """
    Exact analytic 3D s-type Gaussian basis (phi_a(r) = (2*a/pi)^{3/4} exp(-a r^2))
    for 3D radial Hydrogenic/Helium-like Hamiltonian H = -1/2 Delta - Z_nuc/r.
    Computes exact overlap S, kinetic T, nuclear attraction V_nuc, ground-state orbital phi_0,
    and the projected potential-to-density response operator chi_basis in the Gaussian basis
    for potential perturbations v(r) = sum_k c_k exp(-beta_k r^2).
    """
    n = len(exponents)
    a = np.asarray(exponents, dtype=np.float64)
    norm = (2.0 * a / np.pi) ** 0.75

    # Exact closed-form 3D s-Gaussian integrals:
    # <a|b> = norm_a norm_b (pi/(a+b))^{3/2}
    apb = a[:, None] + a[None, :]
    S = (norm[:, None] * norm[None, :]) * (np.pi / apb) ** 1.5
    # Kinetic: <a|-1/2 Delta|b> = 3 * (a*b)/(a+b) * <a|b>
    T = 3.0 * (a[:, None] * a[None, :] / apb) * S
    # Nuclear: <a|1/r|b> = norm_a norm_b * 2*pi/(a+b)
    V_nuc = -Z_nuc * (norm[:, None] * norm[None, :]) * (2.0 * np.pi / apb)
    H = T + V_nuc

    # Generalized eigensystem H C = S C E via symmetric orthogonalization
    s_vals, s_vecs = np.linalg.eigh(S)
    S_inv_half = (s_vecs / np.sqrt(s_vals)) @ s_vecs.T
    H_orth = S_inv_half @ H @ S_inv_half
    evals, U = np.linalg.eigh(H_orth)
    C = S_inv_half @ U  # columns are MO coefficients (orthonormal: C^T S C = I)

    # Now consider potential perturbations in an auxiliary Gaussian basis g_m(r) = exp(-b_m r^2)
    # normalized in L^2(R^3): ||g_m||_{L^2} = (pi / (2 b_m))^{3/4}
    b = a.copy()
    g_norm = (2.0 * b / np.pi) ** 0.75
    # Overlap of auxiliary potential basis G_S_{mn} = <g_m | g_n>_{L^2(R^3)}
    bpb = b[:, None] + b[None, :]
    G_S = (g_norm[:, None] * g_norm[None, :]) * (np.pi / bpb) ** 1.5

    # Matrix elements M_{m, k} = <psi_0 | g_m | psi_k> for k = 1..n-1
    # <a | g_m | c> = norm_a * g_norm_m * norm_c * (pi / (a + b_m + c))^{3/2}
    c0 = C[:, 0]
    M_mat = np.zeros((n, n - 1), dtype=np.float64)
    for m in range(n):
        triple = (
            (norm[:, None] * norm[None, :])
            * g_norm[m]
            * (np.pi / (apb + b[m])) ** 1.5
        )
        # Project to MO basis: c0^T @ triple @ C[:, 1:]
        M_mat[m, :] = c0 @ triple @ C[:, 1:]

    # Response Gram matrix in auxiliary potential basis:
    # <u, (-chi) u> = 2 * sum_{k=1}^{n-1} |<psi_0 | u | psi_k>|^2 / (E_k - E_0)
    # For N=2 spin-singlet closed shell, factor 4 (2 spins * 2)
    inv_dE = 4.0 / (evals[1:] - evals[0])
    neg_chi_G = (M_mat * inv_dE) @ M_mat.T

    # Generalized eigenvalues of (-chi) u = lambda * u in L^2(R^3) (i.e. neg_chi_G x = lambda G_S x)
    gs_vals, gs_vecs = np.linalg.eigh(G_S)
    GS_inv_half = (gs_vecs / np.sqrt(gs_vals)) @ gs_vecs.T
    chi_orth = GS_inv_half @ neg_chi_G @ GS_inv_half
    chi_orth = 0.5 * (chi_orth + chi_orth.T)
    chi_evals = np.linalg.eigvalsh(chi_orth)

    # Also compute H^1 / H^2 weighted operator: <g_m, (-1/2 Delta) g_n> = 3*b_m*b_n/(b_m+b_n) G_S_{mn}
    G_T = 3.0 * (b[:, None] * b[None, :] / bpb) * G_S
    gt_vals, gt_vecs = np.linalg.eigh(G_T)
    GT_half = (gt_vecs * np.sqrt(np.maximum(gt_vals, 1e-30))) @ gt_vecs.T
    # Operator S_basis = G_T^{1/2} (-chi) G_T^{1/2} in orthonormal G_S basis:
    # Actually solve generalized problem: (-chi) u = mu * (-1/2 Delta)^{-1} u  <=>  G_T^{1/2} (-chi) G_T^{1/2}
    # Careful: in L^2 metric, ||u||_{H^{-1}}^2 = u^T (G_S G_T^{-1} G_S) u
    H_m1_gram = G_S @ np.linalg.solve(G_T, G_S)
    hm_vals, hm_vecs = np.linalg.eigh(H_m1_gram)
    HM_inv_half = (hm_vecs / np.sqrt(np.maximum(hm_vals, 1e-30))) @ hm_vecs.T
    S_basis = HM_inv_half @ neg_chi_G @ HM_inv_half
    S_basis = 0.5 * (S_basis + S_basis.T)
    s_basis_evals = np.linalg.eigvalsh(S_basis)

    return {
        "n_gauss": n,
        "E0": float(evals[0]),
        "exact_E0": float(-0.5 * Z_nuc ** 2),
        "gap": float(evals[1] - evals[0]),
        "chi_L2_null_mode": float(chi_evals[0]),
        "chi_L2_min_phys": float(chi_evals[1]),
        "chi_L2_max": float(chi_evals[-1]),
        "chi_L2_cond_phys": float(chi_evals[-1] / max(chi_evals[1], 1e-30)),
        "S_H1_null_mode": float(s_basis_evals[0]),
        "S_H1_min_phys": float(s_basis_evals[1]),
        "S_H1_max": float(s_basis_evals[-1]),
        "S_H1_cond_phys": float(s_basis_evals[-1] / max(s_basis_evals[1], 1e-30)),
    }


def main():
    t0 = time.time()
    results = {}

    print("=" * 78)
    print("EXP 2: 3D Obstructions — Degeneracy Breakdown & Finite Gaussian Basis")
    print("=" * 78)

    # ------------------------------------------------------------------
    # Part A: Approaching 3-fold p-shell degeneracy on T^3 (N_occ = 2 spinless fermions)
    # ------------------------------------------------------------------
    print("\n--- Part A: 3-fold p-shell degeneracy limit (T^3, M=7, N_occ=2 spinless, V0=0.6) ---")
    partA = []
    M = 7
    for delta in [0.5, 0.2, 0.08, 0.03, 0.01, 0.003, 0.001]:
        v_grid = make_cubic_perturbed_3d(M, V0=0.6, delta=delta)
        evals, evecs, phis, _, rho, gap, G, G2 = solve_ks_ground_state(v_grid, N_occ=2)
        neg_chi, S_v, A_v, nz = build_response_operators(evals, evecs, phis, G2, N_occ=2)
        s_evals = np.linalg.eigvalsh(S_v)
        chi_evals = np.linalg.eigvalsh(neg_chi)
        a_svals = np.linalg.svd(A_v, compute_uv=False)
        rec = {
            "delta": delta,
            "gap": gap,
            "E1": float(evals[1]),
            "E2": float(evals[2]),
            "E3": float(evals[3]),
            "two_rho_min": float(2.0 * np.min(rho)),
            "chi_max": float(chi_evals[-1]),
            "chi_max_times_gap": float(chi_evals[-1] * gap),
            "S_min": float(s_evals[0]),
            "S_max": float(s_evals[-1]),
            "S_max_times_gap": float(s_evals[-1] * gap),
            "inv_A_norm": float(1.0 / a_svals[-1]),
            "cond_A": float(a_svals[0] / a_svals[-1]),
        }
        partA.append(rec)
        print(
            f"  delta={delta:6.3f} | gap={gap:.3e} | ||chi||={chi_evals[-1]:9.2f} "
            f"(gap*||chi||={rec['chi_max_times_gap']:.4f}) | "
            f"2*min(rho)={rec['two_rho_min']:.3e} | S_min={s_evals[0]:.3e} | "
            f"S_max={s_evals[-1]:9.2f} | cond(A)={rec['cond_A']:.2e}"
        )
    results["partA_3d_degeneracy_limit"] = partA

    # ------------------------------------------------------------------
    # Part B: 3D Finite Gaussian Basis (R^3 He-like 2e closed shell)
    # ------------------------------------------------------------------
    print("\n--- Part B: 3D Finite Gaussian Basis (R^3, Z=2) — Exact Null Mode + Physical Cond ---")
    partB = []
    for n in [4, 6, 8, 10, 12, 16]:
        exps = 0.08 * (2.2 ** np.arange(n))
        rec = gaussian_3d_s_response(exps, Z_nuc=2.0)
        partB.append(rec)
        print(
            f"  n={n:2d}: E0={rec['E0']:.6f} | null_mode={rec['chi_L2_null_mode']:.1e} | "
            f"chi_L2_phys: min={rec['chi_L2_min_phys']:.2e}, cond={rec['chi_L2_cond_phys']:.2e} | "
            f"S_H1_phys: min={rec['S_H1_min_phys']:.2e}, cond={rec['S_H1_cond_phys']:.2e}"
        )
    results["partB_3d_gaussian_basis"] = partB
    results["elapsed_sec"] = round(time.time() - t0, 2)

    out_path = os.path.join(os.path.dirname(__file__), "..", "logs", "exp2_3d_obstructions.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved results to {out_path} in {results['elapsed_sec']}s")


if __name__ == "__main__":
    main()
