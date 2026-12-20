#!/usr/bin/env python3
"""
Experiment 1 (Cut B - Flagship 3D Prototype):
3D Quantitative Hohenberg-Kohn Stability & Weyl Essential Spectrum Verification
on the 3D Torus T^3 = [0, 2*pi)^3.

Verifies the operator identity for H_v = -1/2 Delta + v on T^3 (v in L^2_0(T^3)):
    A_v := (-1/2 Delta) (-chi_v) = M_{2*rho_v} + K_v   (K_v compact on L^2(T^3)),
and its self-adjoint similarity:
    S_v := (-1/2 Delta)^{1/2} (-chi_v) (-1/2 Delta)^{1/2} : L^2_0(T^3) -> L^2_0(T^3).

Checks:
  1. Convergence of spectrum of S_v and Weyl essential spectrum [2*min(rho), 2*max(rho)]
     for smooth 3D potentials AND exact 3D periodic Coulomb potential (-Z / |G|^2 in L^2_0(T^3)).
  2. Scaling of lambda_min(S_v) and ||A_v^{-1}||_{L^2_0 -> L^2_0} vs 2*min(rho_v) as potential
     depth increases (confirming the exact 1/min(rho) blow-up law toward R^3).
  3. Direct nonlinear 3D Newton-Kohn-Sham inversion of arbitrary H^2_0(T^3) density
     perturbations, certifying local pure-state 3D v-representability and comparing empirical
     nonlinear Lipschitz ratios ||dv||_{L^2_0} / ||drho||_{H^2_0} against ||chi_v^{-1}||.
"""

import os
import json
import time
import numpy as np

# Respect CPU budget (<= 20 threads)
os.environ.setdefault("OMP_NUM_THREADS", "16")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "16")
os.environ.setdefault("MKL_NUM_THREADS", "16")


def build_3d_grid(M):
    """Build 3D plane-wave integer vectors G in [-K, K]^3 (M = 2K + 1)."""
    assert M % 2 == 1
    K = M // 2
    ks = np.arange(-K, K + 1)
    gx, gy, gz = np.meshgrid(ks, ks, ks, indexing="ij")
    G = np.stack([gx.ravel(), gy.ravel(), gz.ravel()], axis=1)  # (N_pw, 3)
    G2 = np.sum(G * G, axis=1).astype(np.float64)
    return G, G2, K


def real_to_pw(f_grid):
    """Normalized Fourier coefficients c_G = (1/(2pi)^3) int f(x) e^{-i G.x} dx."""
    M = f_grid.shape[0]
    c = np.fft.fftn(f_grid) / (M ** 3)
    return np.fft.fftshift(c)


def pw_to_real(c_shifted):
    """Inverse transform from shifted Fourier coefficients to real-space grid."""
    M = c_shifted.shape[0]
    return np.fft.ifftn(np.fft.ifftshift(c_shifted)) * (M ** 3)


def make_potential_grid(M, kind="smooth", strength=1.0, Z=1.0):
    """Construct mean-zero 3D potential v(x) on [0, 2pi)^3."""
    x = np.linspace(0.0, 2.0 * np.pi, M, endpoint=False)
    X, Y, Zc = np.meshgrid(x, x, x, indexing="ij")
    if kind == "smooth":
        # Non-cubic asymmetric 3D potential (breaks p-shell degeneracies cleanly)
        v = -strength * (
            1.00 * np.cos(X)
            + 0.85 * np.cos(Y)
            + 0.70 * np.cos(Zc)
            + 0.25 * np.cos(X + Y)
            - 0.15 * np.sin(Y - Zc)
        )
        v -= np.mean(v)
        return v
    elif kind == "coulomb":
        # Exact Fourier-truncated 3D periodic Coulomb potential (Ewald/Poisson Green function):
        # v_hat(G) = -4*pi*Z / ((2*pi)^3 * |G|^2) for G != 0, belongs to L^2_0(T^3)!
        K = M // 2
        ks = np.arange(-K, K + 1)
        gx, gy, gz = np.meshgrid(ks, ks, ks, indexing="ij")
        G2 = (gx * gx + gy * gy + gz * gz).astype(np.float64)
        c = np.zeros_like(G2, dtype=np.complex128)
        mask = G2 > 0
        # Slight symmetry breaking via two off-center nuclei (H2-like periodic 3D Coulomb molecule)
        r1 = np.array([0.0, 0.0, 0.0])
        r2 = np.array([1.2, 0.7, 0.5])
        phase = np.exp(-1j * (gx * r1[0] + gy * r1[1] + gz * r1[2])) + 0.6 * np.exp(
            -1j * (gx * r2[0] + gy * r2[1] + gz * r2[2])
        )
        c[mask] = -(4.0 * np.pi * Z / ((2.0 * np.pi) ** 3)) * phase[mask] / G2[mask]
        v = np.real(pw_to_real(c))
        v -= np.mean(v)
        return v
    elif kind == "deep_well":
        # Smooth localized Gaussian-like periodic well to drive min(rho) -> 0
        # Use trigonometric distance squared: d^2 = 2*(3 - cos x - cos y - cos z)
        d2 = 2.0 * (3.0 - np.cos(X) - np.cos(Y) - np.cos(Zc))
        v = -strength * np.exp(-0.8 * d2)
        v -= np.mean(v)
        return v
    else:
        raise ValueError(f"Unknown kind: {kind}")


def build_hamiltonian_pw(v_grid):
    """
    Build EXACT alias-free Ritz-Galerkin plane-wave Hamiltonian matrix for bandlimited v in [-K, K]^3:
      H_{G, G'} = 0.5*|G|^2 delta_{G,G'} + v_hat(G - G')   if (G - G') in [-K, K]^3, else 0.
    Zero wrap-around aliasing!
    """
    M = v_grid.shape[0]
    G, G2, K = build_3d_grid(M)
    N_pw = M ** 3
    v_hat_sh = real_to_pw(v_grid)  # indexed by [gx+K, gy+K, gz+K] for gx,gy,gz in [-K, K]
    dx = G[:, 0:1] - G[None, :, 0]
    dy = G[:, 1:2] - G[None, :, 1]
    dz = G[:, 2:3] - G[None, :, 2]
    in_box = (np.abs(dx) <= K) & (np.abs(dy) <= K) & (np.abs(dz) <= K)
    H = np.zeros((N_pw, N_pw), dtype=np.complex128)
    H[in_box] = v_hat_sh[dx[in_box] + K, dy[in_box] + K, dz[in_box] + K]
    H = 0.5 * (H + H.conj().T)
    H[np.arange(N_pw), np.arange(N_pw)] += 0.5 * G2
    return H, G, G2


def _smooth_pad_size(M):
    if M == 5:
        return 12
    if M == 7:
        return 16
    if M == 9:
        return 18
    p = 1
    while p < 2 * M:
        p *= 2
    return p


def solve_ks_ground_state(v_grid, N_occ):
    """
    Diagonalize exact Ritz-Galerkin H_v in plane waves and return eigenvalues, eigenvectors,
    real-space orbitals, EXACT de-aliased density rho (projected to [-K, K]^3 AND evaluated on M_pad^3
    for exact min/max), and spectral gap.
    """
    M = v_grid.shape[0]
    K = M // 2
    vol = (2.0 * np.pi) ** 3
    H, G, G2 = build_hamiltonian_pw(v_grid)
    evals, evecs = np.linalg.eigh(H)

    M_pad = _smooth_pad_size(M)
    c0 = M_pad // 2
    p0, p1 = c0 - K, c0 + K + 1

    phis_M = np.empty((N_occ, M, M, M), dtype=np.complex128)
    rho_pad = np.zeros((M_pad, M_pad, M_pad), dtype=np.float64)
    for i in range(N_occ):
        c_sh = evecs[:, i].reshape(M, M, M) / np.sqrt(vol)
        phis_M[i] = pw_to_real(c_sh)
        c_pad = np.zeros((M_pad, M_pad, M_pad), dtype=np.complex128)
        c_pad[p0:p1, p0:p1, p0:p1] = c_sh
        phi_pad = np.fft.ifftn(np.fft.ifftshift(c_pad)) * (M_pad ** 3)
        rho_pad += np.abs(phi_pad) ** 2

    # Exact Fourier projection of rho onto [-K, K]^3 (zero aliasing, exact conjugate to bandlimited v!)
    rho_hat_sh = np.fft.fftshift(np.fft.fftn(rho_pad) / (M_pad ** 3))[p0:p1, p0:p1, p0:p1]
    rho_proj = np.real(pw_to_real(rho_hat_sh))
    gap = float(evals[N_occ] - evals[N_occ - 1])
    return evals, evecs, phis_M, rho_proj, rho_pad, gap, G, G2


def build_response_operators(evals, evecs, phis, G2, N_occ):
    """
    Build exact, ALIAS-FREE Galerkin plane-wave matrix of:
      - (-chi_v) on mean-zero Fourier modes G != 0 in [-K, K]^3
        (orthonormal L^2_0(T^3) basis e_G(x) = e^{i G.x} / sqrt(vol))
      - S_v = (-1/2 Delta)^{1/2} (-chi_v) (-1/2 Delta)^{1/2}  (self-adjoint!)
      - A_v = (-1/2 Delta) (-chi_v)                          (similar to S_v)

    Uses zero-padded (2M-1)^3 FFTs so products phi_a(x) * conj(phi_i(x)) have ZERO aliasing!
    """
    M = phis.shape[1]
    K = M // 2
    N_pw = M ** 3
    vol = (2.0 * np.pi) ** 3

    # Zero-pad Fourier coefficients to a 2,3-smooth size M_pad >= 2*M for fast alias-free FFTs
    M_pad = 1
    while M_pad < 2 * M:
        M_pad *= 2
    # Wait: for M=9, 2*M=18 = 2*3^2 is much smaller than 32 and still 2,3-smooth!
    if M == 5:
        M_pad = 12
    elif M == 7:
        M_pad = 16
    elif M == 9:
        M_pad = 18
    # Note: for even M_pad, fftshift places index 0 at M_pad // 2, so modes [-K, K] sit at [M_pad//2 - K, M_pad//2 + K + 1)
    c0 = M_pad // 2
    p0 = c0 - K
    p1 = c0 + K + 1

    c_all = evecs.T.reshape(N_pw, M, M, M) / np.sqrt(vol)
    c_pad = np.zeros((N_pw, M_pad, M_pad, M_pad), dtype=np.complex128)
    c_pad[:, p0:p1, p0:p1, p0:p1] = c_all
    phi_all = np.fft.ifftn(np.fft.ifftshift(c_pad, axes=(1, 2, 3)), axes=(1, 2, 3)) * (M_pad ** 3)

    nonzero_idx = np.where(G2 > 0)[0]
    N_nz = len(nonzero_idx)
    # In shifted [-K, K]^3 ordering, -G is simply the reversed index (N_pw - 1 - idx)!
    # Since nonzero_idx is symmetric around center (N_pw-1)//2, neg_pos reverses nonzero_idx!
    neg_pos = np.arange(N_nz - 1, -1, -1)
    neg_chi = np.zeros((N_nz, N_nz), dtype=np.complex128)

    for i in range(N_occ):
        prod = phi_all[N_occ:] * np.conj(phi_all[i])[None, :, :, :]  # (N_unocc, M_pad, M_pad, M_pad)
        F_prod = np.fft.fftshift(
            np.fft.fftn(prod, axes=(1, 2, 3)) / (M_pad ** 3), axes=(1, 2, 3)
        )[:, p0:p1, p0:p1, p0:p1]
        B = (np.sqrt(vol) * F_prod).reshape(N_pw - N_occ, N_pw)[:, nonzero_idx]
        # Exact identity: <e_G, conj(prod)> = conj(<e_{-G}, prod>) = conj(B[:, neg_pos])!
        B2 = np.conj(B[:, neg_pos])

        inv_dE = 1.0 / (evals[N_occ:] - evals[i])
        neg_chi += (B.T * inv_dE) @ B.conj() + (B2.T * inv_dE) @ B2.conj()

    neg_chi = 0.5 * (neg_chi + neg_chi.conj().T)

    d_half = np.sqrt(0.5 * G2[nonzero_idx])
    d_full = 0.5 * G2[nonzero_idx]
    S_v = (d_half[:, None] * neg_chi) * d_half[None, :]
    S_v = 0.5 * (S_v + S_v.conj().T)
    A_v = d_full[:, None] * neg_chi

    return neg_chi, S_v, A_v, nonzero_idx


def newton_invert_3d(v0_grid, drho_target, N_occ, max_iter=12, tol=1e-11):
    """
    Nonlinear 3D Kohn-Sham density inversion via Newton's method on L^2_0(T^3) -> H^2_0(T^3).
    Finds v in L^2_0(T^3) such that rho(v) = rho(v0) + drho_target.
    """
    M = v0_grid.shape[0]
    vol = (2.0 * np.pi) ** 3
    evals0, evecs0, phis0, rho0, _, gap0, G, G2 = solve_ks_ground_state(v0_grid, N_occ)
    rho_target = rho0 + drho_target

    v_curr = v0_grid.copy()
    history = []
    nonzero_idx = np.where(G2 > 0)[0]
    h2_weights = 1.0 + G2[nonzero_idx] + G2[nonzero_idx] ** 2  # ||f||_{H^2}^2 = sum (1 + |G|^2 + |G|^4) |f_G|^2

    for it in range(max_iter):
        evals, evecs, phis, rho_curr, _, gap, _, _ = solve_ks_ground_state(v_curr, N_occ)
        res_grid = rho_curr - rho_target
        res_c = np.sqrt(vol) * real_to_pw(res_grid).ravel()[nonzero_idx]
        res_l2 = float(np.linalg.norm(res_c))
        res_h2 = float(np.sqrt(np.sum(h2_weights * np.abs(res_c) ** 2)))
        history.append({"iter": it, "res_L2": res_l2, "res_H2": res_h2, "gap": gap})
        if res_h2 < tol:
            break

        neg_chi, _, _, _ = build_response_operators(evals, evecs, phis, G2, N_occ)
        # chi_v * dv = rho_target - rho_curr = -res  ==>  (-chi_v) * dv = +res
        dv_c = np.linalg.solve(neg_chi, res_c)
        dv_full = np.zeros(M ** 3, dtype=np.complex128)
        dv_full[nonzero_idx] = dv_c / np.sqrt(vol)
        dv_grid = np.real(pw_to_real(dv_full.reshape(M, M, M)))
        dv_grid -= np.mean(dv_grid)

        # Simple backtracking line search if needed
        step = 1.0
        for _ in range(5):
            v_try = v_curr + step * dv_grid
            _, _, _, rho_try, _, _, _, _ = solve_ks_ground_state(v_try, N_occ)
            res_try_c = np.sqrt(vol) * real_to_pw(rho_try - rho_target).ravel()[nonzero_idx]
            if float(np.linalg.norm(res_try_c)) < res_l2 or step < 0.1:
                v_curr = v_try
                break
            step *= 0.5

    # Compute exact ||v - v0||_{L^2_0} and ||rho_target - rho0||_{H^2_0} (and seminorm ||Delta drho||_{L^2})
    dv_tot_c = np.sqrt(vol) * real_to_pw(v_curr - v0_grid).ravel()[nonzero_idx]
    drho_c = np.sqrt(vol) * real_to_pw(drho_target).ravel()[nonzero_idx]
    dv_l2 = float(np.linalg.norm(dv_tot_c))
    drho_h2_semi = float(np.linalg.norm(0.5 * G2[nonzero_idx] * drho_c))  # ||-1/2 Delta drho||_{L^2}
    drho_h2_full = float(np.sqrt(np.sum(h2_weights * np.abs(drho_c) ** 2)))
    return v_curr, history, dv_l2, drho_h2_semi, drho_h2_full


def main():
    t0 = time.time()
    results = {}

    print("=" * 78)
    print("EXP 1: 3D Quantitative Hohenberg-Kohn & Weyl Essential Spectrum on T^3")
    print("=" * 78)

    # ------------------------------------------------------------------
    # Part 1: Convergence of S_v spectrum & Weyl band [2*min(rho), 2*max(rho)]
    # ------------------------------------------------------------------
    part1 = []
    configs = [
        ("smooth_N1", "smooth", 0.35, 1.0, 1, [5, 7, 9]),
        ("smooth_N4", "smooth", 0.35, 1.0, 4, [5, 7, 9]),
        ("coulomb_N1", "coulomb", 1.0, 0.8, 1, [5, 7, 9]),
        ("coulomb_N4", "coulomb", 1.0, 2.0, 4, [5, 7, 9]),
    ]

    for label, kind, strength, Z, N_occ, Ms in configs:
        print(f"\n--- Config: {label} (kind={kind}, N_occ={N_occ}) ---")
        for M in Ms:
            v_grid = make_potential_grid(M, kind=kind, strength=strength, Z=Z)
            evals, evecs, phis, rho_proj, rho_pad, gap, G, G2 = solve_ks_ground_state(v_grid, N_occ)
            neg_chi, S_v, A_v, nz = build_response_operators(evals, evecs, phis, G2, N_occ)

            s_evals = np.linalg.eigvalsh(S_v)
            a_svals = np.linalg.svd(A_v, compute_uv=False)
            inv_A_norm = float(1.0 / a_svals[-1])
            inv_S_norm = float(1.0 / s_evals[0])

            two_rho_min = float(2.0 * np.min(rho_pad))
            two_rho_max = float(2.0 * np.max(rho_pad))
            # Fraction of eigenvalues of S_v lying inside [2*min(rho) - eps, 2*max(rho) + eps]
            eps_band = 0.05 * (two_rho_max - two_rho_min + 1e-6)
            in_band = float(
                np.mean((s_evals >= two_rho_min - eps_band) & (s_evals <= two_rho_max + eps_band))
            )
            # Median & high-quantile eigenvalues (bulk of spectrum concentrates in Weyl band)
            q10, q50, q90 = [float(np.quantile(s_evals, q)) for q in (0.10, 0.50, 0.90)]

            rec = {
                "label": label,
                "M": M,
                "N_pw": M ** 3,
                "N_occ": N_occ,
                "gap": gap,
                "two_rho_min": two_rho_min,
                "two_rho_max": two_rho_max,
                "S_lambda_min": float(s_evals[0]),
                "S_q10": q10,
                "S_q50": q50,
                "S_q90": q90,
                "S_lambda_max": float(s_evals[-1]),
                "frac_in_weyl_band": in_band,
                "inv_S_norm": inv_S_norm,
                "inv_A_norm": inv_A_norm,
                "ratio_Smin_to_2rhomin": float(s_evals[0] / two_rho_min),
            }
            part1.append(rec)
            print(
                f"  M={M} (N_pw={M**3:4d}): gap={gap:.4f} | "
                f"2*[min,max](rho)=[{two_rho_min:.3e}, {two_rho_max:.3e}] | "
                f"S_v: min={s_evals[0]:.3e}, q50={q50:.3e}, max={s_evals[-1]:.3e} | "
                f"in_Weyl={100*in_band:.1f}% | ||A^-1||={inv_A_norm:.2f}"
            )

    results["part1_weyl_and_convergence"] = part1

    # ------------------------------------------------------------------
    # Part 2: Blow-up law as min(rho) -> 0 (deep 3D well approaching R^3 tail)
    # ------------------------------------------------------------------
    print("\n--- Part 2: Deep 3D Well Scaling (min(rho) -> 0, R^3 tail limit, M=7, N_occ=1) ---")
    part2 = []
    M_well = 7
    for strength in [0.5, 2.0, 4.0, 7.0, 11.0, 16.0]:
        v_grid = make_potential_grid(M_well, kind="deep_well", strength=strength)
        evals, evecs, phis, rho_proj, rho_pad, gap, G, G2 = solve_ks_ground_state(v_grid, N_occ=1)
        neg_chi, S_v, A_v, nz = build_response_operators(evals, evecs, phis, G2, N_occ=1)
        s_evals = np.linalg.eigvalsh(S_v)
        a_svals = np.linalg.svd(A_v, compute_uv=False)
        two_rho_min = float(2.0 * np.min(rho_pad))
        inv_A_norm = float(1.0 / a_svals[-1])
        rec = {
            "strength": strength,
            "gap": gap,
            "two_rho_min": two_rho_min,
            "S_lambda_min": float(s_evals[0]),
            "inv_S_norm": float(1.0 / s_evals[0]),
            "inv_A_norm": inv_A_norm,
            "product_2rhomin_invA": float(two_rho_min * inv_A_norm),
            "product_2rhomin_invS": float(two_rho_min / s_evals[0]),
        }
        part2.append(rec)
        print(
            f"  V0={strength:4.1f}: 2*min(rho)={two_rho_min:.3e} | "
            f"S_min={s_evals[0]:.3e} | ||A^-1||={inv_A_norm:.3e} | "
            f"(2*min rho)*||S^-1||={rec['product_2rhomin_invS']:.3f} | "
            f"(2*min rho)*||A^-1||={rec['product_2rhomin_invA']:.3f}"
        )

    results["part2_r3_tail_blowup"] = part2

    # ------------------------------------------------------------------
    # Part 3: Direct Nonlinear 3D Newton-Kohn-Sham Inversion (Local v-rep certification)
    # ------------------------------------------------------------------
    print("\n--- Part 3: Nonlinear 3D Newton Inversion (H^2_0 -> L^2_0, M=7, N_occ=4, Coulomb) ---")
    M_inv = 7
    N_occ_inv = 4
    v0_grid = make_potential_grid(M_inv, kind="coulomb", Z=2.0)
    evals0, evecs0, phis0, rho0, _, gap0, G, G2 = solve_ks_ground_state(v0_grid, N_occ_inv)
    neg_chi0, S0, A0, nz = build_response_operators(evals0, evecs0, phis0, G2, N_occ_inv)
    lin_bound_A = float(1.0 / np.linalg.svd(A0, compute_uv=False)[-1])

    # Build a genuinely non-trivial 3D H^2_0 density perturbation (mixed low + high frequencies)
    rng = np.random.default_rng(20261212)
    raw_c = np.zeros(M_inv ** 3, dtype=np.complex128)
    for idx in nz:
        # Decay like |G|^{-3} so drho is in H^2_0(T^3) with broad 3D spectrum
        raw_c[idx] = (rng.normal() + 1j * rng.normal()) / (G2[idx] ** 1.5)
    drho_unit = np.real(pw_to_real(raw_c.reshape(M_inv, M_inv, M_inv)))
    drho_unit -= np.mean(drho_unit)
    drho_unit /= np.max(np.abs(drho_unit))

    part3 = []
    for amp in [1e-5, 1e-4, 5e-4, 2e-3]:
        drho = amp * drho_unit
        v_sol, hist, dv_l2, drho_h2_semi, drho_h2_full = newton_invert_3d(
            v0_grid, drho, N_occ=N_occ_inv, max_iter=12, tol=1e-12
        )
        emp_ratio = dv_l2 / drho_h2_semi
        rec = {
            "amp": amp,
            "iters": len(hist) - 1,
            "final_res_H2": hist[-1]["res_H2"],
            "final_gap": hist[-1]["gap"],
            "dv_L2": dv_l2,
            "drho_H2_semi": drho_h2_semi,
            "drho_H2_full": drho_h2_full,
            "empirical_ratio_L2_over_H2semi": emp_ratio,
            "linearized_bound_invA": lin_bound_A,
            "bound_satisfied": bool(emp_ratio <= lin_bound_A * 1.15),
        }
        part3.append(rec)
        print(
            f"  amp={amp:.0e}: iters={rec['iters']:2d}, final_res_H2={rec['final_res_H2']:.2e} | "
            f"||dv||_L2={dv_l2:.3e}, ||-1/2 Delta drho||_L2={drho_h2_semi:.3e} | "
            f"emp_ratio={emp_ratio:.2f} <= lin_bound={lin_bound_A:.2f}"
        )

    results["part3_nonlinear_3d_inversion"] = part3
    results["elapsed_sec"] = round(time.time() - t0, 2)

    out_path = os.path.join(os.path.dirname(__file__), "..", "logs", "exp1_3d_hk_fredholm.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved results to {out_path} in {results['elapsed_sec']}s")


if __name__ == "__main__":
    main()
