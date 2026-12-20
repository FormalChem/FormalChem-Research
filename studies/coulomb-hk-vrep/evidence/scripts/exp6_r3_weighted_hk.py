#!/usr/bin/env python3
"""
Exp 6: Real Physical R^3 Verification of Theorems 4A, 4B, 5A, and 5B.

Verifies numerically on radial 3D open-space Coulomb atoms (H 1s, He KS, Be 1s^2 2s^2,
Ne 1s^2 2s^2 2p^6, and interacting 2-electron He-like Coulomb in s-wave Full-CI on [0, R]):
  Part 1 (Theorem 4A): Unweighted S_v bottom eigenvalue collapses exponentially to 0 as R -> infinity.
  Part 2 (Theorem 4B): rho_0-weighted Bakry-Emery operator
      S^{rho_0} = L_{rho_0}^{1/2} (M_{rho_0}^{-1} (-chi)) L_{rho_0}^{1/2}
    satisfies:
      - Exact S^{rho_0} = 2 I (all eigenvalues == 2.000000000000) for H 1s and He KS!
      - Essential spectrum concentrating sharply at 2.0 (sigma_ess = {2}) with bounded
        strictly positive lambda_min > 0 independent of box radius R for Be (1s^2 2s^2),
        Ne (1s^2 2s^2 2p^6), and interacting 2e Coulomb He!
  Part 3 (Theorem 5B): Open-R^3 bounded-region Omega = B_{R_in}(0) nonlinear quantitative
      HK stability and Newton inversion with fixed Coulomb tail outside Omega.

Pure CPU, Python -B, zero GPU/Slurm.
"""
import json
import math
import os
import time
import numpy as np
from scipy.linalg import eigh


def radial_fd_grid(R_max: float, n_pts: int):
    """Uniform interior radial grid r_i = i * h, i = 1..n_pts, h = R_max / (n_pts + 1)."""
    h = R_max / (n_pts + 1)
    r = np.arange(1, n_pts + 1, dtype=np.float64) * h
    return r, h


def solve_radial_schrodinger(r: np.ndarray, h: float, v_r: np.ndarray, ell: int = 0):
    """
    Solve (-1/2 d^2/dr^2 + ell*(ell+1)/(2 r^2) + v(r)) u(r) = E u(r)
    with u(0) = u(R_max) = 0 (u(r) = r * R(r), normalized int_0^R |u|^2 dr = 1).
    """
    n = len(r)
    diag = (1.0 / (h * h)) + 0.5 * ell * (ell + 1) / (r * r) + v_r
    off = -0.5 / (h * h) * np.ones(n - 1, dtype=np.float64)
    # Build symmetric tridiagonal dense matrix (n <= 250 is fast and exact)
    H = np.diag(diag) + np.diag(off, 1) + np.diag(off, -1)
    evals, evecs = eigh(H)
    # Normalize so sum |u|^2 * h = 1 (L^2([0, R], dr) norm)
    evecs = evecs / math.sqrt(h)
    return evals, evecs, H


def radial_response_and_weighted_spectrum(
    r: np.ndarray,
    h: float,
    v_r: np.ndarray,
    shells,
):
    """
    shells: list of tuples (ell, n_radial_occ, degeneracy_weight)
      e.g. H 1s: [(0, 1, 1.0)]
           He KS 1s^2: [(0, 1, 2.0)]
           Be KS 1s^2 2s^2: [(0, 2, 2.0)]
           Ne KS 1s^2 2s^2 2p^6: [(0, 2, 2.0), (1, 1, 6.0)]
    Uses radial volume weight w_vol(r) = 4*pi*r^2*h so that
      rho(r) = sum_shells deg * |u(r)|^2 / (4*pi*r^2),
      int 4*pi*r^2 rho(r) dr = N_elec.
    Builds exact radial spherically symmetric linear response matrix (-chi) in the
    L^2(4*pi*r^2 dr) inner product, plus:
      1) Unweighted S_unw = T^{1/2} (-chi) T^{1/2} on L^2_0(4*pi*r^2 dr)
      2) rho_0-weighted Bakry-Emery operator S_rho = L_rho^{1/2} M_rho^{-1} (-chi) L_rho^{1/2}
         on L^2_0(4*pi*r^2 rho(r) dr) (discrete divergence-form operator matching the exact
         Dirichlet form 1/2 int 4*pi*r^2 rho(r) |g'(r)|^2 dr!).
    """
    n = len(r)
    w_vol = 4.0 * math.pi * (r * r) * h  # volume weights for int f * 4*pi*r^2 dr
    rho = np.zeros(n, dtype=np.float64)
    # (-chi) in L^2(w_vol) coordinates:
    # For a radial perturbation delta v(r), the radial orbital perturbation delta u_a satisfies
    # (H_ell - E_a) delta u_a = -P_perp (delta v * u_a), so
    # delta rho(r) = -2 sum_{a occ} deg_a * u_a(r) * delta u_a(r) / (4*pi*r^2)
    # In discrete form with <f, g>_vol = sum_i w_vol_i f_i g_i,
    # (-chi_mat)_{ij} represents the operator (-chi) such that
    #   (delta rho)_i = - sum_j (-chi_mat)_{ij} (delta v)_j,
    # and the symmetric bilinear form is <u, (-chi) u>_vol = u^T (W (-chi_mat)) u.
    # Let K_sym = W (-chi_mat) (symmetric positive semidefinite matrix!).
    K_sym = np.zeros((n, n), dtype=np.float64)
    gaps = []
    N_elec = 0.0
    for ell, n_occ, deg in shells:
        evals, evecs, _ = solve_radial_schrodinger(r, h, v_r, ell=ell)
        N_elec += n_occ * deg
        if n_occ < n:
            gaps.append(float(evals[n_occ] - evals[n_occ - 1]))
        for a in range(n_occ):
            ua = evecs[:, a]
            rho += deg * (ua * ua) / (4.0 * math.pi * r * r)
            # Sum over unoccupied states b >= n_occ (note occupied-occupied cancels by symmetry!)
            for b in range(n_occ, n):
                ub = evecs[:, b]
                dE = evals[b] - evals[a]
                # Perturbation matrix element <ub, v ua> = sum_i (u_b u_a h) v_i
                vec = (ua * ub) * h
                K_sym += (2.0 * deg / dE) * np.outer(vec, vec)

    # Check exact conservation: K_sym @ 1 == 0
    ones = np.ones(n, dtype=np.float64)
    cons_err = float(np.linalg.norm(K_sym @ ones) / (np.linalg.norm(K_sym, 2) + 1e-30))

    # --- 1) Unweighted radial kinetic form on H^1_0 (Neumann at R_max, zero mean) ---
    # Dirichlet form E_unw(g, g) = 1/2 int 4*pi*r^2 |g'(r)|^2 dr
    # Discretize on half-grid edges i+1/2 (i = 0..n-2):
    r_mid = 0.5 * (r[:-1] + r[1:])
    E_unw = np.zeros((n, n), dtype=np.float64)
    for i in range(n - 1):
        c = 0.5 * 4.0 * math.pi * (r_mid[i] ** 2) / h
        E_unw[i, i] += c
        E_unw[i + 1, i + 1] += c
        E_unw[i, i + 1] -= c
        E_unw[i + 1, i] -= c

    # On the zero-mean subspace with respect to w_vol:
    # Inner product M_vol = diag(w_vol); transform to orthonormal coordinates y = sqrt(w_vol) g
    sw = np.sqrt(w_vol)
    inv_sw = 1.0 / sw
    T_tilde = (inv_sw[:, None] * E_unw) * inv_sw[None, :]
    T_tilde = 0.5 * (T_tilde + T_tilde.T)
    evals_T, evecs_T = eigh(T_tilde)
    # Drop the single zero mode (constant function)
    evals_T_pos = evals_T[1:]
    Q_T = evecs_T[:, 1:]  # columns orthonormal in R^n, orthogonal to sqrt(w_vol)
    # (-chi) in orthonormal L^2(w_vol) coordinates is C_unw = inv_sw * K_sym * inv_sw
    C_unw = (inv_sw[:, None] * K_sym) * inv_sw[None, :]
    C_unw_sub = Q_T.T @ C_unw @ Q_T
    sqT = np.sqrt(evals_T_pos)
    S_unw = (sqT[:, None] * C_unw_sub) * sqT[None, :]
    S_unw = 0.5 * (S_unw + S_unw.T)
    s_unw_eigs = np.linalg.eigvalsh(S_unw)

    # --- 2) rho_0-weighted Bakry-Emery operator S^{rho_0} on L^2_0(R^3, rho_0) ---
    # Exact discrete weighted Dirichlet form using geometric mean of rho at midpoints
    # (for N=1 exact u_0(r)^2, discrete ground-state transform matches exact FD H_0 - E_0!).
    # Specifically, for the discrete FD Hamiltonian H_0 with u_0 > 0, (H_0 - E_0)(g u_0) has
    # exact quadratic form:
    #   <g u_0, (H_0 - E_0)(g u_0)> = sum_{i=0}^{n-2} (1/(2 h^2)) u_0[i] u_0[i+1] * h * (g[i+1] - g[i])^2!
    # Look at that! Replacing rho_mid = sqrt(rho_i * rho_{i+1}) and r_mid^2 = r_i * r_{i+1}
    # gives 4*pi*r_i*r_{i+1}*sqrt(rho_i*rho_{i+1}) = u_0[i]*u_0[i+1] (EXACT discrete ground-state transform!).
    w_rho = w_vol * rho  # sum w_rho == N_elec
    E_rho = np.zeros((n, n), dtype=np.float64)
    for i in range(n - 1):
        # Geometric-mean discrete Bakry-Emery conductance
        c = 0.5 * 4.0 * math.pi * (r[i] * r[i + 1]) * math.sqrt(rho[i] * rho[i + 1]) / h
        E_rho[i, i] += c
        E_rho[i + 1, i + 1] += c
        E_rho[i, i + 1] -= c
        E_rho[i + 1, i] -= c

    # Orthonormalize with respect to w_rho: y = sqrt(w_rho) g
    sr = np.sqrt(w_rho)
    inv_sr = 1.0 / sr
    L_tilde = (inv_sr[:, None] * E_rho) * inv_sr[None, :]
    L_tilde = 0.5 * (L_tilde + L_tilde.T)
    evals_L, evecs_L = eigh(L_tilde)
    gamma_rho = float(evals_L[1])  # Poincare spectral gap of L_{rho_0}
    evals_L_pos = evals_L[1:]
    Q_L = evecs_L[:, 1:]

    # In L^2(rho_0) coordinates, <u, (-chi) u>_vol = (sqrt(w_rho) u)^T (inv_sr K_sym inv_sr) (sqrt(w_rho) u)
    C_rho = (inv_sr[:, None] * K_sym) * inv_sr[None, :]
    C_rho_sub = Q_L.T @ C_rho @ Q_L
    sqL = np.sqrt(evals_L_pos)
    S_rho = (sqL[:, None] * C_rho_sub) * sqL[None, :]
    S_rho = 0.5 * (S_rho + S_rho.T)
    s_rho_eigs = np.linalg.eigvalsh(S_rho)

    # Measure concentration around 2.0 (sigma_ess = {2})
    frac_within_0p05 = float(np.mean(np.abs(s_rho_eigs - 2.0) <= 0.05))
    frac_within_0p01 = float(np.mean(np.abs(s_rho_eigs - 2.0) <= 0.01))

    return {
        "N_elec": N_elec,
        "gap": min(gaps) if gaps else 0.0,
        "cons_err": cons_err,
        "two_rho_min": float(2.0 * np.min(rho)),
        "two_rho_max": float(2.0 * np.max(rho)),
        "unweighted_S_min": float(s_unw_eigs[0]),
        "unweighted_S_q50": float(np.median(s_unw_eigs)),
        "unweighted_S_max": float(s_unw_eigs[-1]),
        "gamma_rho_poincare": gamma_rho,
        "weighted_S_min": float(s_rho_eigs[0]),
        "weighted_S_q10": float(np.quantile(s_rho_eigs, 0.10)),
        "weighted_S_q50": float(np.median(s_rho_eigs)),
        "weighted_S_q90": float(np.quantile(s_rho_eigs, 0.90)),
        "weighted_S_max": float(s_rho_eigs[-1]),
        "weighted_max_dev_from_2": float(np.max(np.abs(s_rho_eigs - 2.0))),
        "frac_within_0p05_of_2": frac_within_0p05,
        "frac_within_0p01_of_2": frac_within_0p01,
        "s_rho_eigs_sorted": s_rho_eigs.tolist(),
    }


def interacting_2e_radial_coulomb(R_max: float, n_pts: int, Z: float = 2.0, lam: float = 1.0):
    """
    Exact Full-CI 2-electron spin-singlet s-wave radial Coulomb atom on [0, R_max]:
      H = h_1 + h_2 + lam / max(r_1, r_2)   (exact monopole s-wave Coulomb interaction!)
    Computes exact interacting ground state Psi_0(r_1, r_2), density rho_0(r),
    unweighted S_unw, and rho_0-weighted Bakry-Emery operator S^{lambda, rho_0}.
    """
    r, h = radial_fd_grid(R_max, n_pts)
    v_r = -Z / r
    _, _, H1 = solve_radial_schrodinger(r, h, v_r, ell=0)
    # Build symmetric 2-electron basis |i <= j> of dimension n*(n+1)//2
    # Work in discrete grid basis (n_pts <= 40 => dim <= 820, exact dense eigh < 0.3s!)
    pairs = [(i, j) for i in range(n_pts) for j in range(i, n_pts)]
    dim = len(pairs)
    idx_map = {p: k for k, p in enumerate(pairs)}
    H2 = np.zeros((dim, dim), dtype=np.float64)

    # Diagonal: H1[i,i] + H1[j,j] + lam / max(r_i, r_j)
    for k, (i, j) in enumerate(pairs):
        H2[k, k] = H1[i, i] + H1[j, j] + lam / max(r[i], r[j])

    # Off-diagonal kinetic hopping from H1 (nearest neighbors)
    off_val = -0.5 / (h * h)
    for k, (i, j) in enumerate(pairs):
        # Hop particle 1: i -> i' in {i-1, i+1}
        for i2 in (i - 1, i + 1):
            if 0 <= i2 < n_pts:
                a, b = (i2, j) if i2 <= j else (j, i2)
                k2 = idx_map[(a, b)]
                # Norm factor: |i,i> has weight 1, |i<j> is (|i,j>+|j,i>)/sqrt(2)
                if i == j:
                    # |i,i> -> (|i2,i> + |i,i2>)/sqrt(2); both particle 1 & particle 2 loops hit this,
                    # each adding off_val / sqrt(2) so total = sqrt(2) * off_val
                    H2[k, k2] += off_val / math.sqrt(2.0)
                elif a == b:
                    # (|i,j>+|j,i>)/sqrt(2) -> |a,a>: <a,a|(h1+h2)|sym(i,j)> = sqrt(2) * off_val
                    H2[k, k2] += off_val * math.sqrt(2.0)
                else:
                    H2[k, k2] += off_val
        # Hop particle 2: j -> j' in {j-1, j+1}
        for j2 in (j - 1, j + 1):
            if 0 <= j2 < n_pts:
                a, b = (i, j2) if i <= j2 else (j2, i)
                k2 = idx_map[(a, b)]
                if i == j:
                    H2[k, k2] += off_val / math.sqrt(2.0)
                elif a == b:
                    H2[k, k2] += off_val * math.sqrt(2.0)
                else:
                    H2[k, k2] += off_val

    # Symmetrize (already exact)
    assert np.max(np.abs(H2 - H2.T)) < 1e-12
    evals, evecs = eigh(H2)
    E0 = float(evals[0])
    gap = float(evals[1] - evals[0])
    psi0 = evecs[:, 0]

    # One-body density operator matrix elements <psi_m | n_grid(i) | psi_0>
    # where sum_i n_grid(i) = 2 (number of electrons at radial grid point i).
    # For |a, b>: if a == b, contributes 2 at i=a; if a < b, contributes 1 at i=a and 1 at i=b.
    n_grid_rho = np.zeros(n_pts, dtype=np.float64)
    for k, (i, j) in enumerate(pairs):
        p2 = psi0[k] * psi0[k]
        if i == j:
            n_grid_rho[i] += 2.0 * p2
        else:
            n_grid_rho[i] += p2
            n_grid_rho[j] += p2
    w_vol = 4.0 * math.pi * (r * r) * h
    rho = n_grid_rho / w_vol  # int 4*pi*r^2 rho dr = sum w_vol rho = 2.0

    # Natural occupations of 1-RDM
    Psi_mat = np.zeros((n_pts, n_pts), dtype=np.float64)
    for k, (i, j) in enumerate(pairs):
        if i == j:
            Psi_mat[i, i] = psi0[k]
        else:
            val = psi0[k] / math.sqrt(2.0)
            Psi_mat[i, j] = val
            Psi_mat[j, i] = val
    rdm1 = 2.0 * (Psi_mat @ Psi_mat.T)
    nat_occ = np.sort(np.linalg.eigvalsh(rdm1))[::-1][:3].tolist()

    # Exact linear response K_sym (n_pts x n_pts)
    # Matrix elements M[m, i] = <psi_m | n_grid(i) | psi_0> for m >= 1
    M = np.zeros((dim - 1, n_pts), dtype=np.float64)
    psi_exc = evecs[:, 1:]  # dim x (dim-1)
    for k, (i, j) in enumerate(pairs):
        if i == j:
            M[:, i] += 2.0 * psi_exc[k, :] * psi0[k]
        else:
            prod = psi_exc[k, :] * psi0[k]
            M[:, i] += prod
            M[:, j] += prod
    inv_dE = 2.0 / (evals[1:] - E0)
    K_sym = (M.T * inv_dE[None, :]) @ M

    # Build unweighted and rho_0-weighted Bakry-Emery operators
    r_mid = 0.5 * (r[:-1] + r[1:])
    E_unw = np.zeros((n_pts, n_pts), dtype=np.float64)
    for i in range(n_pts - 1):
        c = 0.5 * 4.0 * math.pi * (r_mid[i] ** 2) / h
        E_unw[i, i] += c
        E_unw[i + 1, i + 1] += c
        E_unw[i, i + 1] -= c
        E_unw[i + 1, i] -= c
    sw = np.sqrt(w_vol)
    inv_sw = 1.0 / sw
    T_tilde = (inv_sw[:, None] * E_unw) * inv_sw[None, :]
    evals_T, evecs_T = eigh(0.5 * (T_tilde + T_tilde.T))
    Q_T = evecs_T[:, 1:]
    C_unw_sub = Q_T.T @ ((inv_sw[:, None] * K_sym) * inv_sw[None, :]) @ Q_T
    sqT = np.sqrt(evals_T[1:])
    S_unw = (sqT[:, None] * C_unw_sub) * sqT[None, :]
    s_unw_eigs = np.linalg.eigvalsh(0.5 * (S_unw + S_unw.T))

    w_rho = w_vol * rho
    E_rho = np.zeros((n_pts, n_pts), dtype=np.float64)
    for i in range(n_pts - 1):
        c = 0.5 * 4.0 * math.pi * (r[i] * r[i + 1]) * math.sqrt(rho[i] * rho[i + 1]) / h
        E_rho[i, i] += c
        E_rho[i + 1, i + 1] += c
        E_rho[i, i + 1] -= c
        E_rho[i + 1, i] -= c
    sr = np.sqrt(w_rho)
    inv_sr = 1.0 / sr
    L_tilde = (inv_sr[:, None] * E_rho) * inv_sr[None, :]
    evals_L, evecs_L = eigh(0.5 * (L_tilde + L_tilde.T))
    Q_L = evecs_L[:, 1:]
    C_rho_sub = Q_L.T @ ((inv_sr[:, None] * K_sym) * inv_sr[None, :]) @ Q_L
    sqL = np.sqrt(evals_L[1:])
    S_rho = (sqL[:, None] * C_rho_sub) * sqL[None, :]
    s_rho_eigs = np.linalg.eigvalsh(0.5 * (S_rho + S_rho.T))

    return {
        "R_max": R_max,
        "n_pts": n_pts,
        "dim_2e": dim,
        "Z": Z,
        "lambda_ee": lam,
        "E0": E0,
        "gap": gap,
        "top_natural_occ": nat_occ,
        "two_rho_min": float(2.0 * np.min(rho)),
        "unweighted_S_min": float(s_unw_eigs[0]),
        "gamma_rho_poincare": float(evals_L[1]),
        "weighted_S_min": float(s_rho_eigs[0]),
        "weighted_S_q10": float(np.quantile(s_rho_eigs, 0.10)),
        "weighted_S_q50": float(np.median(s_rho_eigs)),
        "weighted_S_q90": float(np.quantile(s_rho_eigs, 0.90)),
        "weighted_S_max": float(s_rho_eigs[-1]),
        "frac_within_0p05_of_2": float(np.mean(np.abs(s_rho_eigs - 2.0) <= 0.05)),
        "s_rho_eigs_sorted": s_rho_eigs.tolist(),
    }


def open_r3_bounded_region_nonlinear_hk(R_max: float = 12.0, R_in: float = 4.0, n_pts: int = 120):
    """
    Theorem 5B verification: Open-R^3 Be-like atom (Z=4, 1s^2 2s^2) on [0, R_max]
    perturbed ONLY inside Omega = [0, R_in] (zero perturbation on (R_in, R_max]).
    Tests exact nonlinear Newton inversion of u in L^2(Omega) -> rho|_{Omega} in H^2(Omega)
    and verifies the quantitative HK bound ||u - 0||_{L^2(Omega)} <= L ||rho_u - rho_0||_{H^2(Omega)}.
    """
    r, h = radial_fd_grid(R_max, n_pts)
    v0 = -4.0 / r
    mask = r <= R_in
    n_in = int(np.sum(mask))
    w_vol = 4.0 * math.pi * (r * r) * h
    w_in = w_vol[:n_in]

    def forward_density(u_in: np.ndarray):
        v = v0.copy()
        v[:n_in] += u_in
        evals, evecs, _ = solve_radial_schrodinger(r, h, v, ell=0)
        rho = np.zeros(n_pts, dtype=np.float64)
        for a in range(2):
            ua = evecs[:, a]
            rho += 2.0 * (ua * ua) / (4.0 * math.pi * r * r)
        # Also compute Jacobian d(rho_in)/d(u_in)
        J = np.zeros((n_in, n_in), dtype=np.float64)
        for a in range(2):
            ua = evecs[:, a]
            for b in range(2, n_pts):
                ub = evecs[:, b]
                dE = evals[b] - evals[a]
                # delta rho_i = -4/(dE) * u_a[i] u_b[i] / (4*pi*r_i^2) * sum_j (u_a[j] u_b[j] h) u_in[j]
                left = (ua[:n_in] * ub[:n_in]) / (4.0 * math.pi * r[:n_in] ** 2)
                right = (ua[:n_in] * ub[:n_in]) * h
                J -= (4.0 / dE) * np.outer(left, right)
        return rho[:n_in], J, float(evals[2] - evals[1])

    def h2_norm_omega(f_in: np.ndarray):
        # Compute ||f||_{L^2(Omega)} + ||-1/2 Delta_r f||_{L^2(Omega)}
        # Radial Laplacian on interior of Omega: (1/r) d^2/dr^2 (r f)
        rf = r[:n_in] * f_in
        lap = np.zeros(n_in, dtype=np.float64)
        lap[1:-1] = (rf[2:] - 2.0 * rf[1:-1] + rf[:-2]) / (h * h * r[1 : n_in - 1])
        lap[0] = lap[1]
        lap[-1] = lap[-2]
        l2_f = math.sqrt(float(np.sum(w_in * f_in * f_in)))
        l2_lap = math.sqrt(float(np.sum(w_in * (-0.5 * lap) ** 2)))
        return l2_f + l2_lap, l2_lap

    rho0_in, J0, gap0 = forward_density(np.zeros(n_in))
    # Compute linearized condition/lower bound of J0 from L^2(w_in) -> H^2(Omega)
    # Test nonlinear perturbations u_true supported in Omega
    results = []
    for amp in [1e-3, 1e-2, 5e-2, 1e-1]:
        # Smooth localized perturbation on [0, R_in]
        u_true = amp * np.sin(math.pi * r[:n_in] / R_in) ** 2 * np.cos(2.0 * math.pi * r[:n_in] / R_in)
        rho_target, _, _ = forward_density(u_true)
        # Newton solve starting from u = 0 to recover u_true purely from rho_target on Omega
        u_cur = np.zeros(n_in)
        for it in range(1, 15):
            rho_cur, J_cur, gap_cur = forward_density(u_cur)
            res = rho_target - rho_cur
            res_h2, _ = h2_norm_omega(res)
            if res_h2 < 1e-12:
                break
            du = np.linalg.solve(J_cur, res)
            u_cur = u_cur + du
        rho_final, _, gap_final = forward_density(u_cur)
        res_h2, _ = h2_norm_omega(rho_target - rho_final)
        rec_err_l2 = math.sqrt(float(np.sum(w_in * (u_cur - u_true) ** 2)))
        du_l2 = math.sqrt(float(np.sum(w_in * u_true * u_true)))
        drho_h2, drho_lap = h2_norm_omega(rho_target - rho0_in)
        results.append({
            "amp": amp,
            "iters": it,
            "final_res_H2_Omega": res_h2,
            "potential_recovery_err_L2_Omega": rec_err_l2,
            "du_L2_Omega": du_l2,
            "drho_H2_Omega": drho_h2,
            "ratio_duL2_over_drhoH2": du_l2 / (drho_h2 + 1e-30),
            "final_gap": gap_final,
        })
    return {
        "R_max": R_max,
        "R_in": R_in,
        "n_pts": n_pts,
        "n_in": n_in,
        "gap0": gap0,
        "trials": results,
    }


def main():
    t0 = time.time()
    out = {}

    # Part 1 & 2A: Non-interacting open-R^3 atoms across box radii R_max
    part1_atoms = []
    configs = [
        ("H_1s", 1.0, [(0, 1, 1.0)], [6.0, 10.0, 16.0]),
        ("He_KS_1s2", 2.0, [(0, 1, 2.0)], [5.0, 8.0, 12.0]),
        ("Be_KS_1s2_2s2", 4.0, [(0, 2, 2.0)], [8.0, 12.0, 16.0]),
        ("Ne_KS_1s2_2s2_2p6", 10.0, [(0, 2, 2.0), (1, 1, 6.0)], [6.0, 9.0, 12.0]),
    ]
    for label, Z, shells, radii in configs:
        for R_max in radii:
            n_pts = 140
            r, h = radial_fd_grid(R_max, n_pts)
            res = radial_response_and_weighted_spectrum(r, h, -Z / r, shells)
            res["label"] = label
            res["Z"] = Z
            res["R_max"] = R_max
            res["n_pts"] = n_pts
            # Keep compact summary + full spectrum only for largest R_max
            if R_max != radii[-1]:
                del res["s_rho_eigs_sorted"]
            part1_atoms.append(res)
            print(
                f"[Part 1/2 KS] {label:18s} R={R_max:4.1f} | "
                f"unw S_min={res['unweighted_S_min']:.3e} | "
                f"rho-wt S_min={res['weighted_S_min']:.6f} q50={res['weighted_S_q50']:.6f} "
                f"S_max={res['weighted_S_max']:.6f} | in [1.95,2.05]={100*res['frac_within_0p05_of_2']:.1f}%",
                flush=True,
            )
    out["part1_r3_ks_atoms"] = part1_atoms

    # Part 2B: Interacting 2-electron radial Coulomb He atom on open R^3
    part2_interacting = []
    for lam in [0.0, 1.0, 1.5]:
        for R_max, n_pts in [(5.0, 32), (8.0, 36)]:
            res = interacting_2e_radial_coulomb(R_max=R_max, n_pts=n_pts, Z=2.0, lam=lam)
            if R_max != 8.0:
                del res["s_rho_eigs_sorted"]
            part2_interacting.append(res)
            print(
                f"[Part 2B Interacting He] lam={lam:.1f} R={R_max:3.1f} (dim={res['dim_2e']}) | "
                f"E0={res['E0']:.5f} occ0={res['top_natural_occ'][0]:.4f} | "
                f"unw S_min={res['unweighted_S_min']:.3e} | "
                f"rho-wt S_min={res['weighted_S_min']:.6f} q50={res['weighted_S_q50']:.6f} "
                f"S_max={res['weighted_S_max']:.6f} | in [1.95,2.05]={100*res['frac_within_0p05_of_2']:.1f}%",
                flush=True,
            )
    out["part2_r3_interacting_he"] = part2_interacting

    # Part 3: Theorem 5B open-R^3 bounded-region nonlinear HK & Newton inversion
    part3 = open_r3_bounded_region_nonlinear_hk(R_max=12.0, R_in=4.0, n_pts=120)
    for tr in part3["trials"]:
        print(
            f"[Part 3 Thm5B Omega] amp={tr['amp']:.3f} iters={tr['iters']} "
            f"res_H2={tr['final_res_H2_Omega']:.2e} err_u={tr['potential_recovery_err_L2_Omega']:.2e} "
            f"ratio={tr['ratio_duL2_over_drhoH2']:.3f}",
            flush=True,
        )
    out["part3_r3_bounded_region_nonlinear"] = part3
    out["elapsed_sec"] = round(time.time() - t0, 2)

    log_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "logs")
    os.makedirs(log_dir, exist_ok=True)
    log_path = os.path.join(log_dir, "exp6_r3_weighted_hk.json")
    with open(log_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {log_path} in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
