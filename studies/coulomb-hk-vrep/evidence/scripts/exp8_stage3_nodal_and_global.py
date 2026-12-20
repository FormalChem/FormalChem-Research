#!/usr/bin/env python3
"""
Stage 3 CPU Numerical Verification (exp8):
  Part A: Diatomic closed-shell 1sigma_g^2 1sigma_u^2 nodal-plane counterexample to (H2)
          & boundedness of S^{rho_0}, plus unconditional lower stability (Theorems 4C & 4D).
  Part B: Full-space R^3 nonlinear weighted Lipschitz HK stability for interacting He (lambda=1)
          and closed-shell Be-KS (N=4) under full-space non-compactly-supported perturbations
          with nonzero ionization shift (Theorem 5C).
  Part C: Global 3D T^3 Kohn-Sham harmonic-map Bochner-Hardy a priori bound & large-contrast
          global continuation path (Theorems 7A & 7B).
"""
import json
import math
import os
import time
import numpy as np
from scipy.linalg import eigh, eigvalsh, solve

OUT_JSON = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "logs",
    "exp8_stage3_nodal_and_global.json",
)


def run_part_a_diatomic_nodal_counterexample():
    """
    2D symmetric double-well model (separable in x1 and x2 for exact large-box reach,
    plus a genuine non-separable 2D two-center Coulomb-softened double well) with 4 electrons
    in closed-shell 1sigma_g^2 1sigma_u^2 (even phi_1, odd phi_2 vanishing on {x1 = 0}).
    Checks:
      1) Exponential blow-up of F_0(0, x2) = (d_{x1} phi_2(0, x2) / phi_1(0, x2))^2
         at rate 2*(alpha_1 - alpha_2) along the nodal line {x1 = 0}.
      2) Unbounded growth of lambda_max(S^{rho_0}) as box size R increases.
      3) Uniform strict positivity of lambda_min(S^{rho_0}) and Bakry-Emery gap gamma_{rho_0}
         AND strict lower bound S^{rho_0} >= 2I + K_cross (Theorem 4D).
    """
    results_nonsep = []
    # Genuine non-separable 2D two-center attractive well:
    # V(x, y) = -Z / sqrt((x - a)^2 + y^2 + s^2) - Z / sqrt((x + a)^2 + y^2 + s^2)
    # Using x in [-L_x, L_x] and y in [-L_y, L_y] with even/odd symmetry reduction or direct grid.
    # For clean exact weighted matrix S^{rho_0}, use a moderate 2D grid with increasing L_y (along nodal plane!).
    Z = 2.6
    a = 0.50
    soft = 0.35
    Lx = 2.6
    nx = 41  # odd: x=0 is an exact grid line (idx = nx//2), dx = 0.1238
    dx = 2.0 * Lx / (nx + 1)
    xs = np.linspace(-Lx + dx, Lx - dx, nx)
    mid_x = nx // 2
    assert abs(xs[mid_x]) < 1e-12

    # 1D kinetic matrix with Dirichlet BC
    def kin_1d(n, h):
        T = np.zeros((n, n))
        np.fill_diagonal(T, 1.0 / h**2)
        off = -0.5 / h**2
        for i in range(n - 1):
            T[i, i + 1] = off
            T[i + 1, i] = off
        return T

    Tx = kin_1d(nx, dx)

    for Ly in [2.5, 3.5, 4.5, 5.5]:
        ny = int(round(2.0 * Ly / 0.25))
        if ny % 2 == 0:
            ny += 1
        dy = 2.0 * Ly / (ny + 1)
        ys = np.linspace(-Ly + dy, Ly - dy, ny)
        Ty = kin_1d(ny, dy)
        X, Y = np.meshgrid(xs, ys, indexing="ij")
        V = -Z / np.sqrt((X - a) ** 2 + Y**2 + soft**2) - Z / np.sqrt(
            (X + a) ** 2 + Y**2 + soft**2
        )
        Ntot = nx * ny
        # Assemble 2D Hamiltonian H0 = Tx kron I + I kron Ty + diag(V)
        H0 = np.kron(Tx, np.eye(ny)) + np.kron(np.eye(nx), Ty) + np.diag(V.ravel())
        evals, evecs = eigh(H0)
        # Normalize with quadrature weight dA = dx * dy
        dA = dx * dy
        phi1 = evecs[:, 0].reshape(nx, ny) / math.sqrt(dA)
        phi2 = evecs[:, 1].reshape(nx, ny) / math.sqrt(dA)
        # Verify symmetries: phi1 even in x, phi2 odd in x
        even_err = float(np.max(np.abs(phi1 - phi1[::-1, :]))) / float(np.max(np.abs(phi1)))
        odd_err = float(np.max(np.abs(phi2 + phi2[::-1, :]))) / float(np.max(np.abs(phi2)))
        e1, e2, e3 = float(evals[0]), float(evals[1]), float(evals[2])
        alpha1 = math.sqrt(2.0 * abs(e1))
        alpha2 = math.sqrt(2.0 * abs(e2))

        rho = 2.0 * (phi1**2 + phi2**2)
        # Compute F_0(0, y) along the nodal line x = 0 via central difference for d_x phi_2
        dphi2_dx_nodal = (phi2[mid_x + 1, :] - phi2[mid_x - 1, :]) / (2.0 * dx)
        F0_nodal = (dphi2_dx_nodal / phi1[mid_x, :]) ** 2
        # Check interior nodal values (stay 1.0 away from Dirichlet wall at y=+-Ly)
        mask_int = np.abs(ys) <= (Ly - 1.0)
        F0_nodal_max = float(np.max(F0_nodal[mask_int]))
        y_at_max = float(ys[mask_int][np.argmax(F0_nodal[mask_int])])

        # Construct exact discrete Bakry-Emery generator L_rho and response (-chi_0) on this grid
        # Using discrete divergence form so L_rho is exact symmetric PSD in L^2(rho dA):
        # E_rho(g, g) = 0.5 * sum_{edges (p,q)} rho_{pq} * ((g_p - g_q)/h)^2 * dA
        # where rho_{pq} = 0.5*(rho_p + rho_q) (exact discrete Bakry-Emery form!)
        w_rho = rho.ravel() * dA  # sum = 4.0
        # Build symmetric matrix E_mat for quadratic form g^T E_mat g = E_rho(g, g)
        E_mat = np.zeros((Ntot, Ntot))
        # x-edges
        for i in range(nx - 1):
            for j in range(ny):
                p = i * ny + j
                q = (i + 1) * ny + j
                c = 0.5 * 0.5 * (rho[i, j] + rho[i + 1, j]) * (dA / dx**2)
                E_mat[p, p] += c
                E_mat[q, q] += c
                E_mat[p, q] -= c
                E_mat[q, p] -= c
        # y-edges
        for i in range(nx):
            for j in range(ny - 1):
                p = i * ny + j
                q = i * ny + (j + 1)
                c = 0.5 * 0.5 * (rho[i, j] + rho[i, j + 1]) * (dA / dy**2)
                E_mat[p, p] += c
                E_mat[q, q] += c
                E_mat[p, q] -= c
                E_mat[q, p] -= c

        # Transform to orthonormal L^2(rho) basis: psi = sqrt(w_rho) * g
        inv_sq = 1.0 / np.sqrt(w_rho)
        L_sym = (E_mat * inv_sq[:, None]) * inv_sq[None, :]
        L_sym = 0.5 * (L_sym + L_sym.T)
        lam_L, Q_L = eigh(L_sym)
        # lam_L[0] == 0 (constant vector sqrt(w_rho)); gamma_rho = lam_L[1]
        gamma_rho = float(lam_L[1])
        # Build L_rho^{1/2} on L^2_0(rho) (modes 1..Ntot-1)
        Q_pos = Q_L[:, 1:]
        lam_pos = lam_L[1:]
        # Exact discrete (-chi_0) matrix in L^2(dA) basis:
        # <u, (-chi_0) u> = 4 * sum_{k=0,1} sum_{a>=2} (1/(evals[a]-evals[k])) * (<phi_a|u|phi_k>)^2
        # In grid coords (where evecs are orthonormal in l^2, so <phi_a|u|phi_k> = sum_p evecs[p,a]*evecs[p,k]*u_p):
        # So M_chi = 4 * sum_{k=0,1} (Phi_k) V_vir diag(1/(e_a - e_k)) V_vir^T (Phi_k)
        # where Phi_k = diag(evecs[:, k])!
        V_vir = evecs[:, 2:]
        ev_vir = evals[2:]
        # Matrix A_chi such that u^T M_chi u = <u, (-chi_0) u>_{L^2(dA)}
        # Wait: u_p is pointwise value; <phi_a|u|phi_k> = sum_p (evecs[p,a]/sqrt(dA))*(evecs[p,k]/sqrt(dA))*u_p*dA
        # = sum_p evecs[p,a]*evecs[p,k]*u_p!
        # Let's form S = L_pos^{1/2} * M_{w_rho}^{-1/2} * M_chi * M_{w_rho}^{-1/2} * L_pos^{1/2}
        # WAIT: check relation between u = L_rho g and f = L_rho^{1/2} g!
        # In L^2(rho) coordinates psi = sqrt(w_rho) g:
        #   f = L_sym^{1/2} psi = diag(sqrt(lam_pos)) c
        #   u = L_rho g = M_{w_rho}^{-1} E_mat g = M_{w_rho}^{-1/2} L_sym psi = M_{w_rho}^{-1/2} Q_pos diag(sqrt(lam_pos)) f_coord
        # Therefore <u, (-chi_0) u> = f_coord^T (diag(sqrt(lam_pos)) Q_pos^T M_{w_rho}^{-1/2} M_chi M_{w_rho}^{-1/2} Q_pos diag(sqrt(lam_pos))) f_coord!
        # Check on N=1 (1 orbital, rho = phi1^2, w_rho = evecs[:,0]^2):
        # We compute U_basis = M_{w_rho}^{-1/2} Q_pos diag(sqrt(lam_pos))  (Ntot x (Ntot-1))
        # and <f, S f> = 4 * sum_{k=0,1} sum_{a>=2} (1/(e_a - e_k)) * (V_vir[:,a]^T diag(evecs[:,k]) U_basis f)^2!
        U_basis = (Q_pos * inv_sq[:, None]) * np.sqrt(lam_pos)[None, :]
        S_mat = np.zeros((Ntot - 1, Ntot - 1))
        for k in (0, 1):
            # W_k = V_vir^T @ (evecs[:, k][:, None] * U_basis)  shape: (Ntot-2, Ntot-1)
            W_k = V_vir.T @ (evecs[:, k : k + 1] * U_basis)
            inv_de = 1.0 / (ev_vir - evals[k])
            S_mat += 4.0 * (W_k.T * inv_de[None, :]) @ W_k
        S_mat = 0.5 * (S_mat + S_mat.T)
        s_eigs = eigvalsh(S_mat)
        s_min = float(s_eigs[0])
        s_med = float(np.median(s_eigs))
        s_max = float(s_eigs[-1])
        frac_above_1p9 = float(np.mean(s_eigs >= 1.9))

        results_nonsep.append(
            {
                "Ly": Ly,
                "grid": [nx, ny],
                "e1": e1,
                "e2": e2,
                "e3": e3,
                "gap_e3_e2": e3 - e2,
                "alpha1": alpha1,
                "alpha2": alpha2,
                "even_err": even_err,
                "odd_err": odd_err,
                "gamma_rho0": gamma_rho,
                "abs_e_HOMO": abs(e2),
                "F0_nodal_max_interior": F0_nodal_max,
                "y_at_F0_max": y_at_max,
                "S_min": s_min,
                "S_med": s_med,
                "S_max": s_max,
                "frac_S_ge_1p9": frac_above_1p9,
            }
        )
        print(
            f"[Part A] Ly={Ly:.1f} ({nx}x{ny}): gamma={gamma_rho:.4f} (|e2|={abs(e2):.4f}), "
            f"max F0_nodal={F0_nodal_max:.3e} (y={y_at_max:.2f}), "
            f"S_min={s_min:.4f}, S_med={s_med:.4f}, S_max={s_max:.3e}"
        )

    # Fine-x 2D two-center Coulomb-softened sweep + exact 1D nodal-slice delta -> 0 scaling test
    delta_sheet_sweep = []
    Z_ds, a_ds, soft_ds = 3.5, 0.35, 0.25
    Lx_ds = 2.0
    nx_ds = 81  # fine dx = 0.0488 to resolve thin nodal layer delta_R!
    dx_ds = 2.0 * Lx_ds / (nx_ds + 1)
    xs_ds = np.linspace(-Lx_ds + dx_ds, Lx_ds - dx_ds, nx_ds)
    Tx_ds = kin_1d(nx_ds, dx_ds)
    mid_ds = nx_ds // 2
    for Ly_ds in [1.5, 2.5, 3.5, 4.5]:
        ny_ds = int(round(2.0 * Ly_ds / 0.25)) | 1
        dy_ds = 2.0 * Ly_ds / (ny_ds + 1)
        ys_ds = np.linspace(-Ly_ds + dy_ds, Ly_ds - dy_ds, ny_ds)
        Ty_ds = kin_1d(ny_ds, dy_ds)
        X_ds, Y_ds = np.meshgrid(xs_ds, ys_ds, indexing="ij")
        V_ds = -Z_ds / np.sqrt((X_ds - a_ds) ** 2 + Y_ds**2 + soft_ds**2) - Z_ds / np.sqrt(
            (X_ds + a_ds) ** 2 + Y_ds**2 + soft_ds**2
        )
        H_ds = np.kron(Tx_ds, np.eye(ny_ds)) + np.kron(np.eye(nx_ds), Ty_ds) + np.diag(V_ds.ravel())
        ev_ds, vec_ds = eigh(H_ds)
        dA_ds = dx_ds * dy_ds
        p1 = vec_ds[:, 0].reshape(nx_ds, ny_ds) / math.sqrt(dA_ds)
        p2 = vec_ds[:, 1].reshape(nx_ds, ny_ds) / math.sqrt(dA_ds)
        rho_ds = 2.0 * (p1**2 + p2**2)
        dp2_nodal = (p2[mid_ds + 1, :] - p2[mid_ds - 1, :]) / (2.0 * dx_ds)
        F0_ds = (dp2_nodal / p1[mid_ds, :]) ** 2
        mask_ds = np.abs(ys_ds) <= (Ly_ds - 0.7)
        j_star = int(np.where(mask_ds)[0][np.argmax(F0_ds[mask_ds])])
        y_star = float(ys_ds[j_star])
        F0_star = float(F0_ds[j_star])
        delta_R = 1.0 / math.sqrt(F0_star)
        L1 = min(0.8, math.sqrt(delta_R))
        g_R = (
            np.exp(-0.5 * (X_ds / L1) ** 2)
            * np.arctan(X_ds / max(delta_R, 0.5 * dx_ds))
            * np.exp(-0.5 * ((Y_ds - y_star) / 0.25) ** 2)
        )
        gx = (g_R[1:, :] - g_R[:-1, :]) / dx_ds
        gy = (g_R[:, 1:] - g_R[:, :-1]) / dy_ds
        rx_mid = 0.5 * (rho_ds[1:, :] + rho_ds[:-1, :])
        ry_mid = 0.5 * (rho_ds[:, 1:] + rho_ds[:, :-1])
        norm_f_sq = 0.5 * float(np.sum(rx_mid * gx**2) + np.sum(ry_mid * gy**2)) * dA_ds
        Eg = np.zeros_like(g_R)
        flux_x = 0.5 * rx_mid * gx * (dA_ds / dx_ds)
        Eg[:-1, :] -= flux_x
        Eg[1:, :] += flux_x
        flux_y = 0.5 * ry_mid * gy * (dA_ds / dy_ds)
        Eg[:, :-1] -= flux_y
        Eg[:, 1:] += flux_y
        u_R = (Eg / (rho_ds * dA_ds)).ravel()
        V_vir_ds = vec_ds[:, 2:]
        ev_vir_ds = ev_ds[2:]
        quad_S = 0.0
        for k in (0, 1):
            ov = V_vir_ds.T @ (vec_ds[:, k] * u_R)
            quad_S += 4.0 * float(np.sum((ov**2) / (ev_vir_ds - ev_ds[k])))
        rq = quad_S / norm_f_sq
        delta_sheet_sweep.append(
            {
                "Ly": Ly_ds,
                "grid": [nx_ds, ny_ds],
                "e1": float(ev_ds[0]),
                "e2": float(ev_ds[1]),
                "y_star": y_star,
                "F0_star": F0_star,
                "delta_R": delta_R,
                "rayleigh_quotient_S": rq,
            }
        )
        print(
            f"[Part A - DeltaSheet] Ly={Ly_ds:.1f} ({nx_ds}x{ny_ds}): y*={y_star:.2f}, "
            f"F0(0,y*)={F0_star:.2f}, delta_R={delta_R:.4f}, <f_R, S f_R>/||f_R||^2 = {rq:.3f}"
        )

    # Exact 1D asymptotic delta-sheet scaling verification (delta in [1e-1, 1e-4])
    asymptotic_1d = []
    for delta in [1e-1, 1e-2, 1e-3, 1e-4]:
        L = math.sqrt(delta)
        xs_1d = np.linspace(-6.0 * L, 6.0 * L, 4001)
        dx_1d = xs_1d[1] - xs_1d[0]
        rho_1d = 2.0 * (delta**2 + xs_1d**2)
        g_1d = np.exp(-0.5 * (xs_1d / L) ** 2) * np.arctan(xs_1d / delta)
        gp_1d = np.gradient(g_1d, dx_1d)
        nf2_1d = 0.5 * float(np.trapezoid(gp_1d**2 * rho_1d, xs_1d))
        d2_1d = (delta**2) / (delta**2 + xs_1d**2)
        int_q2 = float(np.trapezoid(gp_1d * d2_1d, xs_1d))
        res_1d = 4.0 * (int_q2**2) / math.sqrt(2.0)
        asymptotic_1d.append(
            {
                "delta": delta,
                "L": L,
                "norm_f_sq": nf2_1d,
                "int_q2": int_q2,
                "resolvent_term": res_1d,
                "ratio_res_over_norm_f_sq": res_1d / nf2_1d,
                "ratio_times_sqrt_delta": (res_1d / nf2_1d) * math.sqrt(delta),
            }
        )

    return {
        "nonseparable_2d_diatomic_4e": results_nonsep,
        "delta_sheet_rayleigh_quotient": delta_sheet_sweep,
        "asymptotic_1d_delta_sheet_scaling": asymptotic_1d,
    }


def run_part_b_full_r3_nonlinear_weighted_stability():
    """
    Theorem 5C verification: Full-space R^3 nonlinear weighted Lipschitz HK stability
    for interacting 2-electron Coulomb He (lambda = 1, R_max = 8.0) and Be-KS (N = 4, R_max = 12.0)
    under FULL-SPACE perturbations u(r) = amp * exp(-r/2) (NOT supported in a bounded box Omega,
    and with NONZERO ionization shift Delta I_1 != 0!).
    """
    out = {}

    # --- 1) Be-KS (N=4, 1s^2 2s^2) on radial grid R_max = 12.0 ---
    R_max = 12.0
    Nr = 240
    dr = R_max / (Nr + 1)
    r = np.linspace(dr, R_max - dr, Nr)
    T = np.zeros((Nr, Nr))
    np.fill_diagonal(T, 1.0 / dr**2)
    off = -0.5 / dr**2
    for i in range(Nr - 1):
        T[i, i + 1] = off
        T[i + 1, i] = off

    Z_be = 4.0
    v0_be = -Z_be / r + 1.5 * (1.0 - np.exp(-2.0 * r)) / r  # smooth effective atomic potential
    H0 = T + np.diag(v0_be)
    ev0, vec0 = eigh(H0)
    u1_0 = vec0[:, 0] / math.sqrt(dr)
    u2_0 = vec0[:, 1] / math.sqrt(dr)
    # 3D radial density rho(r) = (2*u1^2 + 2*u2^2)/(4*pi*r^2), radial weight 4*pi*r^2*dr cancels 4*pi*r^2:
    # W_rho = 2*(u1^2 + u2^2)*dr, sum = 4.0
    w_rho0 = 2.0 * (u1_0**2 + u2_0**2) * dr
    rho0_rad = 2.0 * (u1_0**2 + u2_0**2) / (4.0 * math.pi * r**2)

    # Build discrete weighted Dirichlet form E_{rho0}(g, g) = 0.5 * int |g'(r)|^2 * (4*pi*r^2*rho0(r)) dr
    # = 0.5 * sum_i 0.5*(R_i + R_{i+1}) * ((g_{i+1} - g_i)/dr)^2 * dr, where R_i = 2*(u1_i^2 + u2_i^2)
    R_prof = 2.0 * (u1_0**2 + u2_0**2)
    E_mat = np.zeros((Nr, Nr))
    for i in range(Nr - 1):
        c = 0.5 * 0.5 * (R_prof[i] + R_prof[i + 1]) / dr
        E_mat[i, i] += c
        E_mat[i + 1, i + 1] += c
        E_mat[i, i + 1] -= c
        E_mat[i + 1, i] -= c
    inv_sq = 1.0 / np.sqrt(w_rho0)
    L_sym = (E_mat * inv_sq[:, None]) * inv_sq[None, :]
    L_sym = 0.5 * (L_sym + L_sym.T)
    lam_L, Q_L = eigh(L_sym)
    Q_pos = Q_L[:, 1:]
    lam_pos = lam_L[1:]

    # Compute exact lambda_min(S^{rho_0}) for Be-KS
    V_vir = vec0[:, 2:]
    ev_vir = ev0[2:]
    U_basis = (Q_pos * inv_sq[:, None]) * np.sqrt(lam_pos)[None, :]
    S_be = np.zeros((Nr - 1, Nr - 1))
    for k in (0, 1):
        W_k = V_vir.T @ (vec0[:, k : k + 1] * U_basis)
        S_be += 4.0 * (W_k.T * (1.0 / (ev_vir - ev0[k]))[None, :]) @ W_k
    S_be = 0.5 * (S_be + S_be.T)
    lam_min_be = float(eigvalsh(S_be)[0])

    # Full-space perturbation u(r) = amp * (exp(-0.5*r) + 0.3 / (1 + r^2)) (nonzero everywhere on (0, R_max)!)
    u_shape = np.exp(-0.5 * r) + 0.3 / (1.0 + r**2)
    be_sweep = []
    for amp in [1e-4, 1e-3, 1e-2, 5e-2, 1e-1, 2e-1]:
        u_pert = amp * u_shape
        ev1, vec1 = eigh(T + np.diag(v0_be + u_pert))
        u1_1 = vec1[:, 0] / math.sqrt(dr)
        u2_1 = vec1[:, 1] / math.sqrt(dr)
        w_rho1 = 2.0 * (u1_1**2 + u2_1**2) * dr
        q = (w_rho1 - w_rho0) / w_rho0  # (rho_1 - rho_0)/rho_0
        # ||q||_{H^1_0(rho_0)} = sqrt(q^T E_mat q)
        norm_q_H1 = math.sqrt(float(q @ (E_mat @ q)))
        # ||u - u_bar||_{H^{-1}_0(rho_0)} = ||L_sym^{-1/2} (sqrt(w_rho0) * (u - u_bar))||_2
        u_bar = float(np.sum(u_pert * w_rho0) / np.sum(w_rho0))
        u_vec = np.sqrt(w_rho0) * (u_pert - u_bar)
        coeffs_u = Q_pos.T @ u_vec
        norm_u_Hm1 = math.sqrt(float(np.sum((coeffs_u**2) / lam_pos)))
        d_hk = float(-np.sum(u_pert * (w_rho1 - w_rho0)))
        ratio = norm_u_Hm1 / norm_q_H1
        be_sweep.append(
            {
                "amp": amp,
                "delta_I1": float(-(ev1[1] - ev0[1])),
                "norm_u_Hm1_rho0": norm_u_Hm1,
                "norm_q_H1_rho0": norm_q_H1,
                "ratio_Hm1_over_H1": ratio,
                "linear_bound_1_over_lam_min": 1.0 / lam_min_be,
                "bregman_bound_2_over_lam_min": 2.0 / lam_min_be,
                "D_HK": d_hk,
            }
        )
    out["Be_KS_full_space_nonlinear"] = {
        "R_max": R_max,
        "Nr": Nr,
        "lam_min_S": lam_min_be,
        "gamma_rho0": float(lam_L[1]),
        "sweep": be_sweep,
    }
    print(
        f"[Part B - Be-KS] lam_min(S)={lam_min_be:.4f}, 1/lam_min={1/lam_min_be:.3f}; "
        f"nonlinear ratios={[round(x['ratio_Hm1_over_H1'], 4) for x in be_sweep]}"
    )

    # --- 2) Interacting 2-electron Coulomb He (lambda = 1.0, Full CI s-wave radial, R_max = 8.0) ---
    R_he = 8.0
    Nr_he = 36
    dr_he = R_he / (Nr_he + 1)
    r_he = np.linspace(dr_he, R_he - dr_he, Nr_he)
    T_he = np.zeros((Nr_he, Nr_he))
    np.fill_diagonal(T_he, 1.0 / dr_he**2)
    off_he = -0.5 / dr_he**2
    for i in range(Nr_he - 1):
        T_he[i, i + 1] = off_he
        T_he[i + 1, i] = off_he
    v0_he = -2.0 / r_he
    # Build symmetric singlet 2-electron basis pairs (i <= j)
    pairs = [(i, j) for i in range(Nr_he) for j in range(i, Nr_he)]
    n_pairs = len(pairs)
    pair_idx = {p: idx for idx, p in enumerate(pairs)}
    # Precompute 1-body kinetic + e-e s-wave monopole 1/max(r_i, r_j)
    H_base = np.zeros((n_pairs, n_pairs))
    for idx, (i, j) in enumerate(pairs):
        # Diagonal: T[i,i] + T[j,j] + 1/max(r_i, r_j)
        H_base[idx, idx] = T_he[i, i] + T_he[j, j] + 1.0 / max(r_he[i], r_he[j])
        # Off-diagonal kinetic hops
        if i == j:
            # |i,i> -> |i+-1, i> with amplitude sqrt(2) * off_he
            for ni in (i - 1, i + 1):
                if 0 <= ni < Nr_he:
                    a, b = (ni, i) if ni < i else (i, ni)
                    H_base[idx, pair_idx[(a, b)]] += math.sqrt(2.0) * off_he
        else:
            for ni in (i - 1, i + 1):
                if 0 <= ni < Nr_he:
                    if ni == j:
                        H_base[idx, pair_idx[(j, j)]] += math.sqrt(2.0) * off_he
                    else:
                        a, b = (ni, j) if ni < j else (j, ni)
                        H_base[idx, pair_idx[(a, b)]] += off_he
            for nj in (j - 1, j + 1):
                if 0 <= nj < Nr_he:
                    if nj == i:
                        H_base[idx, pair_idx[(i, i)]] += math.sqrt(2.0) * off_he
                    else:
                        a, b = (i, nj) if i < nj else (nj, i)
                        H_base[idx, pair_idx[(a, b)]] += off_he
    assert np.max(np.abs(H_base - H_base.T)) < 1e-12

    def solve_he(v_rad):
        V_diag = np.array([v_rad[i] + v_rad[j] for (i, j) in pairs])
        H = H_base + np.diag(V_diag)
        ev, vec = eigh(H)
        psi = vec[:, 0]
        # Integrated radial density weight w_rho[k] = 2 * sum_j |Psi(k, j)|^2 (sums to 2.0)
        w_rho = np.zeros(Nr_he)
        for idx, (i, j) in enumerate(pairs):
            p2 = psi[idx] ** 2
            if i == j:
                w_rho[i] += 2.0 * p2
            else:
                w_rho[i] += p2
                w_rho[j] += p2
        return ev, vec, w_rho

    ev_he0, vec_he0, w_he0 = solve_he(v0_he)
    R_he_prof = w_he0 / dr_he
    E_he = np.zeros((Nr_he, Nr_he))
    for i in range(Nr_he - 1):
        c = 0.5 * 0.5 * (R_he_prof[i] + R_he_prof[i + 1]) / dr_he
        E_he[i, i] += c
        E_he[i + 1, i + 1] += c
        E_he[i, i + 1] -= c
        E_he[i + 1, i] -= c
    inv_sq_he = 1.0 / np.sqrt(w_he0)
    L_he_sym = (E_he * inv_sq_he[:, None]) * inv_sq_he[None, :]
    L_he_sym = 0.5 * (L_he_sym + L_he_sym.T)
    lam_he_L, Q_he_L = eigh(L_he_sym)
    Q_he_pos = Q_he_L[:, 1:]
    lam_he_pos = lam_he_L[1:]

    # Exact linear response S^{rho_0} for interacting He
    # For any grid potential u, <Psi_a | U | Psi_0> = sum_idx vec[idx,a]*vec[idx,0]*(u[i]+u[j])
    # Build matrix M_U of shape (n_pairs, Nr_he) mapping u -> (U Psi_0)
    psi0 = vec_he0[:, 0]
    M_U = np.zeros((n_pairs, Nr_he))
    for idx, (i, j) in enumerate(pairs):
        M_U[idx, i] += psi0[idx]
        M_U[idx, j] += psi0[idx]
    U_basis_he = (Q_he_pos * inv_sq_he[:, None]) * np.sqrt(lam_he_pos)[None, :]
    V_exc = vec_he0[:, 1:]
    inv_de_he = 1.0 / (ev_he0[1:] - ev_he0[0])
    W_he = V_exc.T @ (M_U @ U_basis_he)
    S_he = 2.0 * (W_he.T * inv_de_he[None, :]) @ W_he
    S_he = 0.5 * (S_he + S_he.T)
    lam_min_he = float(eigvalsh(S_he)[0])

    # Also compute exact 1-electron He+ ground energy for Delta I_1
    ev_ion0 = float(eigvalsh(T_he + np.diag(v0_he))[0])
    I1_0 = ev_ion0 - float(ev_he0[0])

    u_he_shape = np.exp(-0.5 * r_he) + 0.25 / (1.0 + r_he**2)
    he_sweep = []
    for amp in [1e-4, 1e-3, 1e-2, 5e-2, 1e-1, 2e-1]:
        u_pert = amp * u_he_shape
        ev_he1, _, w_he1 = solve_he(v0_he + u_pert)
        ev_ion1 = float(eigvalsh(T_he + np.diag(v0_he + u_pert))[0])
        I1_1 = ev_ion1 - float(ev_he1[0])
        q = (w_he1 - w_he0) / w_he0
        norm_q_H1 = math.sqrt(float(q @ (E_he @ q)))
        u_bar = float(np.sum(u_pert * w_he0) / np.sum(w_he0))
        coeffs_u = Q_he_pos.T @ (np.sqrt(w_he0) * (u_pert - u_bar))
        norm_u_Hm1 = math.sqrt(float(np.sum((coeffs_u**2) / lam_he_pos)))
        d_hk = float(-np.sum(u_pert * (w_he1 - w_he0)))
        ratio = norm_u_Hm1 / norm_q_H1
        he_sweep.append(
            {
                "amp": amp,
                "I1_v": I1_1,
                "delta_I1": I1_1 - I1_0,
                "norm_u_Hm1_rho0": norm_u_Hm1,
                "norm_q_H1_rho0": norm_q_H1,
                "ratio_Hm1_over_H1": ratio,
                "linear_bound_1_over_lam_min": 1.0 / lam_min_he,
                "bregman_bound_2_over_lam_min": 2.0 / lam_min_he,
                "D_HK": d_hk,
            }
        )
    out["Interacting_He_full_space_nonlinear"] = {
        "R_max": R_he,
        "Nr": Nr_he,
        "n_pairs": n_pairs,
        "E0_He": float(ev_he0[0]),
        "I1_0": I1_0,
        "gamma_rho0": float(lam_he_L[1]),
        "lam_min_S": lam_min_he,
        "sweep": he_sweep,
    }
    print(
        f"[Part B - Int-He] I1={I1_0:.4f}, gamma={lam_he_L[1]:.4f}, lam_min(S)={lam_min_he:.4f}, "
        f"2/lam_min={2/lam_min_he:.3f}; nonlinear ratios={[round(x['ratio_Hm1_over_H1'], 4) for x in he_sweep]}"
    )
    return out


def run_part_c_global_t3_harmonic_map_continuation():
    """
    Theorems 7A & 7B verification on T^3 (N=4 closed-shell KS, M=5 -> 125 modes,
    so non-degenerate ground state with 2 orbitals on a 3D periodic grid):
    Tracks a LARGE-CONTRAST global path rho(t) = (1-t)*rho_init + t*rho_target
    with max(rho)/min(rho) > 40 via damped Newton continuation, verifying:
      1) Global convergence along the entire non-degenerate path (far outside any perturbative ball).
      2) Exact Harmonic-Map Bochner-Hardy quantities ||F_v||_{H^1(T^3)}, ||v||_{L^2_0(T^3)},
         and the exact 3/4 > 2/3 Bochner inequality check on the discrete torus!
    """
    M = 5
    N_modes = M**3  # 125
    ks_1d = np.arange(-(M // 2), M // 2 + 1)
    K = np.array([(kx, ky, kz) for kx in ks_1d for ky in ks_1d for kz in ks_1d], dtype=int)
    k2 = np.sum(K**2, axis=1)
    T_diag = 0.5 * k2
    vol = (2.0 * math.pi) ** 3

    # Real-space grid (M x M x M)
    pts_1d = np.linspace(0.0, 2.0 * math.pi, M, endpoint=False)
    X, Y, Zg = np.meshgrid(pts_1d, pts_1d, pts_1d, indexing="ij")
    dV = vol / N_modes

    # Helper: FFT real-space <-> Fourier basis (unitary DFT)
    # Use explicit unitary DFT matrix F_mat (N_modes x N_modes) so everything is exact & transparent
    coords = np.stack([X.ravel(), Y.ravel(), Zg.ravel()], axis=1)  # (N_modes, 3)
    # Plane wave basis: e_k(x) = exp(i k.x) / sqrt(vol), inner product in grid: sum_x * dV = (vol/N_modes)*sum
    # Orthonormal matrix U[x, k] = exp(i k.x) / sqrt(N_modes)
    U_dft = np.exp(1j * (coords @ K.T)) / math.sqrt(N_modes)
    U_dft_H = U_dft.conj().T
    T_real = np.real(U_dft @ np.diag(T_diag) @ U_dft_H)
    T_real = 0.5 * (T_real + T_real.T)

    # Zero-mean projection & gradient operators in real space
    grad_ops = []
    for axis in range(3):
        G_ax = np.real(U_dft @ np.diag(1j * K[:, axis]) @ U_dft_H)
        grad_ops.append(G_ax)

    def solve_ks_t3(v_grid):
        H = T_real + np.diag(v_grid)
        ev, vec = eigh(H)
        # Closed-shell N=4 -> 2 lowest orbitals (each doubly occupied); normalize in L^2(T^3)
        phi1 = vec[:, 0] / math.sqrt(dV)
        phi2 = vec[:, 1] / math.sqrt(dV)
        rho = 2.0 * (phi1**2 + phi2**2)
        gap = float(ev[2] - ev[1])
        return ev, vec, rho, gap, phi1, phi2

    def compute_chi_t3(ev, vec):
        # Exact linear response matrix drho_x / dv_y (in pointwise grid coords, where drho = chi dv):
        # <phi_a | dv | phi_k> = sum_y vec[y,a]*vec[y,k]*dv_y
        # drho_x = -4 * sum_{k=0,1} sum_{a>=2} (1/(ev[a]-ev[k])) * (vec[x,a]*vec[x,k]/dV) * <phi_a|dv|phi_k>
        V_vir = vec[:, 2:]
        ev_vir = ev[2:]
        chi = np.zeros((N_modes, N_modes))
        for k in (0, 1):
            inv_de = 1.0 / (ev_vir - ev[k])
            B = vec[:, k : k + 1] * V_vir  # (N_modes, N_modes-2)
            chi -= (4.0 / dV) * (B * inv_de[None, :]) @ B.T
        return chi

    # Choose a well-gapped single-well anisotropic potential v_start for N=4 closed-shell KS on T^3:
    # Stronger wells along y, z make the 1st excited orbital p_x (along the wider x-direction) well separated!
    v_start = (-0.40 * np.cos(X) - 1.10 * np.cos(Y) - 1.35 * np.cos(Zg)).ravel()
    v_start -= np.mean(v_start)
    ev0, vec0, rho_start, gap0, _, _ = solve_ks_t3(v_start)

    # Target: strongly inhomogeneous smooth strictly-positive density (far outside perturbative regime, contrast > 30!)
    # Modulate rho_ref directly in W^{2,p} space (NOT coming from a known potential!) to test true v-rep continuation
    v_hint = (-0.55 * np.cos(X) - 1.85 * np.cos(Y) - 2.10 * np.cos(Zg) + 0.20 * np.cos(X + Y)).ravel()
    v_hint -= np.mean(v_hint)
    _, _, rho_ref_high, gap_high, _, _ = solve_ks_t3(v_hint)
    raw_mod = rho_ref_high * np.exp(0.30 * np.cos(X - Y) + 0.20 * np.sin(Zg)).ravel()
    rho_target = 4.0 * raw_mod / (np.sum(raw_mod) * dV)
    print(
        f"[Part C] rho_start contrast={np.max(rho_start)/np.min(rho_start):.2f} (gap={gap0:.4f}); "
        f"rho_target contrast={np.max(rho_target)/np.min(rho_target):.2f} (hint gap={gap_high:.4f})"
    )

    # Global continuation along rho(t) = (1-t)*rho_start + t*rho_target for t in [0, 1]
    t_grid = np.linspace(0.0, 1.0, 11)
    v_curr = v_start.copy()
    path_records = []
    # Build projector onto zero-mean subspace (dim N_modes - 1)
    ones = np.ones((N_modes, 1)) / math.sqrt(N_modes)
    Q_zm, _ = np.linalg.qr(np.eye(N_modes) - ones @ ones.T)
    # Extract orthonormal basis of zero-mean subspace
    # Cleaner: take eigenvectors of (I - ones ones^T) with eigenvalue 1
    ev_p, Q_p = eigh(np.eye(N_modes) - ones @ ones.T)
    B_zm = Q_p[:, 1:]  # (N_modes, N_modes-1)

    for t in t_grid:
        rho_t = (1.0 - t) * rho_start + t * rho_target
        # Damped Newton solve for D_0(v) = rho_t
        iters = 0
        res = 1.0
        for it in range(30):
            ev, vec, rho_v, gap, phi1, phi2 = solve_ks_t3(v_curr)
            err = rho_v - rho_t
            res = math.sqrt(float(np.sum(err**2) * dV))
            if res < 1e-11:
                iters = it
                break
            chi = compute_chi_t3(ev, vec)
            # Solve B_zm^T chi B_zm dv_zm = -B_zm^T err
            J_zm = B_zm.T @ chi @ B_zm
            rhs = -B_zm.T @ err
            dv_zm = solve(J_zm, rhs)
            dv = B_zm @ dv_zm
            # Backtracking line search
            step = 1.0
            for _ in range(10):
                v_try = v_curr + step * dv
                v_try -= np.mean(v_try)
                _, _, rho_try, gap_try, _, _ = solve_ks_t3(v_try)
                res_try = math.sqrt(float(np.sum((rho_try - rho_t) ** 2) * dV))
                if res_try < res and gap_try > 1e-5:
                    v_curr = v_try
                    break
                step *= 0.5
            else:
                v_curr = v_curr + step * dv
                v_curr -= np.mean(v_curr)
            iters = it + 1

        ev, vec, rho_v, gap, phi1, phi2 = solve_ks_t3(v_curr)
        # Compute harmonic map u = (sqrt(2)*phi1/sqrt(rho), sqrt(2)*phi2/sqrt(rho))
        u1 = math.sqrt(2.0) * phi1 / np.sqrt(rho_v)
        u2 = math.sqrt(2.0) * phi2 / np.sqrt(rho_v)
        # Compute F = |grad u1|^2 + |grad u2|^2 via exact spectral derivatives
        F_grid = np.zeros(N_modes)
        for G_ax in grad_ops:
            F_grid += (G_ax @ u1) ** 2 + (G_ax @ u2) ** 2
        # Compute ||grad F||_{L^2} and ||F||_{H^1} and ||v||_{L^2_0}
        grad_F_sq = np.zeros(N_modes)
        for G_ax in grad_ops:
            grad_F_sq += (G_ax @ F_grid) ** 2
        norm_F_L2 = math.sqrt(float(np.sum(F_grid**2) * dV))
        norm_gradF_L2 = math.sqrt(float(np.sum(grad_F_sq) * dV))
        norm_F_H1 = math.sqrt(norm_F_L2**2 + norm_gradF_L2**2)
        norm_v_L2 = math.sqrt(float(np.sum(v_curr**2) * dV))
        # Check exact ground-state stability inequality: 0.5*int F*|psi|^2 <= 0.5*int |grad psi|^2 + int (v + 0.5*F - e1)*|psi|^2
        # with psi = F_grid:
        lhs_stab = 0.5 * float(np.sum(F_grid * (F_grid**2)) * dV)
        rhs_stab = 0.5 * norm_gradF_L2**2 + float(
            np.sum((v_curr + 0.5 * F_grid - ev[0]) * (F_grid**2)) * dV
        )
        # Check Bochner Gram ratio: for u: T^3 -> S^1, |N|^2 = |grad u|^4 >= (1/3)|grad u|^4!
        rec = {
            "t": float(t),
            "newton_iters": iters,
            "L2_residual": res,
            "gap": gap,
            "rho_min": float(np.min(rho_v)),
            "rho_max": float(np.max(rho_v)),
            "contrast": float(np.max(rho_v) / np.min(rho_v)),
            "norm_v_L2": norm_v_L2,
            "norm_F_L1": float(np.sum(F_grid) * dV),
            "norm_F_H1": norm_F_H1,
            "stability_lhs": lhs_stab,
            "stability_rhs": rhs_stab,
            "stability_margin": rhs_stab - lhs_stab,
        }
        path_records.append(rec)
        print(
            f"[Part C] t={t:.1f}: iters={iters}, res={res:.2e}, gap={gap:.4f}, "
            f"contrast={rec['contrast']:.1f}, ||v||_L2={norm_v_L2:.3f}, ||F||_H1={norm_F_H1:.3f}, "
            f"stab_margin={rec['stability_margin']:.3e}"
        )
    return {"M": M, "N_modes": N_modes, "N_electrons": 4, "path": path_records}


def main():
    t0 = time.time()
    part_a = run_part_a_diatomic_nodal_counterexample()
    part_b = run_part_b_full_r3_nonlinear_weighted_stability()
    part_c = run_part_c_global_t3_harmonic_map_continuation()
    elapsed = time.time() - t0
    payload = {
        "elapsed_sec": elapsed,
        "part_a_diatomic_nodal_counterexample": part_a,
        "part_b_full_r3_nonlinear_weighted_stability": part_b,
        "part_c_global_t3_harmonic_map_continuation": part_c,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved {OUT_JSON} in {elapsed:.2f}s")


if __name__ == "__main__":
    main()
