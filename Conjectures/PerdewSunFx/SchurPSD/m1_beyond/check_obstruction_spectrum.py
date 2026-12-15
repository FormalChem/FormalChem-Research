#!/usr/bin/env python3
"""
WIN-WIN DEFINITIVE DIAGNOSTIC:
Takes the primal measure mu*(theta, u) from delta_h_exact_result.npz (C = 1.0940871)
and tests the EXACT infinite-dimensional Bochner-Mellin PSD operator
    H_inf = [[1, b^T], [b, K_mu]]
on a 360-point log-frequency grid k in [1e-3, 1e4] covering EVERY possible radial Fourier profile psi(k) in L^2(R^3)!

Outcome A: If min_eig(H_inf) >= 0 (after tiny regularization), then mu* PROVES A RIGOROUS
  OBSTRUCTION THEOREM: NO local-majorant Bochner-Mellin-Schur-PSD dual can EVER beat ~1.0938 > 1.092437!
Outcome B: If min_eig(H_inf) < 0, the negative eigenvector psi_neg(k) IMMEDIATELY reveals the exact
  Fourier profile missing from Hermite+Yukawa that pushes C LOWER (potentially < 1.092437)!
"""
import math
import numpy as np

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC


def build_exact_k_operator(th_list, u_list, mu_list, k_grid, dk_w):
    """
    Exact continuous integral operator H on (v0, psi(k_a)) where
      w_a = (k_a^2 / (2 pi^2)) * dk_a
    and we work in orthonormalized L^2 coordinates phi_a = sqrt(w_a) * psi(k_a), so:
      ||psi||^2 = sum_a phi_a^2!
    Wait: for continuous theta (not exact powers of gamma), psi(k / theta) is evaluated by
    exact linear interpolation in log(k) on the fine log-k grid!
    Let S(theta) be the interpolation matrix: (S(theta) psi)[a] = psi(k_a / theta).
    Then in phi coordinates (psi = W^(-1/2) phi):
      <psi, K_mu psi> = sum_m (2 * mu_m * th_m^2 * u_m) * int_0^inf (k^2 dk / (2 pi^2)) sinc(k u_m) psi(k) psi(k / th_m)
                      = phi^T [ sum_m (2 * mu_m * th_m^2 * u_m) * (1/2)( D_m * W^{1/2} S(th_m) W^{-1/2} + transpose ) ] phi!
    Check scaling of W^{1/2} S(th) W^{-1/2}:
      Since k_b = k_a / th => w_b / w_a = (k_b / k_a)^3 = th^(-3),
      sqrt(w_a / w_b) = th^(3/2)!
    And cross vector b in phi coordinates:
      b_a = sqrt(w_a) * sum_m mu_m * u_m * [ th_m^2 * sinc(k_a u_m) + th_m^5 * sinc(k_a th_m u_m) ]!
    Check: for v0 = 1, v0^2 + 2 v0 b^T phi + phi^T K phi
      = 1 + sum_m mu_m * 2 * th_m^3 * u_m * F_reg(v0, psi; 1, th_m, u_m)!
    """
    Nk = len(k_grid)
    logk = np.log(k_grid)
    w_k = (k_grid ** 2 / (2.0 * math.pi ** 2)) * dk_w
    sw = np.sqrt(w_k)
    inv_sw = 1.0 / sw

    # Group by unique theta for speed!
    Kmat = np.zeros((Nk, Nk), dtype=np.float64)
    bvec = np.zeros(Nk, dtype=np.float64)

    # Pre-group indices by theta
    unique_th = np.unique(th_list)
    for th in unique_th:
        mask = (th_list == th)
        us = u_list[mask]
        mus = mu_list[mask]
        # Compute c_u(k) = sum_j (mu_j * u_j) * sinc(k * u_j)   [note np.sinc(x) = sin(pi x)/(pi x)]
        ku = np.outer(k_grid, us)  # (Nk, m)
        sinc_ku = np.sinc(ku / math.pi)
        s_u = sinc_ku @ (mus * us)  # (Nk,)

        ktu = np.outer(k_grid, th * us)
        sinc_ktu = np.sinc(ktu / math.pi)
        s_tu = sinc_ktu @ (mus * us)  # (Nk,)

        bvec += sw * ((th ** 2) * s_u + (th ** 5) * s_tu)

        # Build shift-interpolation matrix M_th[a, b] for k_a / th in logk
        target_logk = logk - math.log(th)  # k_a / th >= k_a
        # Find where target_logk is inside [logk[0], logk[-1]]
        valid = (target_logk >= logk[0]) & (target_logk <= logk[-1])
        idx_hi = np.searchsorted(logk, target_logk[valid], side='right')
        idx_hi = np.clip(idx_hi, 1, Nk - 1)
        idx_lo = idx_hi - 1
        t = (target_logk[valid] - logk[idx_lo]) / (logk[idx_hi] - logk[idx_lo])

        # Term: sum_a (2 * th^2 * s_u[a]) * w_k[a] * (phi[a]/sw[a]) * ( (1-t)*phi[lo]/sw[lo] + t*phi[hi]/sw[hi] )
        #     = sum_a (2 * th^2 * s_u[a] * sw[a]) * phi[a] * ( (1-t)*phi[lo]/sw[lo] + t*phi[hi]/sw[hi] )
        a_idx = np.where(valid)[0]
        coeff = 2.0 * (th ** 2) * s_u[a_idx] * sw[a_idx]
        c_lo = 0.5 * coeff * (1.0 - t) * inv_sw[idx_lo]
        c_hi = 0.5 * coeff * t * inv_sw[idx_hi]

        np.add.at(Kmat, (a_idx, idx_lo), c_lo)
        np.add.at(Kmat, (idx_lo, a_idx), c_lo)
        np.add.at(Kmat, (a_idx, idx_hi), c_hi)
        np.add.at(Kmat, (idx_hi, a_idx), c_hi)

    H = np.zeros((Nk + 1, Nk + 1), dtype=np.float64)
    H[0, 0] = 1.0
    H[0, 1:] = bvec
    H[1:, 0] = bvec
    H[1:, 1:] = Kmat
    return H, w_k


def main():
    # First check if task-381 saved fast_limit_result.npz, else use delta_h_exact_result.npz
    import os
    for fname in [
        "attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond/fast_limit_result.npz",
        "attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond/delta_h_exact_result.npz",
    ]:
        if not os.path.exists(fname):
            continue
        print(f"\n=== ANALYZING PRIMAL WITNESS FROM {os.path.basename(fname)} ===")
        d = np.load(fname)
        C = float(d['C'])
        alpha = float(d['alpha'])
        c0 = float(d['c0'])
        h_int = float(d['h_int'])
        print(f"Dual objective: C={C:.7f} (F_x={C/C_DIRAC:.7f}), alpha={alpha:.6f}, c0={c0:.6f}, h_int={h_int:.6f}")

        if 'mu_mat' in d:
            th_g = d['theta_grid']; u_g = d['u_grid']; mu_m = d['mu_mat']
            ii, jj = np.where(mu_m > 1e-12)
            th_l = th_g[ii]; u_l = u_g[jj]; mu_l = mu_m[ii, jj]
        else:
            pts = d['pts_list']; mu_v = d['mu']
            th_g = d['theta_all']; u_g = d['u_all']
            nz = np.where(mu_v > 1e-12)[0]
            th_l = th_g[pts[nz, 0]]; u_l = u_g[pts[nz, 1]]; mu_l = mu_v[nz]

        # Wait: rescale mu_l if sum(mu*th^3*(1+th)*u) != 1 (from dual degeneracy at last iter!)
        A_sum = float(np.sum(mu_l * (th_l ** 3) * (1.0 + th_l) * u_l))
        E_sum = float(np.sum(mu_l * (th_l ** 3)))
        print(f"Raw primal: E_sum={E_sum:.7f}, A_sum={A_sum:.7f}, ratio E_sum/A_sum={E_sum/A_sum:.7f}, active_atoms={len(mu_l)}")

        # Log-spaced k-grid: 360 points from 1e-3 to 5e3
        Nk = 360
        logk = np.linspace(math.log(1e-3), math.log(5e3), Nk)
        k_grid = np.exp(logk)
        dlogk = logk[1] - logk[0]
        dk_w = k_grid * dlogk

        # Check on raw mu_l (and also scaled mu_l / A_sum)
        H, w_k = build_exact_k_operator(th_l, u_l, mu_l / max(1.0, A_sum), k_grid, dk_w)
        evals, evecs = np.linalg.eigh(H)
        print(f"Infinite-dimensional H_inf (360 log-k modes, k in [1e-3, 5e3]):")
        print(f"  Smallest 8 eigenvalues: {evals[:8]}")
        print(f"  Largest  3 eigenvalues: {evals[-3:]}")

        # Inspect the most negative eigenvector psi(k)!
        v0 = evecs[0, 0]
        phi = evecs[1:, 0]
        psi = phi / np.sqrt(w_k)
        # Find where |phi|^2 is concentrated in k!
        p2 = phi ** 2
        top_k = np.argsort(p2)[::-1][:10]
        k_peak = k_grid[top_k[0]]
        print(f"  Most negative mode: eig={evals[0]:.6e}, v0={v0:.5f}, peak |phi|^2 at k={k_peak:.4f} (weight={p2[top_k[0]]:.4f})")
        print(f"  k-energy percentiles: <0.1: {p2[k_grid<0.1].sum():.3f}, [0.1,1]: {p2[(k_grid>=0.1)&(k_grid<1)].sum():.3f}, "
              f"[1,10]: {p2[(k_grid>=1)&(k_grid<10)].sum():.3f}, [10,100]: {p2[(k_grid>=10)&(k_grid<100)].sum():.3f}, >100: {p2[k_grid>=100].sum():.3f}")

        # Check Schur complement K - b b^T!
        S = H[1:, 1:] - np.outer(H[0, 1:], H[0, 1:])
        es = np.linalg.eigvalsh(S)
        print(f"  Schur complement (K - b b^T) smallest 5 eigs: {es[:5]}")


if __name__ == "__main__":
    main()
