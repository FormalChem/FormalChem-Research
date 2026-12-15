"""Diagnose the remaining 3D-vs-(P1+P2) gap and test optimizing Barta K_ij!"""
import json
import math
import time
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

import sys
sys.path.insert(0, str(Path(__file__).parent))
import diag_p2 as dp

PROBE1 = dp.PROBE1


def inspect_case(name, r_list):
    r = np.array(r_list, dtype=float)
    K_p1 = dp.probe1_K(r)
    rb = dp.radial_base(r, sharp=False)
    v3d, u3d, t3d = dp.true_3d_min(r, K_p1)
    b_p12, A, B, _, s = dp.dual_psd_bound(r, K_p1, use_p2=True, use_p3=False)
    # Also test dual_psd_bound with s FIXED to t3d
    b_p12_fixs, _, _, _, _ = dp.dual_psd_bound(r, K_p1, use_p2=True, use_p3=False, s_lin=t3d)

    # Now try OPTIMIZING K_ij (symmetric, zero diag) to maximize P1+P2!
    # Also test simpler K_ij = 0 on cross pairs, or scaled K_p1!
    best_scale_val = rb + b_p12
    best_scale = 1.0
    for sc in (0.0, 0.3, 0.5, 0.7, 0.85, 1.0, 1.15, 1.3, 1.5, 1.8):
        val, _, _, _, _ = dp.dual_psd_bound(r, sc * K_p1, use_p2=True, use_p3=False)
        if rb + val > best_scale_val:
            best_scale_val = rb + val
            best_scale = sc

    # Try optimizing K_ij jointly with (U, V, s) using softmin!
    a, b = r[dp.II], r[dp.JJ]
    A_r = a * a + b * b
    numer = A_r + dp.BETA
    p2_r = 2.0 * a * b
    c = 0.5 * dp.THETA * (1.0 + dp.BETA / (r * r))
    M_grid = 101
    t_grid = -np.cos(np.linspace(0, math.pi, M_grid))
    t2_grid = 3.0 * t_grid * t_grid - 1.0
    d_grid = np.sqrt(np.maximum(1e-24, A_r[:, None] - p2_r[:, None] * t_grid[None, :]))
    f_grid = numer[:, None] / d_grid

    def joint_obj(x, tau):
        U = x[:25].reshape(5, 5)
        V = x[25:50].reshape(5, 5)
        s_vec = x[50:55]
        k_vec = x[55:65]
        K = np.zeros((5, 5))
        K[dp.II, dp.JJ] = K[dp.JJ, dp.II] = k_vec
        A_mat = U.T @ U
        B_mat = V.T @ V

        # Exact Barta terms
        const = -float(np.sum(c[:, None] * (K * K))) - float(c @ (s_vec * s_vec)) - np.trace(A_mat) - np.trace(B_mat)
        # gamma_{ij} = -2*(c_i*(1-s_i) + c_j*(1-s_j))*K_{ij} - 2 * sum_{m!=i,j} c_m K_{mi} K_{mj}
        # Note (K.T @ diag(c) @ K)_{ij} = sum_m c_m K_{mi} K_{mj} = sum_{m!=i,j} c_m K_{mi} K_{mj} (since K_ii = 0!)
        KcK = K.T @ (c[:, None] * K)
        cs = c * (1.0 - s_vec)
        gamma = -2.0 * (cs[dp.II] + cs[dp.JJ]) * k_vec - 2.0 * KcK[dp.II, dp.JJ]

        lin = gamma - 2.0 * A_mat[dp.II, dp.JJ]
        phi = f_grid + lin[:, None] * t_grid[None, :] - B_mat[dp.II, dp.JJ][:, None] * t2_grid[None, :]

        m = np.min(phi, axis=1, keepdims=True)
        ex = np.exp(-tau * (phi - m))
        Z_ex = np.sum(ex, axis=1, keepdims=True)
        softmin = m[:, 0] - np.log(Z_ex[:, 0]) / tau
        val = const + float(np.sum(softmin))

        p = ex / Z_ex
        et = p @ t_grid
        et2 = p @ t2_grid

        G_A = -np.eye(5)
        G_A[dp.II, dp.JJ] = G_A[dp.JJ, dp.II] = -et
        grad_U = 2.0 * U @ G_A

        G_B = -np.eye(5)
        G_B[dp.II, dp.JJ] = G_B[dp.JJ, dp.II] = -0.5 * et2
        grad_V = 2.0 * V @ G_B

        grad_s = -2.0 * c * s_vec
        np.add.at(grad_s, dp.II, 2.0 * c[dp.II] * k_vec * et)
        np.add.at(grad_s, dp.JJ, 2.0 * c[dp.JJ] * k_vec * et)

        # Gradient wrt K:
        # const has -sum_i c_i sum_j K_{ij}^2 => d/dK_{ij} (sym) = -2*(c_i + c_j)*K_{ij}
        # sum_{i<j} gamma_{ij} * et_{ij}:
        #   -2*(cs_i + cs_j)*K_{ij}*et_{ij} => d/dk_{ij} = -2*(cs_i + cs_j)*et_{ij}
        #   -sum_{i!=j} KcK_{ij} * et_{ij} = -Tr(E @ K @ diag(c) @ K) where E_ij = et_ij (zero diag)
        #   d/dK (-Tr(E K C K)) = -(C K E + E K C)
        E_mat = np.zeros((5, 5))
        E_mat[dp.II, dp.JJ] = E_mat[dp.JJ, dp.II] = et
        CK = c[:, None] * K
        grad_K_mat = -2.0 * (CK @ E_mat + E_mat @ CK)
        grad_k = (-2.0 * (c[dp.II] + c[dp.JJ]) * k_vec
                  - 2.0 * (cs[dp.II] + cs[dp.JJ]) * et
                  + grad_K_mat[dp.II, dp.JJ])

        return -val, -np.concatenate([grad_U.ravel(), grad_V.ravel(), grad_s, grad_k])

    rng = np.random.default_rng(7)
    x = np.concatenate([
        (0.5 * np.eye(5) + 0.05 * rng.normal(size=(5, 5))).ravel(),
        (0.3 * np.eye(5) + 0.05 * rng.normal(size=(5, 5))).ravel(),
        t3d,
        K_p1[dp.II, dp.JJ],
    ])
    for tau in (5.0, 25.0, 120.0, 600.0, 2500.0):
        sol = minimize(joint_obj, x, args=(tau,), jac=True, method="L-BFGS-B",
                       options={"maxiter": 300, "ftol": 1e-13, "gtol": 1e-8})
        x = sol.x

    # Exact evaluation of joint optimum
    U = x[:25].reshape(5, 5)
    V = x[25:50].reshape(5, 5)
    s_vec = x[50:55]
    k_vec = x[55:65]
    K_opt = np.zeros((5, 5))
    K_opt[dp.II, dp.JJ] = K_opt[dp.JJ, dp.II] = k_vec
    A_mat = U.T @ U
    B_mat = V.T @ V
    KcK = K_opt.T @ (c[:, None] * K_opt)
    cs = c * (1.0 - s_vec)
    gamma = -2.0 * (cs[dp.II] + cs[dp.JJ]) * k_vec - 2.0 * KcK[dp.II, dp.JJ]
    const = -float(np.sum(c[:, None] * (K_opt * K_opt))) - float(c @ (s_vec * s_vec)) - float(np.trace(A_mat)) - float(np.trace(B_mat))
    pair_sum = sum(dp.exact_pair_min(float(r[i]), float(r[j]),
                                     float(gamma[idx] - 2.0 * A_mat[i, j]),
                                     float(B_mat[i, j]))
                   for idx, (i, j) in enumerate(zip(dp.II, dp.JJ)))
    joint_exact = rb + const + pair_sum
    v3d_optK, _, _ = dp.true_3d_min(r, K_opt)
    print(f"{name:<18} 3D(p1K)={rb+v3d:8.4f}  P1+P2(p1K)={rb+b_p12:8.4f}  P1+P2(optK)={joint_exact:8.4f}  3D(optK)={rb+v3d_optK:8.4f}  slack(optK)={joint_exact-dp.TARGET:+8.4f}")
    if name in ("probe1_3d_worst", "3d_w_5", "5D_orth_ce"):
        print(f"   r={np.round(r,3)}  k_p1={np.round(K_p1[dp.II,dp.JJ],3)}  k_opt={np.round(k_vec,3)}")
        print(f"   s_opt={np.round(s_vec,3)}  t3d={np.round(t3d,3)}  eig(A)={np.round(np.linalg.eigvalsh(A_mat),3)}  eig(B)={np.round(np.linalg.eigvalsh(B_mat),3)}")


def main():
    cases = [
        ("5D_orth_ce", [0.779, 0.779, 0.779, 0.779, 0.991]),
        ("4D_simplex_ce", [0.9, 0.9, 0.9, 0.9, 0.9]),
        ("probe1_3d_worst", [4.44131, 4.44131, 150.6728, 150.9444, 150.9482]),
        ("3in_2out_0.6_3.0", [0.6, 0.6, 0.6, 3.0, 3.0]),
        ("4in_1out_0.75_2.0", [0.75, 0.75, 0.75, 0.75, 2.0]),
    ]
    # Add 3d_w_5 and 5d_w_5 from diag_p2_results.json
    prev = json.loads((Path(__file__).parent / "diag_p2_results.json").read_text())["results"]
    for row in prev:
        if row["name"] in ("3d_w_5", "5d_w_3", "5d_w_4", "5d_w_5"):
            cases.append((row["name"], row["radii"]))
    for name, r_list in cases:
        inspect_case(name, r_list)


if __name__ == "__main__":
    main()
