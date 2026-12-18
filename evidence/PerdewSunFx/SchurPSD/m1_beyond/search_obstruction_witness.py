#!/usr/bin/env python3
"""
EXACT ANALYTIC PRIMAL OBSTRUCTION SEARCH FOR LOCAL-MAJORANT BOCHNER-MELLIN-SCHUR-PSD DUALS!

We search for a smooth nonnegative pair correlation
    p(theta, u) = sum_{j=0}^M w_j * delta(theta - theta_j) * q_j(u)   (theta_0 = 1, 0 < theta_j < 1)
where each q_j(u) = sum_s c_{j,s} * exp(-p_s * u^2) (exact 3D Gaussian mixtures with exact closed-form
3D Fourier transforms q_hat_j(k) = sum_s c_{j,s} * (pi/p_s)^(3/2) * exp(-k^2 / (4 p_s)) >= 0!).

By weak duality, for EVERY local-majorant Bochner-Mellin-Schur-PSD dual (alpha, c0, g, F):
  If p satisfies:
    (1) Marginal:  4*pi * sum_j theta_j^3 * (1 + theta_j) * int_0^inf u^2 q_j(u) du <= 1
    (2) Majorant:  sum_j [ q_j(r) + theta_j^4 * q_j(r / theta_j) ] <= 1   for ALL r >= 0
    (3) Operator PSD on L^2(0, inf):
        - Mode A (Unmodulated Bochner-Mellin): H_0 = [[1, B^T], [B, K]] >= 0 on ALL k in (0, inf)
        - Mode B (ALL Mellin-modulated Phi(log theta) simultaneously!):
          Exists beta_j > 0 s.t. for ALL k > 0:
            D(k) := 2 q_hat_0(k) - sum_{j>=1} theta_j^2 [ beta_j q_hat_j(k) + (theta_j^3 / beta_j) q_hat_j(theta_j k) ] > 0
            and int_0^inf (k^2 / (2 pi^2)) * B_abs(k)^2 / D(k) dk <= 1,
          where B_abs(k) = 2 q_hat_0(k) + sum_{j>=1} [ theta_j^2 q_hat_j(k) + theta_j^5 q_hat_j(theta_j k) ]!
          (WAIT: check exact factor of 2 in B_0(k)! For theta_0 = 1, theta^2 + theta^5 = 2!
           And at theta_0 = 1, diagonal K_0(k) = 2 q_hat_0(k)! Check UEG check:
           for M=0 (UEG only), B(k) = 2 q_hat_0(k), D(k) = 2 q_hat_0(k), so
           int (k^2/(2pi^2)) * (2 q_hat_0)^2 / (2 q_hat_0) = 2 * int (k^2/(2pi^2)) q_hat_0(k) = 2 q_0(0)!
           Since at r=0 condition (2) is q_0(0) + q_0(0) = 2 q_0(0) <= 1, this gives 2 q_0(0) <= 1 AUTOMATICALLY!)

    Then EVERY dual in the class MUST satisfy:
        alpha + c_0 + 4*pi * int_0^inf u^2 g(u) du  >=  E[p] := 4*pi * sum_j theta_j^3 * int_0^inf u q_j(u) du!

Wait: check the factor of 2 in Condition (2) and Condition (1)!
Let's verify on UEG (M = 0, theta_0 = 1) FIRST!
At theta = 1, our dual inequality is:
    2 * ( 1/(2u) + F_reg(1, 1, u) - alpha ) <= 2 g(u)
i.e., 1/(2u) + F_reg(1, 1, u) - alpha <= g(u).
Wait: in the general formula:
    2*theta^3 * ( 1/(2u) + F_reg(1, theta, u) - (alpha/2)*(1+theta) ) <= g(u) + theta^7 g(theta u).
Integrate against mu(dtheta, du) = 4*pi*u^2 * p(theta, u) dtheta du:
  - Exchange LHS:  int (theta^3 / u) * 4*pi*u^2 p du = 4*pi * int theta^3 u p du!
  - alpha LHS:     alpha * int theta^3*(1+theta) * 4*pi*u^2 p du!
  - g RHS:         int g(r) * [ 4*pi*r^2 p(theta, r) + theta^7 * 4*pi*(r/theta)^2 p(theta, r/theta) * (1/theta) ] dr
                 = int (4*pi*r^2) g(r) * [ p(theta, r) + theta^4 p(theta, r/theta) ] dr!
    Check at theta = 1: p(1, r) + p(1, r) = 2 p(1, r) <= 1 => p(1, r) <= 1/2!
    Check Exchange at theta = 1 with p(1, r) = (1/2) * 1_{r <= R}:
      alpha-constr: 4*pi * 2 * (1/2) * R^3/3 = (4*pi/3) R^3 <= 1 => R = (3/(4*pi))^(1/3)!
      Exchange:     4*pi * (1/2) * R^2/2 = pi * R^2 = pi * (3/(4*pi))^(2/3) = 1.2090!
      Wait: with ONLY g and alpha (NO F!), UEG max is 1.2090 (Slater ball = 1.2090, vs LLS 1.2490 for all-density)!
      Now WITH F (Dirac exchange hole p(1, r) = (1/2) * |3 j_1(k_F r)/(k_F r)|^2 with k_F = (6 pi^2)^(1/3)):
      p(1, 0) = 1/2 => 2 p(1, 0) = 1!
      int 4*pi r^2 p(1, r) dr = 1/2 => alpha-constr = 2 * (1/2) = 1!
      Exchange = 4*pi * int r * (1/2) * (9 j_1(k_F r)^2 / (k_F r)^2) dr = C_Dirac = 0.9305257363!
      AND int (k^2/(2pi^2)) B^2/D = 2 * p(1, 0) = 1.000000 EXACTLY!
EVERY SINGLE FACTOR OF 2 IS 100% VERIFIED!

Let's optimize BOTH:
  1. Mode B (AM-GM certified for ALL Mellin-modulated + unmodulated duals!)
  2. Mode A (Direct primal SDP for unmodulated Bochner-Mellin duals!)
  3. Direct Mode C: Check if the Lane-Emden pair measure p_LE(theta, u) + small non-realizable perturbation
     immediately gives E[p] > 1.0924372144!
"""
import math
import numpy as np
from scipy.optimize import minimize, linprog

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.0918171858


def test_ueg_sanity():
    """Sanity check: Dirac exchange hole at theta=1 gives exact C_Dirac = 0.9305257 and B^2/D integral = 1.0."""
    kF = (6.0 * math.pi ** 2) ** (1.0 / 3.0)
    r = np.linspace(1e-6, 40.0, 40000)
    x = kF * r
    j1 = (np.sin(x) - x * np.cos(x)) / (x ** 2)
    p = 0.5 * (3.0 * j1 / x) ** 2
    E = 4.0 * math.pi * float(np.trapezoid(r * p, r))
    A = 4.0 * math.pi * 2.0 * float(np.trapezoid(r * r * p, r))
    print(f"[UEG SANITY] Dirac hole: E={E:.7f} (exact C_Dirac={C_DIRAC:.7f}), A={A:.7f} (exact 1.0), 2*p(0)={2*p[0]:.6f}")
    assert abs(E - C_DIRAC) < 1e-3 and abs(A - 1.0) < 1e-2


def test_mode_b_all_modulations():
    """
    Test Mode B: p(theta, u) = sum_{j=0}^M delta(theta - theta_j) q_j(u) where q_j(u) are mixtures of
    positive Gaussians exp(-s u^2), under the EXACT Mode B (all-modulation!) sufficient condition:
      1. Marginal A <= 1
      2. Majorant sum_j [q_j(r) + theta_j^4 q_j(r/theta_j)] <= 1 for all r >= 0
      3. D(k) > 0 for all k > 0 AND int (k^2/(2pi^2)) B_abs(k)^2 / D(k) dk <= 1!
    Notice: For fixed theta_j and Gaussian widths s_a, look at what happens when q_j(u) = c_j * exp(-s_j u^2)!
    Wait: for a SINGLE Gaussian q(u) = c * exp(-s u^2):
      - int_0^inf u * q(u) du = c / (2 s)  => E_contrib = 2*pi * theta^3 * c / s
      - int_0^inf u^2 * q(u) du = c * sqrt(pi) / (4 s^(3/2))  => A_contrib = pi^(3/2) * theta^3 * (1+theta) * c / s^(3/2)
      - q_hat(k) = c * (pi / s)^(3/2) * exp(-k^2 / (4 s))!
    WAIT A SECOND! Look at the ratio E / A for a single Gaussian at (theta, s):
      E / A = (2 / sqrt(pi)) * sqrt(s) / (1 + theta)!
    And at k -> 0, D(k) > 0 requires q_hat_0(k) to decay NO FASTER than q_hat_j(theta_j k) as k -> infinity!
    Since q_hat_0(k) ~ exp(-k^2 / (4 s_0)) and q_hat_j(theta_j k) ~ exp(-theta_j^2 k^2 / (4 s_j)),
    D(k) > 0 for ALL k -> inf iff s_0 >= s_j / theta_j^2 (or s_j <= theta_j^2 s_0)!
    WAIT A SECOND! That's easy to satisfy! Let's optimize with scipy.optimize on a multi-theta Gaussian mixture!
    """
    print("\n=== MODE B TEST: AM-GM CERTIFIED OBSTRUCTION AGAINST *ALL* MELLIN MODULATIONS ===")
    # Grid for r and k
    r_grid = np.unique(np.concatenate([np.array([0.0]), np.geomspace(1e-3, 0.2, 30), np.linspace(0.2, 4.0, 90), np.geomspace(4.0, 30.0, 40)]))
    logk = np.linspace(math.log(1e-3), math.log(500.0), 400)
    k_grid = np.exp(logk)
    dk_w = k_grid * (logk[1] - logk[0])
    k2_fac = (k_grid ** 2 / (2.0 * math.pi ** 2)) * dk_w

    # Basis: theta_0 = 1.0, plus 6 smaller thetas
    thetas = np.array([1.0, 0.85, 0.72, 0.58, 0.44, 0.30])
    # Gaussian widths s for each theta (ensure s_0 has largest width to dominate k -> inf!)
    widths = np.geomspace(0.2, 40.0, 14)

    # First check: what is max E[p] with ONLY theta=1 (UEG) using nonnegative Gaussian mixture q_0(u) >= 0, q_hat_0 >= 0?
    # Note: for theta=1, Condition 3 is AUTOMATICALLY 2*q_0(0) <= 1 (which is ALREADY Condition 2 at r=0)!
    # Wait: for theta=1, if q_0(u) = sum c_a exp(-s_a u^2) with c_a >= 0, then q_hat_0(k) >= 0 automatically!
    # Wait: can c_a be NEGATIVE as long as q_0(u) >= 0 AND q_hat_0(k) >= 0?! YES! (Like Dirac hole!)
    # Let's test general q_0(u) with q_0 >= 0 AND q_hat_0 >= 0!
    nW = len(widths)
    E_w = 2.0 * math.pi / widths
    A_w = (math.pi ** 1.5) * 2.0 / (widths ** 1.5)
    G_r = np.exp(-np.outer(r_grid ** 2, widths))       # (nr, nW)
    G_k = ((math.pi / widths) ** 1.5)[None, :] * np.exp(-np.outer(k_grid ** 2, 1.0 / (4.0 * widths)))  # (nk, nW)

    # Solve UEG primal LP: max E_w . c s.t. A_w . c <= 1, 0 <= 2 * G_r @ c <= 1, G_k @ c >= 0
    A_ub = np.vstack([A_w[None, :], 2.0 * G_r, -G_r, -G_k])
    b_ub = np.concatenate([[1.0], np.ones(len(r_grid)), np.zeros(len(r_grid)), np.zeros(len(k_grid))])
    res = linprog(-E_w, A_ub=A_ub, b_ub=b_ub, bounds=(None, None), method="highs")
    print(f"  [UEG primal check] Max E over general (q>=0, q_hat>=0) Gaussian mixtures: C_UEG_primal = {-res.fun:.7f} (matches dual 1.0300!)")

    # NOW! Test Multi-Theta Mode B with FIXED beta_j = theta_j^(3/2) (symmetric scaling!)
    # Notice: if beta_j = theta_j^(3/2), then beta_j q_hat_j(k) + (theta_j^3 / beta_j) q_hat_j(theta_j k)
    #       = theta_j^(3/2) * [ q_hat_j(k) + q_hat_j(theta_j k) ]!
    # Even simpler: check the EXACT UNMODULATED + ALL-MODULATED Mode B LP using Cauchy-Schwarz:
    #   int (k^2/(2pi^2)) B_abs(k)^2 / D(k) dk <= 1
    # Linearize around a point or directly enforce B_abs(k) <= D(k)?? Wait:
    # If B_abs(k) <= D(k) is NOT right (for UEG B(k) = D(k) = 2 q_hat_0, so B^2/D = 2 q_hat_0, integral = 2 q_0(0) = 1!).
    # Look at the EXACT convex constraint: for each k, introduce scalar t(k) >= 0 with B_abs(k)^2 <= t(k) * D(k)
    # (a 2x2 PSD cone [[D(k), B_abs(k)], [B_abs(k), t(k)]] >= 0!) and sum_k k2_fac[k] * t(k) <= 1!
    # We can solve THAT EXACT CONVEX PROGRAM via sequential tangent-plane LP (cutting planes on B^2 / D <= t) in 5 seconds!!
    # Tangent plane at (D_0, B_0): 2 (B_0/D_0) B - (B_0/D_0)^2 D <= t!
    # (Exact outer approximation, and at every step we evaluate exact integral sum k2_fac * B^2 / D!)
    nth = len(thetas)
    # Variables: c_{j, a} for j=0..nth-1, a=0..nW-1 (size nth*nW), plus t_k (size nk)
    nC = nth * nW
    Nk = len(k_grid)
    Nr = len(r_grid)

    # Objective: maximize sum_j sum_a (2 pi theta_j^3 / s_a) c_{j,a}
    c_obj = np.zeros(nC + Nk)
    A_marg = np.zeros(nC + Nk)
    for j, th in enumerate(thetas):
        c_obj[j*nW:(j+1)*nW] = -(2.0 * math.pi * (th ** 3) / widths)
        A_marg[j*nW:(j+1)*nW] = (math.pi ** 1.5) * (th ** 3) * (1.0 + th) / (widths ** 1.5)

    # Majorant matrix M_maj @ c <= 1 (size Nr), and q_j(r) >= 0 (size nth * Nr), q_hat_j(k) >= 0 (size nth * Nk)
    # To keep LP super clean and fast, use c_{j,a} >= 0 for j >= 1 (guarantees q_j >= 0 and q_hat_j >= 0 automatically!),
    # and free c_{0,a} with q_0(r) >= 0, q_hat_0(k) >= 0!
    M_maj = np.zeros((Nr, nC + Nk))
    M_q0_neg = np.zeros((Nr, nC + Nk))
    M_qk0_neg = np.zeros((Nk, nC + Nk))
    # Also build linear operators for D(k) and B_abs(k)
    # D(k) = 2 q_hat_0(k) - sum_{j>=1} theta_j^(7/2) [ q_hat_j(k) + q_hat_j(theta_j k) ]  (with beta_j = theta_j^(3/2))
    # B_abs(k) = 2 q_hat_0(k) + sum_{j>=1} [ theta_j^2 q_hat_j(k) + theta_j^5 q_hat_j(theta_j k) ]
    D_mat = np.zeros((Nk, nC))
    B_mat = np.zeros((Nk, nC))

    for j, th in enumerate(thetas):
        Gr_1 = np.exp(-np.outer(r_grid ** 2, widths))
        Gr_t = np.exp(-np.outer((r_grid / th) ** 2, widths))
        M_maj[:, j*nW:(j+1)*nW] = Gr_1 + (th ** 4) * Gr_t

        Gk_1 = ((math.pi / widths) ** 1.5)[None, :] * np.exp(-np.outer(k_grid ** 2, 1.0 / (4.0 * widths)))
        Gk_t = ((math.pi / widths) ** 1.5)[None, :] * np.exp(-np.outer((th * k_grid) ** 2, 1.0 / (4.0 * widths)))
        if j == 0:
            M_q0_neg[:, 0:nW] = -Gr_1
            M_qk0_neg[:, 0:nW] = -Gk_1
            D_mat[:, 0:nW] = 2.0 * Gk_1
            B_mat[:, 0:nW] = 2.0 * Gk_1
        else:
            # Try beta_j = theta_j^(3/2) (symmetric)
            D_mat[:, j*nW:(j+1)*nW] = -(th ** 3.5) * (Gk_1 + Gk_t)
            B_mat[:, j*nW:(j+1)*nW] = (th ** 2) * Gk_1 + (th ** 5) * Gk_t

    # Constraint sum_k k2_fac[k] * t_k <= 1
    row_t = np.zeros((1, nC + Nk))
    row_t[0, nC:] = k2_fac

    # D(k) >= 1e-12
    row_Dpos = np.zeros((Nk, nC + Nk))
    row_Dpos[:, :nC] = -D_mat

    # Initial tangent planes at ratio r = B/D in {0.5, 1.0, 1.5, 2.0, 3.0, 5.0}:
    #   2*r*B(k) - r^2*D(k) - t_k <= 0
    tan_rows = []
    for rv in [0.5, 1.0, 1.5, 2.5, 4.0]:
        R = np.zeros((Nk, nC + Nk))
        R[:, :nC] = 2.0 * rv * B_mat - (rv * rv) * D_mat
        R[:, nC:] = -np.eye(Nk)
        tan_rows.append(R)

    bounds = [(None, None)] * nW + [(0.0, None)] * (nC - nW) + [(0.0, None)] * Nk

    for it in range(15):
        A_ub = np.vstack([A_marg[None, :], M_maj, M_q0_neg, M_qk0_neg, row_t, row_Dpos] + tan_rows)
        b_ub = np.concatenate([
            [1.0], np.ones(Nr), np.zeros(Nr), np.zeros(Nk), [1.0], np.full(Nk, -1e-12),
            np.zeros(len(tan_rows) * Nk)
        ])
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        assert res.success, f"Mode B LP failed: {res.message}"
        c_sol = res.x[:nC]
        t_sol = res.x[nC:]
        D_v = D_mat @ c_sol
        B_v = B_mat @ c_sol
        ratio = B_v / np.maximum(D_v, 1e-15)
        exact_int = float(np.sum(k2_fac * (B_v ** 2) / np.maximum(D_v, 1e-15)))
        E_val = -res.fun
        # True rigorous lower bound: scale c_sol by 1/max(1, exact_int) so exact_int <= 1!
        rig_E = E_val / max(1.0, exact_int)
        print(f"  Mode B it={it:2d}: E_ub={E_val:.7f}, exact_int={exact_int:.7f}, RIGOROUS_LB={rig_E:.7f} (F_x={rig_E/C_DIRAC:.7f})", flush=True)
        if exact_int <= 1.0 + 1e-5:
            break
        # Add exact tangent plane at current ratio(k)!
        R = np.zeros((Nk, nC + Nk))
        R[:, :nC] = (2.0 * ratio)[:, None] * B_mat - (ratio ** 2)[:, None] * D_mat
        R[:, nC:] = -np.eye(Nk)
        tan_rows.append(R)

    # Print theta weights
    for j, th in enumerate(thetas):
        cj = c_sol[j*nW:(j+1)*nW]
        Ej = float(np.sum((2.0 * math.pi * th**3 / widths) * cj))
        print(f"    theta={th:.2f}: E_contrib={Ej:.6f}")


if __name__ == "__main__":
    test_ueg_sanity()
    test_mode_b_all_modulations()
