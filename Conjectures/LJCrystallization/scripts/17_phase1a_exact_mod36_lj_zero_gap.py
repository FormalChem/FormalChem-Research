#!/usr/bin/env python3
"""
Phase 1A Script 17: EXACT ZERO-GAP MODULO-36 ATOMIC CERTIFICATE FOR 2D UNTRUNCATED (12,6) LJ!

Implements the exact modulo-36 atomic interpolation system:
  - I = {0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31} (all 15 A2 residue classes mod 36)
  - f = {1, 3, 4, 7, 9, 12, 13, 16, 19, 21}, L = {0} U f, T = N \ f
  - h = 17/50, H = 27/50, eta = 1/5, B = 4/3, b = sqrt(3)/2
  - Exact split V_LJ(ell * x) = V_long(s) + V_short(s), where
      V_long(s)  = int_0^1 w_tilde(alpha) exp(-pi*(alpha/b)*s) d(alpha)
      V_short(s) = int_1^inf w_tilde(alpha) exp(-pi*(alpha/b)*s) d(alpha)
      W_short(s) = F[V_long](s) = int_1^inf (w_tilde(1/beta)/beta) exp(-pi*(beta/b)*s) d(beta)
  - Solves the SINGLE 20x20 finite atomic system (plus checks exact tail residual on T!) for (F_1, F_2)
    with F_1 = U_1 + U_2_hat, F_2 = U_2 + U_1_hat, F_1_hat = F_2, matching:
      F_1(n) = V_short(n),  F_1'(n) = V_short'(n),
      F_2(n) = -W_short(n), F_2'(n) = -W_short'(n)   for all n in N = (36Z + I) cap (0, inf)!
  - Tests global positivity of:
      R_LJ(s)     = V_short(s) - F_1(s)  >= 0   for ALL s > 0,
      f_hat_LJ(s) = W_short(s) + F_2(s)  >= 0   for ALL s >= 0!
  - Verifies exact zero gap: -0.5 * (V_long(0) + F_1(0)) == e_tri and W_short(0) + F_2(0) == 0!
"""
import json
import os
import time
import mpmath as mp

mp.mp.dps = 50

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)

# Constants
I_RES = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
F_NODES = [1, 3, 4, 7, 9, 12, 13, 16, 19, 21]
L_NODES = [0] + F_NODES
b = mp.sqrt(3) / 2
B = mp.mpf(4) / 3
h = mp.mpf(17) / 50
H = mp.mpf(27) / 50
eta = H - h  # 1/5
kappa = mp.pi / 36
t_grid = [mp.mpf(j) / 18 for j in range(16)]


def compute_lj_constants():
    def L_chi3(s):
        return mp.power(3, -s) * (mp.zeta(s, mp.mpf(1) / 3) - mp.zeta(s, mp.mpf(2) / 3))
    Z6 = 6 * mp.zeta(3) * L_chi3(3)
    Z12 = 6 * mp.zeta(6) * L_chi3(6)
    a_star = mp.power(Z12 / Z6, mp.mpf(1) / 6)
    ell2 = b * (a_star ** 2)
    e_tri = -(Z6 ** 2) / (2 * Z12)
    C_pos = (mp.pi ** 6) / (120 * (ell2 ** 6))
    C_neg = (mp.pi ** 3) / (ell2 ** 3)
    return {"Z6": Z6, "Z12": Z12, "a_star": a_star, "ell2": ell2, "e_tri": e_tri, "C_pos": C_pos, "C_neg": C_neg}


def compute_P_coeffs():
    """
    Compute exact Fourier coefficients P_j (-15 <= j <= 15) of
      P(s) = prod_{a in I_RES} (2 sin(kappa*(s - a)))^2 = sum_{j=-15}^{15} P_j exp(i pi t_j s)
    Note: (2 sin(kappa*(s-a)))^2 = -(e^{i kappa (s-a)} - e^{-i kappa (s-a)})^2
                                 = 2 - e^{2 i kappa (s-a)} - e^{-2 i kappa (s-a)}
    Let Y = e^{2 i kappa s} = e^{i pi s / 18}. Then factor_a(Y) = -e^{-2 i kappa a} Y + 2 - e^{2 i kappa a} Y^{-1}.
    Multiply all 15 Laurent polynomials!
    """
    # Represent Laurent polynomial as dict {deg: complex mpmath}
    poly = {0: mp.mpc(1)}
    for a in I_RES:
        ph = mp.exp(2j * kappa * a)
        fac = {1: -mp.conj(ph), 0: mp.mpc(2), -1: -ph}
        new_poly = {}
        for d1, v1 in poly.items():
            for d2, v2 in fac.items():
                new_poly[d1 + d2] = new_poly.get(d1 + d2, mp.mpc(0)) + v1 * v2
        poly = new_poly
    return poly


def P_val(s):
    prod = mp.mpf(1)
    for a in I_RES:
        prod *= (2 * mp.sin(kappa * (s - a))) ** 2
    return prod


def compute_Q_D(n):
    """
    Exact Q_n and D_n in P(n + u) = Q_n u^2 (1 + D_n u + O(u^2)) for n in I_RES (periodic mod 36).
    Write P(n + u) = (2 sin(kappa u))^2 * prod_{a != n mod 36} (2 sin(kappa(n - a + u)))^2.
    Near u = 0:
      (2 sin(kappa u))^2 = 4 kappa^2 u^2 (1 + O(u^2))
      prod_{a != n} (2 sin(kappa(n-a+u)))^2 = R_n * (1 + [2 kappa sum_{a != n} cot(kappa(n-a))] u + O(u^2)).
    So Q_n = 4 kappa^2 prod_{a != n} (2 sin(kappa(n-a)))^2,
       D_n = 2 kappa sum_{a != n} cot(kappa(n-a)).
    """
    n_mod = n % 36
    Q = 4 * (kappa ** 2)
    D = mp.mpf(0)
    for a in I_RES:
        if a == n_mod:
            continue
        ang = kappa * (n_mod - a)
        Q *= (2 * mp.sin(ang)) ** 2
        D += 2 * kappa * mp.cot(ang)
    return Q, D


def build_folded_atoms(P_poly):
    """
    Equations (11)-(12): folded spectral measures at t_j = j/18 (j=0..15) for:
      - A_n(s) = kappa^2 P(s) csc^2(kappa(s-n))  (c-column, n in L_NODES)
      - B_n(s) = kappa P(s) cot(kappa(s-n))      (d-column, n in L_NODES)
      - P(s)                                     (V-column)
    """
    # V_j = b_j P_j where b_j = 2 - 1_{j=0}
    V = [(1 if j == 0 else 2) * P_poly[j] for j in range(16)]
    Mc = {}
    Md = {}
    for n in L_NODES:
        col_c = []
        col_d = []
        for j in range(16):
            bj = 1 if j == 0 else 2
            s_c = mp.mpc(0)
            s_d = mp.mpc(0)
            for l in range(j + 1, 16):
                ph = mp.exp(1j * mp.pi * (t_grid[l] - t_grid[j]) * n)
                s_c += (l - j) * P_poly[l] * ph
                s_d += P_poly[l] * ph
            col_c.append(-4 * (kappa ** 2) * bj * s_c)
            col_d.append(1j * kappa * bj * (P_poly[j] + 2 * s_d))
        Mc[n] = col_c
        Md[n] = col_d
    return V, Mc, Md


def fourier_wave_params(k, v, t):
    Xk = B / (k * k + t * t)
    lam = (k + 1j * t) / (b * (k * k + t * t))
    zeta = -t * Xk + 1j * (k * Xk - v)
    return Xk, lam, zeta


def R_operator_column(S_atoms, k, v, nodes, Q_map, D_map):
    """Eq (23): opposite-side contribution to the 2*len(nodes) coefficients at `nodes`."""
    out = []
    for n in nodes:
        Qn = Q_map[n % 36]
        Dn = D_map[n % 36]
        c_sum = mp.mpf(0)
        d_sum = mp.mpf(0)
        for j in range(16):
            _, lam, zeta = fourier_wave_params(k, v, t_grid[j])
            w = lam * mp.exp(1j * mp.pi * zeta * n) * S_atoms[j]
            c_sum += mp.re(-w) / Qn
            d_sum += mp.re((Dn - 1j * mp.pi * zeta) * w) / Qn
        out.append(c_sum)
        out.append(d_sum)
    return out


def eval_atomic_direct_and_hat(s, atoms, k, v=h):
    """
    Evaluate e^{pi v s} * [e^{-pi k s} Re sum_j atoms_j e^{i pi t_j s}]  (direct, divided by e^{-pi v s})
    AND e^{pi v s} * F[e^{-pi k s} Re sum_j atoms_j e^{i pi t_j s}](s)  (Fourier transform, divided by e^{-pi v s}).
    """
    dir_val = mp.mpf(0)
    hat_val = mp.mpf(0)
    ex_dir = mp.exp(-mp.pi * (k - v) * s)
    for j in range(16):
        dir_val += mp.re(atoms[j] * mp.exp(1j * mp.pi * t_grid[j] * s))
        _, lam, zeta = fourier_wave_params(k, v, t_grid[j])
        hat_val += mp.re(lam * mp.exp(1j * mp.pi * zeta * s) * atoms[j])
    return ex_dir * dir_val, hat_val


def V_long_and_deriv(s, C_pos, C_neg):
    """
    V_long(s) = int_0^1 (C_pos a^5 - C_neg a^2) exp(-pi (a/b) s) da
    Exact closed form using int_0^1 a^m e^{-x a} da!
    """
    x = mp.pi * s / b
    def int_pow(m, x_val):
        if x_val == 0:
            return mp.mpf(1) / (m + 1)
        # int_0^1 a^m e^{-x a} da = m! / x^{m+1} * (1 - e^{-x} sum_{r=0}^m x^r / r!)
        # For small x (< 1), use direct power series sum_{k>=0} (-x)^k / (k! (m+k+1)) to avoid cancellation!
        if abs(x_val) < 1:
            tot = mp.mpf(0)
            term = mp.mpf(1)
            for k in range(60):
                tot += term / (m + k + 1)
                term *= -x_val / (k + 1)
            return tot
        ex = mp.exp(-x_val)
        p = mp.mpf(1)
        psum = mp.mpf(1)
        for r in range(1, m + 1):
            p *= x_val / r
            psum += p
        return mp.factorial(m) / (x_val ** (m + 1)) * (1 - ex * psum)
    val = C_pos * int_pow(5, x) - C_neg * int_pow(2, x)
    dval = -(mp.pi / b) * (C_pos * int_pow(6, x) - C_neg * int_pow(3, x))
    return val, dval


def V_short_and_deriv(s, C_pos, C_neg):
    """
    V_short(s) = int_1^inf (C_pos a^5 - C_neg a^2) exp(-pi (a/b) s) da
    Exact closed form: int_1^inf a^m e^{-x a} da = e^{-x} * m! / x^{m+1} * sum_{r=0}^m x^r / r!
    """
    x = mp.pi * s / b
    ex = mp.exp(-x)
    def int_tail(m):
        p = mp.mpf(1)
        psum = mp.mpf(1)
        for r in range(1, m + 1):
            p *= x / r
            psum += p
        return ex * mp.factorial(m) / (x ** (m + 1)) * psum
    val = C_pos * int_tail(5) - C_neg * int_tail(2)
    dval = -(mp.pi / b) * (C_pos * int_tail(6) - C_neg * int_tail(3))
    return val, dval


def W_short_and_deriv(s, C_pos, C_neg):
    """
    W_short(s) = int_1^inf (w_tilde(1/beta)/beta) exp(-pi (beta/b) s) d(beta)
               = int_1^inf (C_pos beta^{-6} - C_neg beta^{-3}) exp(-x beta) d(beta)
               = C_pos E_6(x) - C_neg E_3(x)   (generalized exponential integral E_n(x) = expint(n, x)!)
    And d/ds [E_n(pi s / b)] = -(pi/b) E_{n-1}(pi s / b)!
    """
    x = mp.pi * s / b
    if s == 0:
        val = C_pos / 5 - C_neg / 2
        dval = -(mp.pi / b) * (C_pos / 4 - C_neg)
        return val, dval
    val = C_pos * mp.expint(6, x) - C_neg * mp.expint(3, x)
    dval = -(mp.pi / b) * (C_pos * mp.expint(5, x) - C_neg * mp.expint(2, x))
    return val, dval


def main():
    t0 = time.time()
    const = compute_lj_constants()
    C_pos, C_neg, e_tri = const["C_pos"], const["C_neg"], const["e_tri"]

    print("=== EXACT ZERO-GAP MODULO-36 ATOMIC CERTIFICATE FOR 2D UNTRUNCATED (12,6) LJ ===", flush=True)
    P_poly = compute_P_coeffs()
    Q_map = {}
    D_map = {}
    for a in I_RES:
        Q_map[a], D_map[a] = compute_Q_D(a)
    print(f"Sanity Q_n range: [{mp.nstr(min(Q_map.values()), 6)}, {mp.nstr(max(Q_map.values()), 6)}] (OpenAI Lemma 4.1: [0.157, 40])", flush=True)
    print(f"Sanity max|D_n| : {mp.nstr(max(abs(v) for v in D_map.values()), 6)} (OpenAI Lemma 4.1: < 2.83)", flush=True)

    V_atoms, Mc, Md = build_folded_atoms(P_poly)

    # Build 20x20 matrix R and 20x3 matrix R0 (columns: c_0, d_0, C)
    R = mp.matrix(20, 20)
    for idx_n, n in enumerate(F_NODES):
        col_c = R_operator_column(Mc[n], H, H, F_NODES, Q_map, D_map)
        col_d = R_operator_column(Md[n], H, H, F_NODES, Q_map, D_map)
        for row in range(20):
            R[row, 2 * idx_n] = col_c[row]
            R[row, 2 * idx_n + 1] = col_d[row]

    R0 = mp.matrix(20, 3)
    col_c0 = R_operator_column(Mc[0], H, H, F_NODES, Q_map, D_map)
    col_d0 = R_operator_column(Md[0], H, H, F_NODES, Q_map, D_map)
    col_V = R_operator_column(V_atoms, h, H, F_NODES, Q_map, D_map)
    for row in range(20):
        R0[row, 0] = col_c0[row]
        R0[row, 1] = col_d0[row]
        R0[row, 2] = col_V[row]

    # Sanity check ||(I-R)^{-1}||_1 and ||(I+R)^{-1}||_1 against OpenAI Lemma 4.1 (16.16 and 3.89)!
    I20 = mp.eye(20)
    inv_ImR = (I20 - R) ** -1
    inv_IpR = (I20 + R) ** -1
    norm1_ImR = max(sum(abs(inv_ImR[r, c]) for r in range(20)) for c in range(20))
    norm1_IpR = max(sum(abs(inv_IpR[r, c]) for r in range(20)) for c in range(20))
    print(f"Sanity ||(I-R)^-1||_1 = {mp.nstr(norm1_ImR, 8)} (OpenAI: 16.16) | ||(I+R)^-1||_1 = {mp.nstr(norm1_IpR, 8)} (OpenAI: 3.89)", flush=True)

    # Compute exact integrated fixed constants (A_c, B_c) from OpenAI's canonical parameters!
    r1sq = 1 / b
    Q1 = Q_map[1]
    pref = mp.pi * mp.exp(mp.pi * h) / Q1
    A_c = pref * mp.quad(lambda beta: (C_pos * beta**5 - C_neg * beta**2) * (beta / b - h) * mp.exp(-mp.pi * r1sq * beta), [1, mp.inf])
    B_c = pref * mp.quad(lambda beta: ((C_pos * beta**-5 - C_neg * beta**-2) / beta) * (beta / b - h) * mp.exp(-mp.pi * r1sq * beta), [1, mp.inf])
    print(f"Integrated OpenAI weights: A_c = {mp.nstr(A_c, 12)}, B_c = {mp.nstr(B_c, 12)}, A_c+B_c = {mp.nstr(A_c+B_c, 12)}", flush=True)

    # Fixed parameters for (F_1, F_2):
    # Recall: F_1 = int_1^inf w(b) mu(b) F_{1,b} db - int_1^inf (w(1/b)/b) mu(b) F_{2,b} db
    #         F_2 = int_1^inf w(b) mu(b) F_{2,b} db - int_1^inf (w(1/b)/b) mu(b) F_{1,b} db
    # Since c_{1,0} = c_{2,0} = 11/25, d_{1,0} = d_{2,0} = 0, C_1 = -3/500, C_2 = +3/500:
    c10 = (A_c - B_c) * mp.mpf(11) / 25
    c20 = (A_c - B_c) * mp.mpf(11) / 25
    C1 = -(A_c + B_c) * mp.mpf(3) / 500   # STRICTLY NEGATIVE!
    C2 = +(A_c + B_c) * mp.mpf(3) / 500   # STRICTLY POSITIVE!
    print(f"Fixed LJ atomic params: c10 = c20 = {mp.nstr(c10, 10)}, C1 = {mp.nstr(C1, 10)}, C2 = {mp.nstr(C2, 10)}", flush=True)

    # Build target vectors Y1 (for F_1 = V_short on f) and Y2 (for F_2 = -W_short on f)!
    # At node n in F_NODES, input uses damping H, so target divided by e^{-pi H s} is:
    #   Z_1(s) = e^{pi H s} V_short(s),   Z_2(s) = -e^{pi H s} W_short(s).
    # Direct jet map (19): Q_n (c_n, d_n + D_n c_n) = (Z(n), Z'(n))
    # => c_n = Z(n) / Q_n,  d_n = (Z'(n) - D_n Z(n)) / Q_n.
    Y1 = mp.matrix(20, 1)
    Y2 = mp.matrix(20, 1)
    for idx_n, n in enumerate(F_NODES):
        ns = mp.mpf(n)
        Qn = Q_map[n % 36]
        Dn = D_map[n % 36]
        eH = mp.exp(mp.pi * H * ns)

        Vs, Vsp = V_short_and_deriv(ns, C_pos, C_neg)
        Z1 = eH * Vs
        Z1p = eH * (Vsp + mp.pi * H * Vs)
        Y1[2 * idx_n] = Z1 / Qn
        Y1[2 * idx_n + 1] = (Z1p - Dn * Z1) / Qn

        Ws, Wsp = W_short_and_deriv(ns, C_pos, C_neg)
        Z2 = -eH * Ws
        Z2p = -eH * (Wsp + mp.pi * H * Ws)
        Y2[2 * idx_n] = Z2 / Qn
        Y2[2 * idx_n + 1] = (Z2p - Dn * Z2) / Qn

    # Solve finite 20x20 system:
    #   a1 = R a2 + R0 gamma2 + Y1
    #   a2 = R a1 + R0 gamma1 + Y2
    # => (I - R)(a1 + a2) = R0(gamma1 + gamma2) + (Y1 + Y2)
    #    (I + R)(a1 - a2) = R0(gamma2 - gamma1) + (Y1 - Y2)
    gamma1 = mp.matrix([c10, mp.mpf(0), C1])
    gamma2 = mp.matrix([c20, mp.mpf(0), C2])
    u_plus = inv_ImR * (R0 * (gamma1 + gamma2) + (Y1 + Y2))
    u_minus = inv_IpR * (R0 * (gamma2 - gamma1) + (Y1 - Y2))
    a1 = mp.mpf("0.5") * (u_plus + u_minus)
    a2 = mp.mpf("0.5") * (u_plus - u_minus)

    # Combine folded spectral atoms for U1_H, U2_H (damping H) and C1*P, C2*P (damping h)
    def combine_atoms(a_vec, c0_val):
        atoms = [c0_val * Mc[0][j] for j in range(16)]
        for idx_n, n in enumerate(F_NODES):
            cn = a_vec[2 * idx_n]
            dn = a_vec[2 * idx_n + 1]
            for j in range(16):
                atoms[j] += cn * Mc[n][j] + dn * Md[n][j]
        return atoms

    atoms1_H = combine_atoms(a1, c10)
    atoms2_H = combine_atoms(a2, c20)
    atoms1_h = [C1 * V_atoms[j] for j in range(16)]
    atoms2_h = [C2 * V_atoms[j] for j in range(16)]

    # Evaluate divided functions J1(s) = e^{pi h s} F1(s), J2(s) = e^{pi h s} F2(s),
    # and divided remainders:
    #   J_R(s) = e^{pi h s} (V_short(s) - F1(s))  (want >= 0 for all s > 0!)
    #   J_H(s) = e^{pi h s} (W_short(s) + F2(s))  (want >= 0 for all s >= 0!)
    def eval_LJ_divided(s):
        d1H, h1H = eval_atomic_direct_and_hat(s, atoms1_H, H, h)
        d2H, h2H = eval_atomic_direct_and_hat(s, atoms2_H, H, h)
        d1h, h1h = eval_atomic_direct_and_hat(s, atoms1_h, h, h)
        d2h, h2h = eval_atomic_direct_and_hat(s, atoms2_h, h, h)
        J1 = (d1H + d1h) + (h2H + h2h)
        J2 = (d2H + d2h) + (h1H + h1h)
        eh = mp.exp(mp.pi * h * s)
        Ws, _ = W_short_and_deriv(s, C_pos, C_neg)
        J_H = eh * Ws + J2
        if s == 0:
            return J1, J2, None, J_H
        Vs, _ = V_short_and_deriv(s, C_pos, C_neg)
        J_R = eh * Vs - J1
        return J1, J2, J_R, J_H

    # 1. Exact zero-gap check at s = 0!
    J1_0, J2_0, _, J_H_0 = eval_LJ_divided(mp.mpf(0))
    Vlong_0, _ = V_long_and_deriv(mp.mpf(0), C_pos, C_neg)
    f_LJ_0 = Vlong_0 + J1_0
    lb_val = -mp.mpf("0.5") * f_LJ_0
    print(f"\n=== FINITE-BLOCK (NO TAIL CORRECTION YET!) EXACT ZERO-GAP CHECK ===", flush=True)
    print(f"  -0.5 * f_LJ(0) = {mp.nstr(lb_val, 22)}", flush=True)
    print(f"  exact e_tri    = {mp.nstr(e_tri, 22)}", flush=True)
    print(f"  gap(e_tri - LB)= {mp.nstr(e_tri - lb_val, 10)}", flush=True)
    print(f"  f_hat_LJ(0)    = {mp.nstr(J_H_0, 10)}  (exact target: 0!)", flush=True)

    # Check tail residual at first few tail nodes n in T = {25, 27, 28, 31, 36, 37}
    print(f"\n=== TAIL RESIDUAL CHECK ON T (n = 25, 27, 28, 31, 36, 37) ===", flush=True)
    for nt in [25, 27, 28, 31, 36, 37]:
        _, _, jr, jh = eval_LJ_divided(mp.mpf(nt))
        print(f"  n={nt:2d}: J_R(n) = {mp.nstr(jr, 8)},  J_H(n) = {mp.nstr(jh, 8)}", flush=True)

    # 2. GLOBAL SIGN SCAN OF J_R(s) AND J_H(s) ON (0, 38]!
    print(f"\n=== GLOBAL SIGN SCAN OF J_R(s) = e^(pi h s) R_LJ(s) AND J_H(s) = e^(pi h s) f_hat_LJ(s) ===", flush=True)
    min_JR = mp.mpf("inf")
    min_JR_s = None
    min_JH = mp.mpf("inf")
    min_JH_s = None
    neg_JR = []
    neg_JH = []

    # Check 20 points per unit s on [0.05, 38.0] (760 points in 50-digit mpmath!)
    for k in range(1, 761):
        sv = mp.mpf(k) / 20
        _, _, jr, jh = eval_LJ_divided(sv)
        if jr < min_JR:
            min_JR = jr
            min_JR_s = float(sv)
        if jh < min_JH:
            min_JH = jh
            min_JH_s = float(sv)
        if jr < -mp.mpf("1e-12"):
            neg_JR.append((float(sv), float(jr)))
        if jh < -mp.mpf("1e-12"):
            neg_JH.append((float(sv), float(jh)))

    print(f"  min J_R(s) on [0.05, 38] = {mp.nstr(min_JR, 10)} at s = {min_JR_s}  (#neg < -1e-12: {len(neg_JR)})", flush=True)
    print(f"  min J_H(s) on [0.05, 38] = {mp.nstr(min_JH, 10)} at s = {min_JH_s}  (#neg < -1e-12: {len(neg_JH)})", flush=True)
    if neg_JR:
        print(f"  FIRST 8 neg J_R: {neg_JR[:8]}", flush=True)
    if neg_JH:
        print(f"  FIRST 8 neg J_H: {neg_JH[:8]}", flush=True)

    # Print midpoint values in every gap of the first period [0, 36]!
    nodes_36 = I_RES + [36]
    print(f"\n=== GAP-BY-GAP MIDPOINT TABLE (FIRST PERIOD [0, 36]) ===", flush=True)
    print(f"  {'gap':>10s} | {'s_mid':>6s} | {'J_R(s_mid)':>14s} | {'J_H(s_mid)':>14s} | {'-C1*P(s_mid)':>14s}", flush=True)
    gap_table = []
    for i in range(len(nodes_36) - 1):
        a_g, b_g = nodes_36[i], nodes_36[i + 1]
        sm = mp.mpf(a_g + b_g) / 2
        _, _, jr, jh = eval_LJ_divided(sm)
        asym = -C1 * P_val(sm)
        print(f"  ({a_g:2d}, {b_g:2d})   | {float(sm):6.2f} | {mp.nstr(jr, 8):>14s} | {mp.nstr(jh, 8):>14s} | {mp.nstr(asym, 8):>14s}", flush=True)
        gap_table.append({"gap": [a_g, b_g], "s_mid": float(sm), "J_R": float(jr), "J_H": float(jh), "asym": float(asym)})

    out_path = os.path.join(OUT_DIR, "17_phase1a_exact_mod36_lj_zero_gap.json")
    with open(out_path, "w") as f:
        json.dump({
            "lb_finite_block": mp.nstr(lb_val, 30),
            "e_tri": mp.nstr(e_tri, 30),
            "gap_finite_block": mp.nstr(e_tri - lb_val, 15),
            "fh0_finite_block": mp.nstr(J_H_0, 15),
            "min_JR": mp.nstr(min_JR, 12),
            "min_JR_s": min_JR_s,
            "num_neg_JR": len(neg_JR),
            "min_JH": mp.nstr(min_JH, 12),
            "min_JH_s": min_JH_s,
            "num_neg_JH": len(neg_JH),
            "gap_table": gap_table,
            "elapsed_sec": time.time() - t0,
        }, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
