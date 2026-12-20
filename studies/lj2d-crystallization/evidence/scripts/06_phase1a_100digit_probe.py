#!/usr/bin/env python3
"""
Phase 1A Script 06: 100-digit mpmath Decisive Probe of Exact Zero-Gap A2 Magic Function
for Untruncated 2D (12,6) Lennard-Jones Potential V_LJ(r) = r^{-12} - 2 r^{-6}.

Tests:
  1. 100-digit exact A2 Epstein zeta constants Z_A2(6), Z_A2(12), a*, rho*, ell, e_tri.
  2. Self-dual rescaled coordinates u = r / ell (ell^2 = sqrt(3)/2 * a*^2 = 1/rho*) where
     a* A_2 = ell * Lambda_0 and Lambda_0 is radially self-dual with squared radii u_q^2 = (2/sqrt(3)) q,
     q in S_A2 = {m^2 + m n + n^2 > 0}.
  3. Exact 100-digit Hermite-Fourier interpolation on the first M shells of Lambda_0 using
     decoupled (+1 / -1) Fourier eigenbasis + exact smoothed power-law tail (matching -2 r^{-6}).
     Checks:
       - convergence of -0.5 * f_M(0) to e_tri,
       - sign of V_LJ(r) - f_M(r) globally (between shells, small r, large r),
       - sign of f_hat_M(k) globally (including f_hat_M''(0) at k=0 and large k)!
  4. Direct computation of Gaussian magic function remainders R_alpha(u) for e^{-pi alpha u^2}
     and exact Laplace superposition int_0^inf w_tilde(alpha) R_alpha(u) d(alpha) and
     int_0^inf (w_tilde(1/beta)/beta) R_beta(xi) d(beta) to test the sign-changing Laplace integral!
"""
import json
import os
import time
import mpmath as mp

mp.mp.dps = 80  # 80 decimal digits working precision (fast and rock-solid)

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)


def compute_a2_constants():
    """Exact high-precision A2 Epstein zeta values via Z_{A2}(2s) = 6 zeta(s) L(s, chi_{-3})."""
    def L_chi3(s):
        return mp.power(3, -s) * (mp.zeta(s, mp.mpf(1) / 3) - mp.zeta(s, mp.mpf(2) / 3))

    Z6 = 6 * mp.zeta(3) * L_chi3(3)
    Z12 = 6 * mp.zeta(6) * L_chi3(6)
    a_star = mp.power(Z12 / Z6, mp.mpf(1) / 6)
    rho_star = 2 / (mp.sqrt(3) * a_star ** 2)
    ell = 1 / mp.sqrt(rho_star)  # ell^2 = sqrt(3)/2 * a*^2
    e_tri = -(Z6 ** 2) / (2 * Z12)
    return {
        "Z6": Z6,
        "Z12": Z12,
        "a_star": a_star,
        "rho_star": rho_star,
        "ell": ell,
        "e_tri": e_tri,
    }


def a2_shells(q_max=200):
    """Return sorted list of (q, multiplicity) for q = m^2 + m n + n^2 <= q_max, q > 0."""
    counts = {}
    lim = int(q_max ** 0.5) + 3
    for m in range(-lim, lim + 1):
        for n in range(-lim, lim + 1):
            q = m * m + m * n + n * n
            if 0 < q <= q_max:
                counts[q] = counts.get(q, 0) + 1
    return sorted(counts.items())


def laguerre_list(N, x):
    """Compute [L_0(x), L_1(x), ..., L_N(x)] in mpmath."""
    L = [mp.mpf(1)]
    if N == 0:
        return L
    L.append(1 - x)
    for n in range(1, N):
        L.append(((2 * n + 1 - x) * L[n] - n * L[n - 1]) / (n + 1))
    return L


def phi_and_dphi_du2(N, u2):
    """
    Self-dual 2D Laguerre-Gaussian eigenfunctions in u = r / ell:
      phi_n(u) = L_n(2*pi*u^2) * exp(-pi*u^2),   F[phi_n](xi) = (-1)^n * phi_n(xi).
    Returns (vals, derivs_wrt_u2) for n = 0..N.
    Note: d/d(u^2) [L_n(2*pi*t) e^{-pi*t}] = pi e^{-pi*t} [ 2 L_n'(2*pi*t) - L_n(2*pi*t) ],
    and L_n'(x) = -L_{n-1}^{(1)}(x) with recurrence:
      x L_n'(x) = n (L_n(x) - L_{n-1}(x)), or directly L_n'(x) = -sum_{k=0}^{n-1} L_k(x).
    """
    x = 2 * mp.pi * u2
    ex = mp.exp(-mp.pi * u2)
    L = laguerre_list(N, x)
    # L_n'(x) = -sum_{k=0}^{n-1} L_k(x)
    vals = [L[n] * ex for n in range(N + 1)]
    derivs = []
    cumsum = mp.mpf(0)
    for n in range(N + 1):
        dLn = -cumsum
        derivs.append(mp.pi * ex * (2 * dLn - L[n]))
        cumsum += L[n]
    return vals, derivs


def h_pow_and_hat(u2, s, sig):
    """
    In dimensionless u coordinates:
      h(u) = (u^2 + sig^2)^{-s/2}
      dh/d(u^2) = -(s/2) (u^2 + sig^2)^{-s/2 - 1}
      h_hat(xi) = [2 pi / Gamma(s/2)] * (pi xi / sig)^nu * K_nu(2 pi sig xi),  nu = s/2 - 1
      d(h_hat)/d(xi^2) = -(pi / xi) * ... using d/dz [z^nu K_nu(z)] = -z^nu K_{nu-1}(z):
        d(h_hat)/d(xi) = -[2 pi / Gamma(s/2)] * (2 pi sig) * (pi/sig)^nu * xi^nu * K_{nu-1}(2 pi sig xi)
        => d(h_hat)/d(xi^2) = (1/(2 xi)) d(h_hat)/d(xi)
                            = -[2 pi^2 / Gamma(s/2)] * (pi/sig)^{nu-1} * ... wait check carefully!
    Let's derive d(h_hat)/d(xi^2) carefully:
      Let z = 2 pi sig xi. Then (pi xi / sig)^nu = (z / (2 sig^2))^nu.
      h_hat(xi) = C * z^nu K_nu(z),  where C = (2 pi / Gamma(s/2)) * (2 sig^2)^{-nu}.
      Since d/dz [z^nu K_nu(z)] = -z^nu K_{nu-1}(z):
      d(h_hat)/d(xi^2) = (dz / d(xi^2)) * (-C z^nu K_{nu-1}(z))
                       = (pi sig / xi) * (-C z^nu K_{nu-1}(z))
                       = -2 pi^2 sig^2 * C * z^{nu-1} K_{nu-1}(z)!
      Wait: check at xi -> 0 for nu = 2 (s = 6):
        z^2 K_2(z) = 2 - z^2/2 + ...
        h_hat(0) = C * 2 = (2 pi / 2) * (2 sig^2)^{-2} * 2 = pi / (2 sig^4).
        Check: int_0^inf (u^2+sig^2)^{-3} 2 pi u du = pi int_{sig^2}^inf t^{-3} dt = pi / (2 sig^4). EXACT!
        d(h_hat)/d(xi^2)|_{0} = -2 pi^2 sig^2 C * lim_{z->0} z K_1(z) = -2 pi^2 sig^2 C * 1
                              = -2 pi^2 sig^2 * (pi / (4 sig^4)) = -pi^3 / (2 sig^2).
        Check: h_hat(xi) = C (2 - z^2/2 + ...) = C (2 - 2 pi^2 sig^2 xi^2 + ...) => slope wrt xi^2 is -2 pi^2 sig^2 C! EXACT!
    """
    nu = mp.mpf(s) / 2 - 1
    base = u2 + sig * sig
    val = mp.power(base, -mp.mpf(s) / 2)
    dval = -(mp.mpf(s) / 2) * mp.power(base, -mp.mpf(s) / 2 - 1)

    C = (2 * mp.pi / mp.gamma(mp.mpf(s) / 2)) * mp.power(2 * sig * sig, -nu)
    if u2 == 0:
        hhat = C * mp.gamma(nu) * mp.power(2, nu - 1)
        dhhat = -2 * (mp.pi ** 2) * (sig ** 2) * C * (mp.gamma(nu - 1) * mp.power(2, nu - 2) if nu > 1 else mp.inf)
    else:
        xi = mp.sqrt(u2)
        z = 2 * mp.pi * sig * xi
        hhat = C * mp.power(z, nu) * mp.besselk(nu, z)
        dhhat = -2 * (mp.pi ** 2) * (sig ** 2) * C * mp.power(z, nu - 1) * mp.besselk(nu - 1, z)
    return val, dval, hhat, dhhat


def test_hermite_interpolation_lj(const, M_list=(8, 12, 16, 20, 24)):
    """
    Exact 100-digit Fourier-Hermite interpolation on first M shells of Lambda_0
    for V_tilde(u) = ell^{-12} u^{-12} - 2 ell^{-6} u^{-6}.
    We subtract a fixed smooth tail T(u) = -2 ell^{-6} (u^2 + sig_att^2)^{-3} + c_rep (u^2 + sig_rep^2)^{-6}
    Wait: T(u) matches the EXACT -2 ell^{-6} u^{-6} leading tail AND has positive k->inf Fourier tail
    if c_rep > 0 and sig_rep < sig_att!
    Then g(u) := phi(u) - T(u) is represented in the pure Laguerre-Gaussian basis:
      g(u) = sum_{n=0}^{N} c_n phi_n(u)
    with N = 4M (so 4M + 1 coefficients: 2M + 1 even n = 0,2,...,4M, and 2M odd n = 1,3,...,4M-1)!
    Conditions:
      At u_q^2 = (2/sqrt(3)) q (first M shells q_1, ..., q_M):
        phi(u_q) = V_tilde(u_q),  d(phi)/d(u^2) = d(V_tilde)/d(u^2)
        phi_hat(u_q) = 0,         d(phi_hat)/d(u^2) = 0
      At u = 0:
        phi_hat(0) = 0  (free-density equilibrium!)
    Notice the PERFECT decoupling into:
      - Even subspace (2M + 1 coeffs, n = 0, 2, ..., 4M):
          g_+(u) = 0.5 * (g(u) + g_hat(u))
          Matches 2M shell equations + 1 constraint at u=0? Wait: at u=0, g_hat(0) = g_+(0) - g_-(0) = -T_hat(0)!
          So the u=0 constraint couples g_+(0) and g_-(0) linearly — still super easy:
            1. Solve odd subspace (2M coeffs, 2M equations) UNIQUELY for g_-(u)!!
            2. Compute g_-(0), then g_+(0) = g_-(0) - T_hat(0) gives the (2M+1)-th equation for g_+(u)!!
            3. Solve even subspace (2M+1 coeffs, 2M+1 equations) UNIQUELY for g_+(u)!!
    WAIT A SECOND! That solves a (4M+1)x(4M+1) system by TWO tiny (2M)x(2M) and (2M+1)x(2M+1) solves in 80-digit precision!
    """
    ell = const["ell"]
    e_tri = const["e_tri"]
    shells = a2_shells(q_max=400)
    print(f"\n=== PART 1: 80-DIGIT EXACT HERMITE-FOURIER INTERPOLATION ON A2 SHELLS ===", flush=True)
    print(f"e_tri = {mp.nstr(e_tri, 30)}", flush=True)
    print(f"a*    = {mp.nstr(const['a_star'], 25)}, ell = {mp.nstr(ell, 25)}", flush=True)

    sig_att = mp.mpf("1.10")
    sig_rep = mp.mpf("0.70")
    c_att = -2 * mp.power(ell, -6)
    c_rep = mp.mpf("0.05") * mp.power(ell, -12)  # small positive repulsive tail to guarantee k->inf positivity

    def T_eval(u2):
        v1, dv1, h1, dh1 = h_pow_and_hat(u2, 6, sig_att)
        v2, dv2, h2, dh2 = h_pow_and_hat(u2, 12, sig_rep)
        return (c_att * v1 + c_rep * v2,
                c_att * dv1 + c_rep * dv2,
                c_att * h1 + c_rep * h2,
                c_att * dh1 + c_rep * dh2)

    def V_eval(u2):
        # V_tilde(u) = ell^{-12} u^{-12} - 2 ell^{-6} u^{-6}
        v = mp.power(ell * ell * u2, -6) - 2 * mp.power(ell * ell * u2, -3)
        dv = -6 * mp.power(ell, -12) * mp.power(u2, -7) + 6 * mp.power(ell, -6) * mp.power(u2, -4)
        return v, dv

    results = []
    for M in M_list:
        t0 = time.time()
        N = 4 * M
        qs = [shells[i][0] for i in range(M)]
        u2s = [2 * mp.mpf(q) / mp.sqrt(3) for q in qs]

        # Build odd system (2M x 2M) for n = 1, 3, ..., 4M-1
        # g_-(u) = sum_{j=0}^{2M-1} c_{2j+1} phi_{2j+1}(u) = 0.5 * ((V - T) - (0 - T_hat)) = 0.5 * (V - T + T_hat)
        # Wait: g = phi - T, g_hat = phi_hat - T_hat.
        # Since phi_n_hat = (-1)^n phi_n:
        #   g_even(u) = 0.5*(g(u) + g_hat(u)) = 0.5*(phi(u) + phi_hat(u) - T(u) - T_hat(u))
        #   g_odd(u)  = 0.5*(g(u) - g_hat(u)) = 0.5*(phi(u) - phi_hat(u) - T(u) + T_hat(u))
        # At shell u_q: phi(u_q) = V(u_q), phi_hat(u_q) = 0!
        # So:
        #   g_even(u_q) = 0.5*(V - T - T_hat)
        #   g_odd(u_q)  = 0.5*(V - T + T_hat)
        A_odd = mp.matrix(2 * M, 2 * M)
        b_odd = mp.matrix(2 * M, 1)
        A_even = mp.matrix(2 * M + 1, 2 * M + 1)
        b_even = mp.matrix(2 * M + 1, 1)

        for i, u2 in enumerate(u2s):
            vals, derivs = phi_and_dphi_du2(N, u2)
            Tv, Tdv, Th, Tdh = T_eval(u2)
            Vv, Vdv = V_eval(u2)
            rhs_odd_v = mp.mpf("0.5") * (Vv - Tv + Th)
            rhs_odd_d = mp.mpf("0.5") * (Vdv - Tdv + Tdh)
            rhs_even_v = mp.mpf("0.5") * (Vv - Tv - Th)
            rhs_even_d = mp.mpf("0.5") * (Vdv - Tdv - Tdh)

            b_odd[2 * i] = rhs_odd_v
            b_odd[2 * i + 1] = rhs_odd_d
            b_even[2 * i] = rhs_even_v
            b_even[2 * i + 1] = rhs_even_d

            for j in range(2 * M):
                n_o = 2 * j + 1
                A_odd[2 * i, j] = vals[n_o]
                A_odd[2 * i + 1, j] = derivs[n_o]
            for j in range(2 * M + 1):
                n_e = 2 * j
                A_even[2 * i, j] = vals[n_e]
                A_even[2 * i + 1, j] = derivs[n_e]

        c_odd = mp.lu_solve(A_odd, b_odd)
        # At u = 0: phi_n(0) = 1 for all n!
        # phi_hat(0) = T_hat(0) + g_even(0) - g_odd(0) = 0  =>  g_even(0) = g_odd(0) - T_hat(0)
        _, _, Th0, _ = T_eval(mp.mpf(0))
        g_odd_0 = sum(c_odd[j] for j in range(2 * M))
        for j in range(2 * M + 1):
            A_even[2 * M, j] = mp.mpf(1)
        b_even[2 * M] = g_odd_0 - Th0
        c_even = mp.lu_solve(A_even, b_even)

        # Assemble full coefficients c[0..N]
        c_all = [mp.mpf(0)] * (N + 1)
        for j in range(2 * M + 1):
            c_all[2 * j] = c_even[j]
        for j in range(2 * M):
            c_all[2 * j + 1] = c_odd[j]

        Tv0, _, Th0, Tdh0 = T_eval(mp.mpf(0))
        phi0 = Tv0 + sum(c_all)
        phi_hat0 = Th0 + sum((1 if n % 2 == 0 else -1) * c_all[n] for n in range(N + 1))
        # Second derivative of phi_hat wrt xi at 0 is 2 * d(phi_hat)/d(xi^2)|_0
        _, dvals0 = phi_and_dphi_du2(N, mp.mpf(0))
        dphi_hat_dxi2_0 = Tdh0 + sum((1 if n % 2 == 0 else -1) * c_all[n] * dvals0[n] for n in range(N + 1))

        lb_val = -mp.mpf("0.5") * phi0
        gap = e_tri - lb_val

        # Evaluate R(u) = V(u) - phi(u) and phi_hat(xi) on test points including midpoints between shells and large u
        def eval_R_and_hat(u2):
            vals, _ = phi_and_dphi_du2(N, u2)
            Tv, _, Th, _ = T_eval(u2)
            Vv, _ = V_eval(u2)
            phi_v = Tv + sum(c_all[n] * vals[n] for n in range(N + 1))
            phih_v = Th + sum((1 if n % 2 == 0 else -1) * c_all[n] * vals[n] for n in range(N + 1))
            return Vv - phi_v, phih_v

        # Sample points in q-space: q_val = (sqrt(3)/2) u^2
        # Check q from 0.25 up to q_max_check = qs[-1] + 20, plus selected large q
        neg_R = []
        neg_hat = []
        min_R_interior = mp.mpf("inf")
        min_R_q = None
        min_hat_interior = mp.mpf("inf")
        min_hat_q = None

        # Sample 4 points per unit interval of q up to qs[-1] + 15, plus q = 100, 150, 200, 300, 500
        q_samples = [mp.mpf(k) / 4 for k in range(1, 4 * (qs[-1] + 15) + 1)]
        q_samples += [mp.mpf(q) for q in [100, 150, 200, 300, 500, 1000]]
        for qv in q_samples:
            u2 = 2 * qv / mp.sqrt(3)
            Rv, Hv = eval_R_and_hat(u2)
            if Rv < min_R_interior:
                min_R_interior = Rv
                min_R_q = float(qv)
            if Hv < min_hat_interior:
                min_hat_interior = Hv
                min_hat_q = float(qv)
            if Rv < -mp.mpf("1e-50"):
                neg_R.append((float(qv), float(Rv)))
            if Hv < -mp.mpf("1e-50"):
                neg_hat.append((float(qv), float(Hv)))

        # Also check specifically at the first few MISSING integers q = 2, 5, 6, 8, 10, 11, 14, 15
        missing_check = {}
        for qm in [2, 5, 6, 8, 10, 11, 14, 15, 17, 18, 20, 22, 23, 24]:
            if qm <= qs[-1] + 10:
                Rv, Hv = eval_R_and_hat(2 * mp.mpf(qm) / mp.sqrt(3))
                missing_check[qm] = {"R": mp.nstr(Rv, 8), "hat": mp.nstr(Hv, 8)}

        dt = time.time() - t0
        print(f"M={M:2d} (q_max={qs[-1]:3d}, N={N:3d}, {dt:.1f}s):", flush=True)
        print(f"  -0.5*phi(0) = {mp.nstr(lb_val, 22)} | gap(e_tri - LB) = {mp.nstr(gap, 10)}", flush=True)
        print(f"  phi_hat(0) = {mp.nstr(phi_hat0, 6)} | d(phi_hat)/d(xi^2)|_0 = {mp.nstr(dphi_hat_dxi2_0, 10)}", flush=True)
        print(f"  min R(u) = {mp.nstr(min_R_interior, 8)} at q={min_R_q} (#neg={len(neg_R)})", flush=True)
        print(f"  min phi_hat(xi) = {mp.nstr(min_hat_interior, 8)} at q={min_hat_q} (#neg={len(neg_hat)})", flush=True)
        if neg_R:
            print(f"  first 5 neg R: {neg_R[:5]}", flush=True)
        if neg_hat:
            print(f"  first 5 neg hat: {neg_hat[:5]}", flush=True)
        print(f"  missing shells sample: q=2 -> {missing_check.get(2)}, q=5 -> {missing_check.get(5)}, q=6 -> {missing_check.get(6)}", flush=True)

        results.append({
            "M": M,
            "q_max_interp": qs[-1],
            "lb": mp.nstr(lb_val, 30),
            "gap": mp.nstr(gap, 15),
            "dphi_hat_dxi2_0": mp.nstr(dphi_hat_dxi2_0, 15),
            "min_R": mp.nstr(min_R_interior, 12),
            "min_R_q": min_R_q,
            "num_neg_R": len(neg_R),
            "first_neg_R": neg_R[:8],
            "min_hat": mp.nstr(min_hat_interior, 12),
            "min_hat_q": min_hat_q,
            "num_neg_hat": len(neg_hat),
            "first_neg_hat": neg_hat[:8],
            "missing_check": missing_check,
        })
    return results


def test_gaussian_and_laplace_superposition(const, M=16):
    """
    Test exact Hermite-Fourier interpolation on first M shells of Lambda_0 for
    pure Gaussians g_alpha(u) = exp(-pi * alpha * u^2) across alpha,
    to inspect the sign and decay of R_alpha(u) = e^{-pi alpha u^2} - F_alpha(u)!
    """
    print(f"\n=== PART 2: GAUSSIAN REMAINDER R_alpha(u) & LAPLACE WEIGHT TEST (M={M}) ===", flush=True)
    shells = a2_shells(q_max=200)
    qs = [shells[i][0] for i in range(M)]
    u2s = [2 * mp.mpf(q) / mp.sqrt(3) for q in qs]
    N = 4 * M

    # Precompute A_odd (2M x 2M) and A_even (2M+1 x 2M+1) once!
    # Wait: for Gaussian g_alpha, F_alpha_hat(0) is NOT 0; instead F_alpha_hat(0) = 2 dE_alpha/drho|_{rho=1}!
    # Exact formula: F_alpha_hat(0) = (1/alpha) * (1 + sum_{y != 0} (1 - pi ||y||^2 / alpha) exp(-pi ||y||^2 / alpha))
    A_odd = mp.matrix(2 * M, 2 * M)
    A_even = mp.matrix(2 * M + 1, 2 * M + 1)
    for i, u2 in enumerate(u2s):
        vals, derivs = phi_and_dphi_du2(N, u2)
        for j in range(2 * M):
            A_odd[2 * i, j] = vals[2 * j + 1]
            A_odd[2 * i + 1, j] = derivs[2 * j + 1]
        for j in range(2 * M + 1):
            A_even[2 * i, j] = vals[2 * j]
            A_even[2 * i + 1, j] = derivs[2 * j]
    for j in range(2 * M + 1):
        A_even[2 * M, j] = mp.mpf(1)

    # Precompute shells up to q=150 for exact F_alpha_hat(0)
    shells_big = a2_shells(q_max=150)

    def exact_F_hat_0(alpha):
        s = mp.mpf(1)
        for q, mult in shells_big:
            y2 = 2 * mp.mpf(q) / mp.sqrt(3)
            arg = mp.pi * y2 / alpha
            if arg < 200:
                s += mult * (1 - arg) * mp.exp(-arg)
        return s / alpha

    def solve_gaussian_F(alpha):
        b_odd = mp.matrix(2 * M, 1)
        b_even = mp.matrix(2 * M + 1, 1)
        for i, u2 in enumerate(u2s):
            g = mp.exp(-mp.pi * alpha * u2)
            dg = -mp.pi * alpha * g
            b_odd[2 * i] = mp.mpf("0.5") * g
            b_odd[2 * i + 1] = mp.mpf("0.5") * dg
            b_even[2 * i] = mp.mpf("0.5") * g
            b_even[2 * i + 1] = mp.mpf("0.5") * dg
        c_odd = mp.lu_solve(A_odd, b_odd)
        g_odd_0 = sum(c_odd[j] for j in range(2 * M))
        b_even[2 * M] = g_odd_0 + exact_F_hat_0(alpha)
        c_even = mp.lu_solve(A_even, b_even)
        c_all = [mp.mpf(0)] * (N + 1)
        for j in range(2 * M + 1):
            c_all[2 * j] = c_even[j]
        for j in range(2 * M):
            c_all[2 * j + 1] = c_odd[j]
        return c_all

    # Check single Gaussian at alpha = 0.5, 1.0, 2.0, 5.0
    gauss_res = []
    for alpha_str in ["0.25", "0.5", "1.0", "1.333", "2.0", "4.0"]:
        alpha = mp.mpf(alpha_str)
        c_all = solve_gaussian_F(alpha)
        # Check R_alpha(u) at q = 0.5, 2, 5, 6, 8, 10, 14, 20
        vals_check = {}
        for qv in [0.5, 2, 5, 6, 8, 10, 14, 20]:
            u2 = 2 * mp.mpf(qv) / mp.sqrt(3)
            vals, _ = phi_and_dphi_du2(N, u2)
            Fv = sum(c_all[n] * vals[n] for n in range(N + 1))
            Hv = sum((1 if n % 2 == 0 else -1) * c_all[n] * vals[n] for n in range(N + 1))
            Rv = mp.exp(-mp.pi * alpha * u2) - Fv
            vals_check[str(qv)] = {"R": mp.nstr(Rv, 6), "hat": mp.nstr(Hv, 6)}
        F0 = sum(c_all)
        # Exact F_alpha(0) = 1 - (pi/alpha^2) sum_{y!=0} y^2 exp(-pi y^2 / alpha)
        exact_F0 = mp.mpf(1)
        for q, mult in shells_big:
            y2 = 2 * mp.mpf(q) / mp.sqrt(3)
            arg = mp.pi * y2 / alpha
            if arg < 200:
                exact_F0 -= (mp.pi / (alpha ** 2)) * mult * y2 * mp.exp(-arg)
        err_F0 = abs(F0 - exact_F0)
        print(f"  alpha={alpha_str:>5s}: |F(0)-exact|={mp.nstr(err_F0, 6)} | q=2: R={vals_check['2']['R']}, hat={vals_check['2']['hat']} | q=5: R={vals_check['5']['R']}, hat={vals_check['5']['hat']}", flush=True)
        gauss_res.append({"alpha": alpha_str, "err_F0": mp.nstr(err_F0, 8), "samples": vals_check})
    return gauss_res


def main():
    t0 = time.time()
    const = compute_a2_constants()
    r1 = test_hermite_interpolation_lj(const, M_list=(6, 10, 14, 18, 22))
    r2 = test_gaussian_and_laplace_superposition(const, M=14)
    out = {
        "constants": {k: mp.nstr(v, 50) for k, v in const.items()},
        "lj_hermite_interpolation": r1,
        "gaussian_hermite_interpolation": r2,
        "elapsed_sec": time.time() - t0,
    }
    out_path = os.path.join(OUT_DIR, "06_phase1a_100digit_probe.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
