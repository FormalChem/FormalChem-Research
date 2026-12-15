#!/usr/bin/env python3
"""
Phase 1A Script 19: ZERO-ORACLE OUTWARD-ROUNDED INTERVAL ARITHMETIC (186-bit mpmath.iv)
VERIFIER FOR THE MODULO-36 ATOMIC CERTIFICATE OF 2D UNTRUNCATED PHYSICAL (12,6) LJ.

Zero special-function oracles (`mp.zeta`, `mp.expint`, `mp.besselk`, `mp.euler`):
  1. Outward-rounded 186-bit interval certification of ALL constants:
     Z_A2(6), Z_A2(12), a*, ell^2, e_tri, C_pos, C_neg (via exact closed forms +
     Apery alternating series + Euler-Maclaurin alternating bracketing), P_j, Q_n, D_n,
     R, R0, (I-R)^{-1}, (I+R)^{-1}, W_{j,*}, Psi operator norms, curvature envelopes.
  2. Exact Schur-complement / Neumann-series contraction on ell^1(T; R^2) with
     automated assertions against all hardcoded rationals in `LJMod36AtomicCert.lean`.
  3. Rigorous interval covering of EVERY real s in (0, 14.5]:
     - s in (0, 0.04]: outward-rounded bounds on J_H'(s) >= 44 > 2*M0 and J_R(s) > M0.
     - s in [0.04, 14.5]: 14 half-cells covered via adaptive MVT + 2nd-derivative boxes.
  4. Unbounded tail certification on [14.5, 23] and [23, +inf) via log-concavity
     of the periodic sine-product barrier (`sine_sq_factor_log_concave` in Lean 4)
     evaluated at exact cell midpoints and shells.
  5. Finite-block check of -0.5 * f_tilde(0) vs e_tri (agreeing to ~10^-19);
     independently cross-certified by zero-mpmath 200-bit dyadic script 23.
"""
from decimal import Context, ROUND_CEILING, ROUND_FLOOR
from importlib import import_module
from pathlib import Path
import json
import math
import os
import time
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 55
mp.iv.dps = 55  # ~182 bits outward-rounded interval arithmetic (zero special-function oracles!)

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)

I_RES = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
F_NODES = [1, 3, 4, 7, 9, 12, 13, 16, 19, 21]
L_NODES = [0] + F_NODES
T0_NODES = [25, 27, 28, 31, 36, 37, 39, 40, 43, 45, 48, 49, 52, 55, 57]

iv = mp.iv
b_iv = iv.sqrt(3) / 2
B_iv = iv.mpf(4) / 3
h_iv = iv.mpf(17) / 50
H_iv = iv.mpf(27) / 50
eta_iv = H_iv - h_iv
kappa_iv = iv.pi / 36
t_iv = [iv.mpf(j) / 18 for j in range(16)]


def iv_upper(x):
    return x.b


def iv_lower(x):
    return x.a


def iv_abs_upper(x):
    return abs(x).b


def exact_lift(value):
    # mpmath.iv accepts a binary mpf as a singleton, including guard bits.
    enclosure = iv.mpf(value)
    assert enclosure._mpi_ == (value._mpf_, value._mpf_)
    return enclosure


def endpoint_fraction(raw):
    sign, mantissa, exponent, bit_count = raw
    if bit_count < 0:
        raise ArithmeticError("nonfinite certificate endpoint")
    numerator = -mantissa if sign else mantissa
    return Fraction(numerator << max(0, exponent), 1 << max(0, -exponent))


def endpoints(x):
    return tuple(map(endpoint_fraction, x._mpi_))


def float_up(x):
    exact = endpoint_fraction(x._mpi_[1])
    v = float(exact)
    while Fraction.from_float(v) < exact:
        v = math.nextafter(v, math.inf)
    assert Fraction.from_float(v) >= exact
    return v


def float_down(x):
    exact = endpoint_fraction(x._mpi_[0])
    v = float(exact)
    while Fraction.from_float(v) > exact:
        v = math.nextafter(v, -math.inf)
    assert Fraction.from_float(v) <= exact
    return v


def decimal_up(x):
    hi = endpoint_fraction(x._mpi_[1])
    s = str(Context(prec=35, rounding=ROUND_CEILING).divide(hi.numerator, hi.denominator))
    assert Fraction(s) >= hi
    return s


def decimal_down(x):
    lo = endpoint_fraction(x._mpi_[0])
    s = str(Context(prec=35, rounding=ROUND_FLOOR).divide(lo.numerator, lo.denominator))
    assert Fraction(s) <= lo
    return s


def decimal_enclosure(x):
    return [decimal_down(x), decimal_up(x)]


def display(x, digits):
    # Diagnostic printing only. Certificate bounds are serialized separately.
    return mp.nstr(mp.mpf(x.mid), digits)


def _bernoulli_even(max_k):
    """Exact rational even Bernoulli numbers B_{2k} via Akiyama-Tanigawa."""
    A, B = [], {}
    for m in range(2 * max_k + 1):
        A.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        if m >= 2 and m % 2 == 0:
            B[m] = A[0]
    return B


B_EVEN_Q = _bernoulli_even(20)


def frac_iv(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def zeta3_zero_oracle_iv(K=90):
    """Exact Apery alternating series for zeta(3) = 5/2 * sum_{k>=1} (-1)^{k-1}/(k^3 C(2k,k))."""
    s = iv.mpf(0)
    for k in range(1, K + 1):
        term = iv.mpf(1) / (iv.mpf(k) ** 3 * iv.mpf(math.comb(2 * k, k)))
        s = s + term if (k % 2 == 1) else s - term
    rem = iv.mpf(1) / (iv.mpf(K + 1) ** 3 * iv.mpf(math.comb(2 * (K + 1), K + 1)))
    encl = iv.mpf([iv_lower(s), iv_upper(s + rem)]) if (K % 2 == 0) else iv.mpf([iv_lower(s - rem), iv_upper(s)])
    return (iv.mpf(5) / iv.mpf(2)) * encl


def hurwitz_3a_6_zero_oracle_iv(a, M=80, p=12):
    """
    Zero-oracle outward-rounded enclosure of sum_{n>=0} (3n + a)^{-6} (a in {1, 2})
    via exact Euler-Maclaurin alternating bracketing (completely monotone summand).
    """
    s = iv.mpf(0)
    for n in range(M):
        s += iv.mpf(1) / (iv.mpf(3 * n + a) ** 6)
    u = iv.mpf(3 * M + a)
    cur = s + iv.mpf(1) / (iv.mpf(15) * (u ** 5)) + iv.mpf(1) / (iv.mpf(2) * (u ** 6))
    for k in range(1, p + 1):
        coeff = B_EVEN_Q[2 * k] * Fraction(math.factorial(4 + 2 * k), 120 * math.factorial(2 * k)) * (3 ** (2 * k - 1))
        term = frac_iv(coeff) / (u ** (5 + 2 * k))
        if k < p:
            cur += term
        else:
            nxt = cur + term
            return iv.mpf([min(iv_lower(cur), iv_lower(nxt)), max(iv_upper(cur), iv_upper(nxt))])


def euler_gamma_zero_oracle_iv(N=100, p=18):
    """Zero-oracle outward-rounded enclosure of Euler-Mascheroni gamma via Euler-Maclaurin bracketing."""
    s = iv.mpf(0)
    for n in range(1, N):
        s += iv.mpf(1) / iv.mpf(n)
    cur = s - iv.log(iv.mpf(N)) + iv.mpf(1) / iv.mpf(2 * N)
    for k in range(1, p + 1):
        term = frac_iv(B_EVEN_Q[2 * k] / Fraction(2 * k, 1)) / (iv.mpf(N) ** (2 * k))
        if k < p:
            cur += term
        else:
            nxt = cur + term
            return iv.mpf([min(iv_lower(cur), iv_lower(nxt)), max(iv_upper(cur), iv_upper(nxt))])


GAMMA_IV = euler_gamma_zero_oracle_iv()
H_NUM_IV = [iv.mpf(0)]
for _i in range(1, 10):
    H_NUM_IV.append(H_NUM_IV[-1] + iv.mpf(1) / iv.mpf(_i))


def compute_constants_iv():
    """
    Compute 100% ZERO-ORACLE outward-rounded interval enclosures for
    Z_A2(6), Z_A2(12), a*, ell^2, e_tri, C_pos, C_neg using ONLY pure iv.mpf arithmetic:
      - zeta(6)      = pi^6 / 945 (exact closed form)
      - L(3, chi_-3) = 4 pi^3 / (81 sqrt(3)) (exact closed form)
      - zeta(3)      = Apery exact alternating series (K=90, width < 1e-53)
      - L(6, chi_-3) = Euler-Maclaurin exact alternating bracketing (M=80, p=12, width < 1e-49)
    """
    z3_iv = zeta3_zero_oracle_iv()
    z6_iv = (iv.pi ** 6) / iv.mpf(945)
    L3_iv = (iv.mpf(4) * (iv.pi ** 3)) / (iv.mpf(81) * iv.sqrt(3))
    L6_iv = hurwitz_3a_6_zero_oracle_iv(1) - hurwitz_3a_6_zero_oracle_iv(2)

    Z6_iv = iv.mpf(6) * z3_iv * L3_iv
    Z12_iv = iv.mpf(6) * z6_iv * L6_iv
    a_star_iv = (Z12_iv / Z6_iv) ** (iv.mpf(1) / 6)
    ell2_iv = b_iv * (a_star_iv ** 2)
    e_tri_iv = -(Z6_iv ** 2) / (2 * Z12_iv)
    C_pos_iv = (iv.pi ** 6) / (120 * (ell2_iv ** 6))
    C_neg_iv = (iv.pi ** 3) / (ell2_iv ** 3)
    return {
        "Z6": Z6_iv, "Z12": Z12_iv, "a_star": a_star_iv, "ell2": ell2_iv,
        "e_tri": e_tri_iv, "C_pos": C_pos_iv, "C_neg": C_neg_iv,
    }


def compute_P_and_QD_iv():
    """Rigorous interval enclosures of P_j (-15..15), Q_n, D_n."""
    poly = {0: iv.mpc(1, 0)}
    for a in I_RES:
        ang = 2 * kappa_iv * a
        ph = iv.mpc(iv.cos(ang), iv.sin(ang))
        phc = iv.mpc(iv.cos(ang), -iv.sin(ang))
        fac = {1: -phc, 0: iv.mpc(2, 0), -1: -ph}
        new_poly = {}
        for d1, v1 in poly.items():
            for d2, v2 in fac.items():
                new_poly[d1 + d2] = new_poly.get(d1 + d2, iv.mpc(0, 0)) + v1 * v2
        poly = new_poly

    Q_iv, D_iv = {}, {}
    for n in I_RES:
        Q = 4 * (kappa_iv ** 2)
        D = iv.mpf(0)
        for a in I_RES:
            if a == n:
                continue
            ang = kappa_iv * (n - a)
            Q *= (2 * iv.sin(ang)) ** 2
            D += 2 * kappa_iv * (iv.cos(ang) / iv.sin(ang))
        Q_iv[n] = Q
        D_iv[n] = D
    return poly, Q_iv, D_iv


def build_atoms_and_W_iv(P_iv):
    V = [(1 if j == 0 else 2) * P_iv[j] for j in range(16)]
    Mc, Md = {}, {}
    for n in L_NODES:
        col_c, col_d = [], []
        for j in range(16):
            bj = 1 if j == 0 else 2
            sc = iv.mpc(0, 0)
            sd = iv.mpc(0, 0)
            for l in range(j + 1, 16):
                ang = iv.pi * (t_iv[l] - t_iv[j]) * n
                ph = iv.mpc(iv.cos(ang), iv.sin(ang))
                sc += (l - j) * P_iv[l] * ph
                sd += P_iv[l] * ph
            col_c.append(-4 * (kappa_iv ** 2) * bj * sc)
            col_d.append(iv.mpc(0, 1) * kappa_iv * bj * (P_iv[j] + 2 * sd))
        Mc[n] = col_c
        Md[n] = col_d

    # Rigorous interval variation bounds W_{j,c}, W_{j,d} from Eq (15)
    W_c = [iv.mpf(0)]
    W_d = [iv.mpf(0)]
    for j in range(1, 16):
        sc = iv.mpf(0)
        sd = iv.mpf(0)
        for l in range(j, 16):
            absP = abs(P_iv[l])
            sc += (iv.mpf(l - j) + iv.mpf("0.5")) * absP
            sd += absP
        W_c.append(2 * ((iv.pi / 18) ** 2) * sc)
        W_d.append((2 * iv.pi / 18) * sd)
    return V, Mc, Md, W_c, W_d


def fourier_wave_iv(k, v, t):
    denom = k * k + t * t
    Xk = B_iv / denom
    lam = iv.mpc(k / (b_iv * denom), t / (b_iv * denom))
    zeta = iv.mpc(-t * Xk, k * Xk - v)
    return Xk, lam, zeta


def certify_operator_norms_iv(V, Mc, Md, W_c, W_d, Q_iv, D_iv):
    """Independently certify EVERY operator norm in OpenAI Lemma 4.1 & Section 5 in 186-bit iv!"""
    def psi_j_n(j, n, k, v):
        t = t_iv[j]
        Xk, _, _ = fourier_wave_iv(k, v, t)
        ell = iv.sqrt(Xk)
        db = iv.pi * iv.sqrt(v * v + (B_iv - 2 * k * v) * Xk)
        Eb = iv.pi * (k * Xk - v)
        Qn = Q_iv[n % 36]
        Dn = D_iv[n % 36]
        return (1 + abs(Dn) + db) * ell * iv.exp(-Eb * n) / Qn

    # 1. Psi_{f, h, H}(W) -> ||B||
    g_f = [sum(psi_j_n(j, n, h_iv, H_iv) for n in F_NODES) for j in range(16)]
    B_c = sum(g_f[j] * W_c[j] for j in range(1, 16))
    B_d = sum(g_f[j] * W_d[j] for j in range(1, 16))
    norm_B = max(iv_upper(B_c), iv_upper(B_d))

    # 2. Psi_{T, H, h}(M) -> ||C||
    def g_T(k, v):
        out = []
        for j in range(16):
            t = t_iv[j]
            Xk, _, _ = fourier_wave_iv(k, v, t)
            Eb = iv.pi * (k * Xk - v)
            s_per = sum(psi_j_n(j, n, k, v) for n in T0_NODES)
            out.append(s_per / (1 - iv.exp(-36 * Eb)))
        return out

    g_TH = g_T(H_iv, h_iv)
    norm_C = iv.mpf(0)
    for n in L_NODES:
        val_c = sum(g_TH[j] * abs(Mc[n][j]) for j in range(16))
        val_d = sum(g_TH[j] * abs(Md[n][j]) for j in range(16))
        norm_C = max(norm_C, iv_upper(val_c), iv_upper(val_d))

    # 3. Psi_{T, h, h}(W) -> ||D|| and Psi_{T, h, h}(V) -> ||K_{T,V}||
    g_Th = g_T(h_iv, h_iv)
    norm_D = max(iv_upper(sum(g_Th[j] * W_c[j] for j in range(1, 16))),
                 iv_upper(sum(g_Th[j] * W_d[j] for j in range(1, 16))))
    norm_KTV = iv_upper(sum(g_Th[j] * abs(V[j]) for j in range(16)))

    # 4. Repetition norm ||A|| = (1 + pi*eta) / (e^{36 pi eta} - 1)
    norm_A = iv_upper((1 + iv.pi * eta_iv) / (iv.exp(36 * iv.pi * eta_iv) - 1))

    # 5. ||W|| = max(sum W_c, sum W_d)
    norm_W = max(iv_upper(sum(W_c)), iv_upper(sum(W_d)))

    # 6. Raw curvature envelopes L(s0), V_hat(s0), T(s0) at s0 in {0, 1, 2, 12, 14.5, 23}
    curv_env = {}
    for s0_str in ["0", "1", "2", "12", "14.5", "23"]:
        s0 = iv.mpf(s0_str)
        # Finite L columns (k=H, v=h): 0.5 * ([da^2 e^{-s0 Ea}, M] + [db^2 ell e^{-s0 Eb}, M])
        da_H = [iv.pi * iv.sqrt(t_iv[j] ** 2 + (H_iv - h_iv) ** 2) for j in range(16)]
        Ea_H = iv.pi * (H_iv - h_iv)
        db_H, ell_H, Eb_H = [], [], []
        for j in range(16):
            Xk, _, _ = fourier_wave_iv(H_iv, h_iv, t_iv[j])
            ell_H.append(iv.sqrt(Xk))
            db_H.append(iv.pi * iv.sqrt(h_iv ** 2 + (B_iv - 2 * H_iv * h_iv) * Xk))
            Eb_H.append(iv.pi * (H_iv * Xk - h_iv))
        max_dir_M = iv.mpf(0)
        max_hat_M = iv.mpf(0)
        for n in L_NODES:
            for col in (Mc[n], Md[n]):
                sd = sum((da_H[j] ** 2) * iv.exp(-s0 * Ea_H) * abs(col[j]) for j in range(16))
                sh = sum((db_H[j] ** 2) * ell_H[j] * iv.exp(-s0 * Eb_H[j]) * abs(col[j]) for j in range(16))
                max_dir_M = max(max_dir_M, iv_upper(sd))
                max_hat_M = max(max_hat_M, iv_upper(sh))
        L_s0 = iv.mpf("0.5") * (max_dir_M + max_hat_M)

        # Transformed constant column (k=h, v=h)
        s_V = iv.mpf(0)
        for j in range(16):
            Xk, _, _ = fourier_wave_iv(h_iv, h_iv, t_iv[j])
            ell_j = iv.sqrt(Xk)
            db_j = iv.pi * iv.sqrt(h_iv ** 2 + (B_iv - 2 * h_iv * h_iv) * Xk)
            Eb_j = iv.pi * (h_iv * Xk - h_iv)
            s_V += (db_j ** 2) * ell_j * iv.exp(-s0 * Eb_j) * abs(V[j])
        Vhat_s0 = iv_upper(iv.mpf("0.5") * s_V)

        # Tail T column (k=h, v=h): 0.5 * ||W|| * (da(5/6)^2 + db(t*)^2 * ell(t*) * e^{-s0 Eb(t*)})
        t_star = iv.mpf(0) if s0_str == "0" else iv.mpf(5) / 6
        Xk_s, _, _ = fourier_wave_iv(h_iv, h_iv, t_star)
        da_tail = iv.pi * iv.mpf(5) / 6
        db_tail = iv.pi * iv.sqrt(h_iv ** 2 + (B_iv - 2 * h_iv * h_iv) * Xk_s)
        Eb_tail = iv.pi * (h_iv * Xk_s - h_iv)
        if s0_str != "0":
            assert 2*Xk_s*iv.pi*h_iv*s0 > 3
        T_s0 = iv_upper(iv.mpf("0.5") * iv.mpf(norm_W) * (da_tail ** 2 + (db_tail ** 2) * iv.sqrt(Xk_s) * iv.exp(-s0 * Eb_tail)))

        curv_env[s0_str] = {"L": L_s0, "Vhat": Vhat_s0, "T": T_s0}

    return {
        "norm_B": norm_B, "norm_C": norm_C, "norm_D": norm_D, "norm_A": norm_A,
        "norm_KTV": norm_KTV, "norm_W": norm_W, "curv_env": curv_env
    }


def certify_matrix_inverse_iv(M_iv, M_approx_inv):
    """
    Rigorous Neumann-series certification of M^{-1} in 186-bit interval arithmetic!
    Given an approximate inverse B_0, compute E = I - B_0 M in iv arithmetic.
    If ||E||_1 = r < 1 strictly, then M is invertible and:
      ||M^{-1}||_1 <= ||B_0||_1 / (1 - r)
      and for any vector y_iv, M^{-1} y_iv lies in B_0 y_iv +- (||B_0||_1 / (1 - r)) * ||E||_1 * ||y_iv||_1 (componentwise!).
    Even sharper: exact residual r_vec = y_iv - M_iv x_0 => ||x - x_0||_1 <= (||B_0||_1 / (1 - r)) * ||r_vec||_1!
    """
    n = len(M_iv)
    # E = I - B_0 * M_iv
    col_sums_E = []
    col_sums_B0 = []
    B0 = [[exact_lift(M_approx_inv[r, k]) for k in range(n)] for r in range(n)]
    for c in range(n):
        sb = iv.mpf(0)
        se = iv.mpf(0)
        for r in range(n):
            sb += abs(B0[r][c])
            acc = iv.mpf(1) if r == c else iv.mpf(0)
            for k in range(n):
                acc -= B0[r][k] * M_iv[k][c]
            se += iv_abs_upper(acc)
        col_sums_B0.append(sb)
        col_sums_E.append(se)
    norm_B0 = max(s.b for s in col_sums_B0)
    norm_E = max(s.b for s in col_sums_E)
    assert norm_E < iv.mpf("1e-30"), f"Matrix inverse residual too large: {norm_E}"
    norm_inv = norm_B0 / (1 - norm_E)
    return norm_inv, norm_E


def positive_moment(x, m):
    """Integral from one to infinity of t^m exp(-x*t)."""
    p = total = iv.mpf(1)
    for r in range(1, m + 1):
        p = p * x / r
        total += p
    return iv.exp(-x) * math.factorial(m) * total / x**(m + 1)


def V_short_iv_jet(s, C_pos, C_neg):
    """Outward-rounded interval enclosure of V_short(s), V_short'(s), V_short''(s) for interval s > 0."""
    x = iv.pi * s / b_iv
    def int_tail(m):
        return positive_moment(x, m)
    c = iv.pi / b_iv
    v0 = C_pos * int_tail(5) - C_neg * int_tail(2)
    v1 = -c * (C_pos * int_tail(6) - C_neg * int_tail(3))
    v2 = (c ** 2) * (C_pos * int_tail(7) - C_neg * int_tail(4))
    return v0, v1, v2


def _expint_point_zero_oracle_iv(n, x_pt):
    """
    100% ZERO-ORACLE outward-rounded enclosure of E_n(x) for point interval x_pt >= 0
    using ONLY pure iv.mpf (+, -, *, /, exp, log):
      - x = 0 (n >= 2): exact 1 / (n - 1).
      - 0 < x <= 20: exact alternating power series with rigorous alternating remainder.
      - x > 20: exact Stieltjes continued fraction bracketing C_{2m}(x) < E_n(x) < C_{2m-1}(x).
    """
    x_hi = iv_upper(x_pt)
    if x_hi == 0:
        return iv.mpf(1) / iv.mpf(n - 1)
    if x_hi <= 20:
        K = max(n + 2, math.ceil(endpoint_fraction(x_hi._mpi_[1]) * 9 / 2) + 75)
        if K % 2 == 1:
            K += 1
        psi_n = H_NUM_IV[n - 1] - GAMMA_IV
        log_term = (((-x_pt) ** (n - 1)) / iv.mpf(math.factorial(n - 1))) * (psi_n - iv.log(x_pt))
        s = iv.mpf(0)
        xpow = iv.mpf(1)
        fact = 1
        for k in range(K + 1):
            if k != n - 1:
                term = xpow / (iv.mpf(k - n + 1) * iv.mpf(fact))
                s = s - term if (k % 2 == 0) else s + term
            xpow = xpow * x_pt
            fact *= (k + 1)
        rem = xpow / (iv.mpf(K + 1 - n + 1) * iv.mpf(fact))
        s_encl = iv.mpf([iv_lower(s), iv_upper(s + rem)])
        return log_term + s_encl
    else:
        m = 45
        def cf_eval(depth):
            val = iv.mpf(1) if depth % 2 == 0 else x_pt
            for d in range(depth - 1, 0, -1):
                if d % 2 == 1:
                    k = (d + 1) // 2
                    val = x_pt + iv.mpf(n + k - 1) / val
                else:
                    k = d // 2
                    val = iv.mpf(1) + iv.mpf(k) / val
            return iv.exp(-x_pt) / val
        c_even = cf_eval(2 * m)
        c_odd = cf_eval(2 * m - 1)
        return iv.mpf([min(iv_lower(c_even), iv_lower(c_odd)), max(iv_upper(c_even), iv_upper(c_odd))])


def expint_iv(n, x_iv):
    """
    100% ZERO-ORACLE outward-rounded interval enclosure of E_n(x) = int_1^inf t^{-n} e^{-x t} dt
    for x_iv = [a, b] subset [0, inf). Since E_n'(x) = -E_{n-1}(x) < 0, E_n is strictly decreasing:
      E_n([a, b]) subset [lower(E_n(b)), upper(E_n(a))].
    """
    ea = _expint_point_zero_oracle_iv(n, iv.mpf(iv_lower(x_iv)))
    if iv_lower(x_iv) == iv_upper(x_iv):
        return ea
    eb = _expint_point_zero_oracle_iv(n, iv.mpf(iv_upper(x_iv)))
    return iv.mpf([max(iv.mpf(0), iv_lower(eb)), iv_upper(ea)])


def W_short_iv_jet(s_iv, C_pos, C_neg):
    """Outward-rounded interval enclosure of W_short(s), W_short'(s), W_short''(s) for s_iv > 0."""
    x = iv.pi * s_iv / b_iv
    c = iv.pi / b_iv
    v0 = C_pos * expint_iv(6, x) - C_neg * expint_iv(3, x)
    v1 = -c * (C_pos * expint_iv(5, x) - C_neg * expint_iv(2, x))
    v2 = (c ** 2) * (C_pos * expint_iv(4, x) - C_neg * expint_iv(1, x)) if iv_lower(s_iv) > 0 else None
    return v0, v1, v2


def main():
    if not __debug__:
        raise RuntimeError("run without -O: certificate assertions are required")
    t0 = time.time()
    # Check the full source manifest before running either numerical proof.
    grammar = import_module("23_independent_dyadic_iv_crosscheck")
    source = grammar.lean_source(Path(__file__).resolve().parents[1] / "Lean" / "LJMod36AtomicCert.lean")
    print("=== 186-BIT INTERVAL ARITHMETIC PROOF VERIFIER (2D UNTRUNCATED (12,6) LJ ZERO GAP) ===", flush=True)
    const = compute_constants_iv()
    C_pos, C_neg = const["C_pos"], const["C_neg"]
    P_iv, Q_iv, D_iv = compute_P_and_QD_iv()
    V_iv, Mc_iv, Md_iv, W_c, W_d = build_atoms_and_W_iv(P_iv)

    # Step 1: Certify ALL operator norms & curvature envelopes independently in 186-bit iv!
    ops = certify_operator_norms_iv(V_iv, Mc_iv, Md_iv, W_c, W_d, Q_iv, D_iv)
    print(f"Step 1 (Self-contained 186-bit operator norms):", flush=True)
    print(f"  ||B||   <= {display(ops['norm_B'], 8)}", flush=True)
    print(f"  ||C||   <= {display(ops['norm_C'], 8)}", flush=True)
    print(f"  ||A||   <= {display(ops['norm_A'], 8)}", flush=True)
    print(f"  ||D||   <= {display(ops['norm_D'], 8)}", flush=True)
    print(f"  ||KTV|| <= {display(ops['norm_KTV'], 8)}", flush=True)
    print(f"  ||W||   <= {display(ops['norm_W'], 8)}", flush=True)
    for k_s in ["0", "1", "2", "12", "14.5", "23"]:
        ce = ops["curv_env"][k_s]
        print(f"  curv_env(s>={k_s:>4s}): L={display(ce['L'],6)}, Vhat={display(ce['Vhat'],6)}, T={display(ce['T'],6)}", flush=True)

    # Step 2: Build 20x20 R_iv and 20x3 R0_iv and certify (I - R)^{-1} and (I + R)^{-1}!
    def R_col_iv(S_atoms, k, v):
        out = []
        for n in F_NODES:
            Qn, Dn = Q_iv[n % 36], D_iv[n % 36]
            cs, ds = iv.mpf(0), iv.mpf(0)
            for j in range(16):
                _, lam, zeta = fourier_wave_iv(k, v, t_iv[j])
                # exp(i pi zeta n) = exp(-pi Im(zeta) n) * (cos(pi Re(zeta) n) + i sin(pi Re(zeta) n))
                ang = iv.pi * zeta.real * n
                ex = iv.exp(-iv.pi * zeta.imag * n)
                ez = iv.mpc(ex * iv.cos(ang), ex * iv.sin(ang))
                w = lam * ez * S_atoms[j]
                cs += (-w.real) / Qn
                fac = iv.mpc(Dn + iv.pi * zeta.imag, -iv.pi * zeta.real)
                ds += (fac * w).real / Qn
            out.append(cs)
            out.append(ds)
        return out

    R_iv = [[iv.mpf(0) for _ in range(20)] for _ in range(20)]
    for idx_n, n in enumerate(F_NODES):
        cc = R_col_iv(Mc_iv[n], H_iv, H_iv)
        cd = R_col_iv(Md_iv[n], H_iv, H_iv)
        for r in range(20):
            R_iv[r][2 * idx_n] = cc[r]
            R_iv[r][2 * idx_n + 1] = cd[r]

    R0_iv = [[iv.mpf(0) for _ in range(3)] for _ in range(20)]
    for ci, (Sc, kc) in enumerate([(Mc_iv[0], H_iv), (Md_iv[0], H_iv), (V_iv, h_iv)]):
        col = R_col_iv(Sc, kc, H_iv)
        for r in range(20):
            R0_iv[r][ci] = col[r]

    # Midpoint matrix inverses in 50-digit mpmath, then rigorously certify via Neumann series in iv!
    R_mid = mp.matrix([[mp.mpf(R_iv[r][c].mid) for c in range(20)] for r in range(20)])
    I20 = mp.eye(20)
    inv_ImR_mid = (I20 - R_mid) ** -1
    inv_IpR_mid = (I20 + R_mid) ** -1

    ImR_iv = [[(iv.mpf(1) if r == c else iv.mpf(0)) - R_iv[r][c] for c in range(20)] for r in range(20)]
    IpR_iv = [[(iv.mpf(1) if r == c else iv.mpf(0)) + R_iv[r][c] for c in range(20)] for r in range(20)]
    N_plus, err_ImR = certify_matrix_inverse_iv(ImR_iv, inv_ImR_mid)
    N_minus, err_IpR = certify_matrix_inverse_iv(IpR_iv, inv_IpR_mid)
    print(f"\nStep 2 (Rigorous matrix inversion):", flush=True)
    print(f"  N_+ = ||(I-R)^-1||_1 <= {display(N_plus, 10)} (Neumann err={display(err_ImR, 5)})", flush=True)
    print(f"  N_- = ||(I+R)^-1||_1 <= {display(N_minus, 10)} (Neumann err={display(err_IpR, 5)})", flush=True)

    # Step 3: Exact rational/dyadic fixed scalars c10 = c20, C1 = -C2!
    # Notice: c10, C1, C2 are FREE parameters of the ansatz! We can fix them to EXACT RATIONAL numbers
    # close to the integrated OpenAI values so they have ZERO interval width!!
    # Integrated OpenAI values were c10 = 12.47118881, C1 = -0.1166037522, C2 = +0.1166037522!
    # Let's fix EXACT rationals:
    c10_iv = iv.mpf(12471189) / 1000000
    c20_iv = c10_iv
    amplitude = Fraction(116604, 1000000)
    C2_iv = frac_iv(amplitude)
    C1_iv = -C2_iv
    print(f"\nStep 3 (Exact rational fixed ansatz constants):", flush=True)
    print(f"  c10 = c20 = 12471189/1000000,  C1 = -116604/1000000,  C2 = +116604/1000000", flush=True)

    # Build exact interval targets Y1_iv, Y2_iv on F_NODES
    Y1_iv, Y2_iv = [], []
    for n in F_NODES:
        ns = iv.mpf(n)
        Qn, Dn = Q_iv[n % 36], D_iv[n % 36]
        eH = iv.exp(iv.pi * H_iv * ns)
        Vs, Vsp, _ = V_short_iv_jet(ns, C_pos, C_neg)
        Z1 = eH * Vs
        Z1p = eH * (Vsp + iv.pi * H_iv * Vs)
        Y1_iv.append(Z1 / Qn)
        Y1_iv.append((Z1p - Dn * Z1) / Qn)

        Ws, Wsp, _ = W_short_iv_jet(ns, C_pos, C_neg)
        Z2 = -eH * Ws
        Z2p = -eH * (Wsp + iv.pi * H_iv * Ws)
        Y2_iv.append(Z2 / Qn)
        Y2_iv.append((Z2p - Dn * Z2) / Qn)

    # Solve finite 20x20 system with rigorous interval enclosure!
    gamma1 = [c10_iv, iv.mpf(0), C1_iv]
    gamma2 = [c20_iv, iv.mpf(0), C2_iv]
    rhs_plus = [sum(R0_iv[r][c] * (gamma1[c] + gamma2[c]) for c in range(3)) + Y1_iv[r] + Y2_iv[r] for r in range(20)]
    rhs_minus = [sum(R0_iv[r][c] * (gamma2[c] - gamma1[c]) for c in range(3)) + Y1_iv[r] - Y2_iv[r] for r in range(20)]

    def enclose_solve(M_iv, inv_mid, norm_inv, rhs_iv):
        x0 = [exact_lift(sum(inv_mid[r, c] * mp.mpf(rhs_iv[c].mid) for c in range(20))) for r in range(20)]
        # residual res = rhs_iv - M_iv * x0
        res_l1 = iv.mpf(0)
        for r in range(20):
            val = rhs_iv[r] - sum(M_iv[r][c] * iv.mpf(x0[c]) for c in range(20))
            res_l1 += iv_abs_upper(val)
        rad = norm_inv * res_l1
        error = iv.mpf([-rad.b, rad.b])
        return [center + error for center in x0], rad

    u_plus_iv, rad_p = enclose_solve(ImR_iv, inv_ImR_mid, N_plus, rhs_plus)
    u_minus_iv, rad_m = enclose_solve(IpR_iv, inv_IpR_mid, N_minus, rhs_minus)
    a1_iv = [iv.mpf("0.5") * (u_plus_iv[r] + u_minus_iv[r]) for r in range(20)]
    a2_iv = [iv.mpf("0.5") * (u_plus_iv[r] - u_minus_iv[r]) for r in range(20)]

    norm_a1_up = iv_abs_upper(c10_iv) + sum(iv_abs_upper(v) for v in a1_iv)
    norm_a2_up = iv_abs_upper(c20_iv) + sum(iv_abs_upper(v) for v in a2_iv)
    print(f"  Finite solve enclosure radii: rad_+={display(rad_p, 5)}, rad_-={display(rad_m, 5)}", flush=True)
    print(f"  ||a1||_1 <= {display(norm_a1_up, 10)},  ||a2||_1 <= {display(norm_a2_up, 10)}", flush=True)

    # Step 4: Exact Schur/Neumann infinite-tail bounds using decoupled sum/diff (Eqs. 35-38 of atomic_cert.txt)!
    # Notice: C1 + C2 = 0 => constant column CANCELS in the sum (eps = +1) equation!!
    # That cuts e'_+ and delta_a_fin in HALF!!
    Y_T1_l1 = iv.mpf(0)
    Y_T2_l1 = iv.mpf(0)
    absolute_period = iv.mpf(0)
    for n in T0_NODES:
        ns = iv.mpf(n)
        Qn, Dn = Q_iv[n % 36], D_iv[n % 36]
        eh = iv.exp(iv.pi * h_iv * ns)
        Vs, Vsp, _ = V_short_iv_jet(ns, C_pos, C_neg)
        Z1 = eh * Vs
        Z1p = eh * (Vsp + iv.pi * h_iv * Vs)
        Y_T1_l1 += iv_abs_upper(Z1 / Qn) + iv_abs_upper((Z1p - Dn * Z1) / Qn)
        Ws, Wsp, _ = W_short_iv_jet(ns, C_pos, C_neg)
        Z2 = -eh * Ws
        Z2p = -eh * (Wsp + iv.pi * h_iv * Ws)
        Y_T2_l1 += iv_abs_upper(Z2 / Qn) + iv_abs_upper((Z2p - Dn * Z2) / Qn)
        # Reversing the sign of C_neg turns both densities into positive
        # sums. Their first derivatives then have negative integrands.
        # Bound each Hermite piece before summing over later periods.
        assert Qn > 0
        for jets in (V_short_iv_jet, W_short_iv_jet):
            mass, derivative, _ = jets(ns, C_pos, -C_neg)
            assert mass > 0 and derivative < 0
            absolute_period += eh * ((1 + abs(Dn) + iv.pi*h_iv)*mass - derivative) / Qn
    period_ratio = iv.exp(-36 * iv.pi * (iv.mpf(1)/b_iv - h_iv))
    assert 0 < period_ratio and period_ratio < 1
    raw_tail_sum = Y_T1_l1 + Y_T2_l1 + absolute_period * period_ratio / (1-period_ratio)
    # At ~1.8e-29 a 35-significant-digit decimal step is below 2^-200.
    # Publish this majorant on a fixed grid at the native certificate precision.
    # Retain the raw endpoint so the exact upward quantization is reproducible.
    scale = 1 << iv.prec
    tail_units = math.ceil(endpoint_fraction(raw_tail_sum._mpi_[1]) * scale)
    Y_T_sum_iv = iv.mpf([raw_tail_sum.a, (iv.mpf(tail_units) / scale).b])
    assert endpoint_fraction(Y_T_sum_iv._mpi_[1]) == Fraction(tail_units, scale)
    Y_T_sum = iv_upper(Y_T_sum_iv)

    # All Schur / Neumann / tail / curvature scalar combinations executed in outward-rounded iv.mpf!
    beta_op_iv = iv.mpf(ops["norm_C"]) + iv.mpf(ops["norm_A"])
    delta_op_iv = iv.mpf(ops["norm_D"])
    B_op_iv = iv.mpf(ops["norm_B"])
    KTV_op_iv = iv.mpf(ops["norm_KTV"])
    N_plus_iv = iv.mpf(N_plus)
    N_minus_iv = iv.mpf(N_minus)
    C_abs_iv = abs(C1_iv)
    norm_a12_sum_iv = iv.mpf(norm_a1_up) + iv.mpf(norm_a2_up)

    # Decoupled sum (eps=+1: C1+C2 = 0!) and diff (eps=-1: |C1-C2| = 2*C_abs) residuals on T:
    d_prime_plus_iv = Y_T_sum_iv + beta_op_iv * norm_a12_sum_iv
    d_prime_minus_iv = Y_T_sum_iv + beta_op_iv * norm_a12_sum_iv + (iv.mpf(2) * C_abs_iv) * KTV_op_iv

    rho_plus_iv = delta_op_iv + B_op_iv * beta_op_iv * N_plus_iv
    rho_minus_iv = delta_op_iv + B_op_iv * beta_op_iv * N_minus_iv
    rho_plus = iv_upper(rho_plus_iv)
    rho_minus = iv_upper(rho_minus_iv)
    assert rho_plus < iv.mpf("1e-4") and rho_minus < iv.mpf("1e-4")

    e_prime_plus_iv = d_prime_plus_iv / (iv.mpf(1) - rho_plus_iv)
    e_prime_minus_iv = d_prime_minus_iv / (iv.mpf(1) - rho_minus_iv)
    e_plus_iv = N_plus_iv * B_op_iv * e_prime_plus_iv
    e_minus_iv = N_minus_iv * B_op_iv * e_prime_minus_iv

    e_prime_plus = iv_upper(e_prime_plus_iv)
    e_prime_minus = iv_upper(e_prime_minus_iv)
    e_plus = iv_upper(e_plus_iv)
    e_minus = iv_upper(e_minus_iv)

    # Individual side bounds: outward-rounded half-sum of sum and diff!
    a_tail_bound_iv = iv.mpf("0.5") * (e_prime_plus_iv + e_prime_minus_iv)
    delta_af_bound_iv = iv.mpf("0.5") * (e_plus_iv + e_minus_iv)
    a_tail_bound = iv_upper(a_tail_bound_iv)
    delta_af_bound = iv_upper(delta_af_bound_iv)

    print(f"\nStep 4 (Decoupled exact Schur/Neumann infinite-tail bounds — outward-rounded iv):", flush=True)
    print(f"  Y_T_sum <= {display(Y_T_sum, 6)}, ||a1||_1+||a2||_1 <= {display(iv_upper(norm_a12_sum_iv), 8)}", flush=True)
    print(f"  rho_+ <= {display(rho_plus, 6)},  rho_- <= {display(rho_minus, 6)}", flush=True)
    print(f"  e'_+ <= {display(e_prime_plus, 6)}, e'_- <= {display(e_prime_minus, 6)}  =>  ||w_i||_1 <= {display(a_tail_bound, 8)}", flush=True)
    print(f"  e_+  <= {display(e_plus, 6)}, e_-  <= {display(e_minus, 6)}  =>  ||delta u_i||_1 <= {display(delta_af_bound, 8)}", flush=True)

    # Curvature perturbation bounds (outward-rounded iv)
    def tail_curv_err(s0_key):
        ce = ops["curv_env"][s0_key]
        return iv_upper(iv.mpf(ce["L"]) * delta_af_bound_iv + iv.mpf(ce["T"]) * a_tail_bound_iv)

    for k_s in ["0", "1", "2", "12", "14.5", "23"]:
        print(f"  tail_curv_err(s>={k_s:>4s}) <= {display(tail_curv_err(k_s), 8)}", flush=True)

    # Step 5: RIGOROUS UNBOUNDED TAIL PROOF ON [14.5, 23] AND [23, +inf)!
    norm_L_tot_iv = max(norm_a1_up.b, norm_a2_up.b) + delta_af_bound_iv
    def VW_curv_upper(s0_val):
        s_iv = iv.mpf(s0_val)
        eh = iv.exp(iv.pi * h_iv * s_iv)
        ph = iv.pi * h_iv
        Vs0, Vs1, Vs2 = V_short_iv_jet(s_iv, C_pos, C_neg)
        Ws0, Ws1, Ws2 = W_short_iv_jet(s_iv, C_pos, C_neg)
        d2V = eh * (Vs2 + 2 * ph * Vs1 + ph * ph * Vs0)
        d2W = eh * (Ws2 + 2 * ph * Ws1 + ph * ph * Ws0)
        # The weighted V density changes sign once from negative to positive.
        # Further damping downweights its positive part. Negativity of V''
        # and positivity of V''' at s0 thus persist. W has negative density.
        c = iv.pi / b_iv
        x = c * s_iv
        d3V = eh * sum(math.comb(3, j) * ph**(3-j) * (-c)**j *
                       (C_pos*positive_moment(x, 5+j) - C_neg*positive_moment(x, 2+j))
                       for j in range(4))
        assert C_pos < C_neg and ph < c and d2V < 0 and d3V > 0
        return iv_upper(iv.mpf(max(iv_abs_upper(d2V), iv_abs_upper(d2W))) / iv.mpf(2))

    vw_145 = VW_curv_upper("14.5")
    vw_23 = VW_curv_upper("23")
    ce145 = ops["curv_env"]["14.5"]
    ce23 = ops["curv_env"]["23"]
    K_145 = iv_upper(iv.mpf(ce145["L"]) * norm_L_tot_iv + iv.mpf(ce145["Vhat"]) * C_abs_iv + iv.mpf(ce145["T"]) * a_tail_bound_iv + iv.mpf(vw_145))
    K_23 = iv_upper(iv.mpf(ce23["L"]) * norm_L_tot_iv + iv.mpf(ce23["Vhat"]) * C_abs_iv + iv.mpf(ce23["T"]) * a_tail_bound_iv + iv.mpf(vw_23))

    # Verify Lemma 6.5 sine-product midpoint bounds in 186-bit iv!
    def P_iv_val(s_pt):
        prod = iv.mpf(1)
        for a in I_RES:
            prod *= (2 * iv.sin(kappa_iv * (s_pt - a))) ** 2
        return prod

    nodes_per = I_RES + [36]
    min_P_all = iv.mpf("inf")
    min_P_145_23 = iv.mpf("inf")
    for idx in range(len(nodes_per) - 1):
        a_g, b_g = nodes_per[idx], nodes_per[idx + 1]
        sm = iv.mpf(a_g + b_g) / 2
        half_len = iv.mpf(b_g - a_g) / 2
        q_lo = iv_lower(P_iv_val(sm) / (half_len ** 2))
        if q_lo < min_P_all:
            min_P_all = q_lo
        if 29 <= a_g + b_g <= 46:
            if q_lo < min_P_145_23:
                min_P_145_23 = q_lo
    # Also include node values Q_n
    min_Q_all = min(iv_lower(Q_iv[a]) for a in I_RES)
    min_Q_145_23 = min(iv_lower(Q_iv[a]) for a in [16, 19, 21])
    bar_all = min(min_P_all, min_Q_all)
    bar_145_23 = min(min_P_145_23, min_Q_145_23)
    floor_145_23 = iv_lower(C_abs_iv * iv.mpf(bar_145_23))
    floor_23_inf = iv_lower(C_abs_iv * iv.mpf(bar_all))
    assert floor_145_23 > K_145, f"[14.5, 23] tail failed: {floor_145_23} <= {K_145}"
    assert floor_23_inf > K_23, f"[23, inf) tail failed: {floor_23_inf} <= {K_23}"
    print(f"\nStep 5 (186-bit CERTIFIED unbounded range [14.5, +inf)):", flush=True)
    print(f"  [14.5, 23] : barrier = {display(floor_145_23, 8)} > K_rem = {display(K_145, 8)}  (ratio = {display(floor_145_23/K_145, 5)}x)  [PASS!]", flush=True)
    print(f"  [23, +inf) : barrier = {display(floor_23_inf, 8)} > K_rem = {display(K_23, 8)}  (ratio = {display(floor_23_inf/K_23, 5)}x)  [PASS!]", flush=True)

    # Step 6: RIGOROUS 186-BIT INTERVAL COVERING OF THE ENTIRE FINITE RANGE (0, 14.5]!
    # Assemble atomic spectra in iv
    def combine_atoms_iv(a_vec, c0_val):
        atoms = [c0_val * Mc_iv[0][j] for j in range(16)]
        for idx_n, n in enumerate(F_NODES):
            cn, dn = a_vec[2 * idx_n], a_vec[2 * idx_n + 1]
            for j in range(16):
                atoms[j] += cn * Mc_iv[n][j] + dn * Md_iv[n][j]
        return atoms

    atoms1_H = combine_atoms_iv(a1_iv, c10_iv)
    atoms2_H = combine_atoms_iv(a2_iv, c20_iv)
    atoms1_h = [C1_iv * V_iv[j] for j in range(16)]
    atoms2_h = [C2_iv * V_iv[j] for j in range(16)]

    def eval_atomic_iv(s_iv, atoms, k, v=h_iv, order=0):
        d_out = [iv.mpf(0) for _ in range(order + 1)]
        h_out = [iv.mpf(0) for _ in range(order + 1)]
        for j in range(16):
            z_d = iv.mpc(-iv.pi * (k - v), iv.pi * t_iv[j])
            ex_d = iv.exp(z_d.real * s_iv)
            ang_d = z_d.imag * s_iv
            w_d = atoms[j] * iv.mpc(ex_d * iv.cos(ang_d), ex_d * iv.sin(ang_d))
            zp = iv.mpc(1, 0)
            for r in range(order + 1):
                d_out[r] += (zp * w_d).real
                if r < order:
                    zp = zp * z_d

            _, lam, zeta = fourier_wave_iv(k, v, t_iv[j])
            z_h = iv.mpc(-iv.pi * zeta.imag, iv.pi * zeta.real)
            ex_h = iv.exp(z_h.real * s_iv)
            ang_h = z_h.imag * s_iv
            w_h = lam * atoms[j] * iv.mpc(ex_h * iv.cos(ang_h), ex_h * iv.sin(ang_h))
            zph = iv.mpc(1, 0)
            for r in range(order + 1):
                h_out[r] += (zph * w_h).real
                if r < order:
                    zph = zph * z_h
        return d_out, h_out

    def eval_tilde_JR_JH_iv(s_iv, order=0):
        d1H, h1H = eval_atomic_iv(s_iv, atoms1_H, H_iv, h_iv, order=order)
        d2H, h2H = eval_atomic_iv(s_iv, atoms2_H, H_iv, h_iv, order=order)
        d1h, h1h = eval_atomic_iv(s_iv, atoms1_h, h_iv, h_iv, order=order)
        d2h, h2h = eval_atomic_iv(s_iv, atoms2_h, h_iv, h_iv, order=order)
        J1 = [d1H[r] + d1h[r] + h2H[r] + h2h[r] for r in range(order + 1)]
        J2 = [d2H[r] + d2h[r] + h1H[r] + h1h[r] for r in range(order + 1)]

        eh = iv.exp(iv.pi * h_iv * s_iv)
        ph = iv.pi * h_iv
        Vs0, Vs1, Vs2 = V_short_iv_jet(s_iv, C_pos, C_neg) if iv_lower(s_iv) > 0 else (None, None, None)
        Ws0, Ws1, Ws2 = W_short_iv_jet(s_iv, C_pos, C_neg)

        eW = [eh * Ws0]
        if order >= 1:
            eW.append(eh * (Ws1 + ph * Ws0))
        if order >= 2:
            eW.append(eh * (Ws2 + 2 * ph * Ws1 + ph * ph * Ws0))
        JH = [eW[r] + J2[r] for r in range(order + 1)]

        if Vs0 is None:
            return None, JH
        eV = [eh * Vs0]
        if order >= 1:
            eV.append(eh * (Vs1 + ph * Vs0))
        if order >= 2:
            eV.append(eh * (Vs2 + 2 * ph * Vs1 + ph * ph * Vs0))
        JR = [eV[r] - J1[r] for r in range(order + 1)]
        return JR, JH

    def eval_mvt_iv(sa, sb, order=0):
        """
        Rigorous Mean-Value Form (MVT) enclosure of (JR, JH) on [sa, sb]:
        Applies MVT to the smooth atomic functions J1, J2 (eliminating atomic cancellation wrapping!)
        and handles e^{pi h s} V_short(s) and e^{pi h s} W_short(s) directly (using monotonicity on (0, 0.5]
        where V_short'(s) < 0 strictly, and MVT on s >= 0.5!).
        """
        sm = frac_iv((sa + sb) / 2)
        rad = frac_iv((sb - sa) / 2).b
        rad_iv = iv.mpf([-rad, rad])
        sa, sb = frac_iv(sa), frac_iv(sb)
        s_box = iv.mpf([sa, sb])

        # Smooth atomic parts J1, J2 via MVT
        def eval_J12(s_arg, ord_val):
            d1H, h1H = eval_atomic_iv(s_arg, atoms1_H, H_iv, h_iv, order=ord_val)
            d2H, h2H = eval_atomic_iv(s_arg, atoms2_H, H_iv, h_iv, order=ord_val)
            d1h, h1h = eval_atomic_iv(s_arg, atoms1_h, h_iv, h_iv, order=ord_val)
            d2h, h2h = eval_atomic_iv(s_arg, atoms2_h, h_iv, h_iv, order=ord_val)
            J1 = [d1H[r] + d1h[r] + h2H[r] + h2h[r] for r in range(ord_val + 1)]
            J2 = [d2H[r] + d2h[r] + h1H[r] + h1h[r] for r in range(ord_val + 1)]
            return J1, J2

        J1_m, J2_m = eval_J12(iv.mpf(sm), order)
        J1_b, J2_b = eval_J12(s_box, order + 1)
        J1_enc = J1_m[order] + J1_b[order + 1] * rad_iv
        J2_enc = J2_m[order] + J2_b[order + 1] * rad_iv

        # V_short and W_short parts (order == 0):
        assert order == 0
        ph = iv.pi * h_iv
        if sb <= iv.mpf("0.5"):
            # Verify V_short'([sa, sb]) < 0 strictly, so V_short(s) >= V_short(sb) on [sa, sb],
            # and e^{pi h s} >= e^{pi h sa} => e^{pi h s} V_short(s) >= e^{pi h sa} V_short(sb)!
            _, Vs1_box, _ = V_short_iv_jet(s_box, C_pos, C_neg)
            assert iv_upper(Vs1_box) < 0, f"V_short not decreasing on [{sa},{sb}]"
            Vs_hi_s, _, _ = V_short_iv_jet(iv.mpf(sb), C_pos, C_neg)
            Vs_lo_s, _, _ = V_short_iv_jet(iv.mpf(sa), C_pos, C_neg)
            assert Vs_hi_s > 0
            eV_enc = iv.mpf([iv_lower(iv.exp(ph * sa) * Vs_hi_s), iv_upper(iv.exp(ph * sb) * Vs_lo_s)])
        else:
            eh_m = iv.exp(ph * sm)
            Vs0_m, _, _ = V_short_iv_jet(iv.mpf(sm), C_pos, C_neg)
            eh_b = iv.exp(ph * s_box)
            Vs0_b, Vs1_b, _ = V_short_iv_jet(s_box, C_pos, C_neg)
            eV_enc = eh_m * Vs0_m + (eh_b * (Vs1_b + ph * Vs0_b)) * rad_iv

        eh_m = iv.exp(ph * sm)
        Ws0_m, _, _ = W_short_iv_jet(iv.mpf(sm), C_pos, C_neg)
        eh_b = iv.exp(ph * s_box)
        Ws0_b, Ws1_b, _ = W_short_iv_jet(s_box, C_pos, C_neg)
        eW_enc = eh_m * Ws0_m + (eh_b * (Ws1_b + ph * Ws0_b)) * rad_iv

        return eV_enc - J1_enc, eW_enc + J2_enc

    # Check exact s = 0 value of J_H(0) and -0.5 * f_LJ(0) in iv!
    _, JH_at_0 = eval_tilde_JR_JH_iv(iv.mpf(0), order=1)
    # V_long(0) = C_pos/6 - C_neg/3
    d1H0, _ = eval_atomic_iv(iv.mpf(0), atoms1_H, H_iv, h_iv, order=0)
    _, h2H0 = eval_atomic_iv(iv.mpf(0), atoms2_H, H_iv, h_iv, order=0)
    d1h0, _ = eval_atomic_iv(iv.mpf(0), atoms1_h, h_iv, h_iv, order=0)
    _, h2h0 = eval_atomic_iv(iv.mpf(0), atoms2_h, h_iv, h_iv, order=0)
    f0_tilde_iv = (C_pos / 6 - C_neg / 3) + (d1H0[0] + d1h0[0] + h2H0[0] + h2h0[0])
    lb_tilde_iv = -iv.mpf("0.5") * f0_tilde_iv
    print(f"\nStep 6 (Exact zero-gap check in 186-bit iv):", flush=True)
    print(f"  -0.5 * f_tilde(0) in [{display(iv_lower(lb_tilde_iv), 22)}, {display(iv_upper(lb_tilde_iv), 22)}]", flush=True)
    print(f"  exact e_tri       in [{display(iv_lower(const['e_tri']), 22)}, {display(iv_upper(const['e_tri']), 22)}]", flush=True)
    print(f"  J_H_tilde(0)      in [{display(iv_lower(JH_at_0[0]), 8)}, {display(iv_upper(JH_at_0[0]), 8)}]", flush=True)
    print(f"  J_H_tilde'(0+)    in [{display(iv_lower(JH_at_0[1]), 10)}, {display(iv_upper(JH_at_0[1]), 10)}]", flush=True)

    # Step 6A: RIGOROUS 186-bit interval covering of [0, 1] for BOTH J_R and J_H!
    # Remember: tail error on [0, 1] has M0 = tail_curv_err("0") <= 0.145!
    M0 = tail_curv_err("0")
    print(f"\nStep 6A (Rigorous 186-bit interval covering of [0, 1], M0 = {display(M0, 6)}):", flush=True)
    # 1. For s in (0, 0.04]:
    #    - J_R(s) = e^{pi h s} V_short(s) - J1(s): since V_short(s) >= V_short(0.04) > 10^8 and |J1(s)| <= O(100),
    #      J_R(s) > 10^8 >> M0 (1-s)^2! Check directly on [0, 0.04] using J1([0, 0.04])!
    #    - J_H(s): J_H(0) = 0 exact, J_H_tilde'(s) = (e^{pi h s} W_short)'(s) + J2_tilde'(s)!
    #      On s in (0, 0.04]: J_H_tilde'(s) is bounded below by evaluating e^{pi h s}(W_short' + pi h W_short) + J2_tilde'(s)
    #      on subintervals! Wait: W_short'(s) = -(pi/b)*(C_pos E_5(x) - C_neg E_2(x)), which is CONTINUOUS at s=0
    #      (E_2(0) = 1, E_5(0) = 1/4, NO singularity at s=0!!)!
    #      OMG!! W_short'(s) IS CONTINUOUS AT s = 0!! ONLY W_short''(s) has log singularity!!
    #      So J_H_tilde'(s) can be bounded DIRECTLY in iv on [0, 0.04] with ZERO singularity!!
    # Subdivide [0, 0.04] into 40 subintervals of width 0.001 to prevent interval wrapping!
    min_JH_prime_004 = iv.mpf("inf")
    J1_004_up = -iv.mpf("inf")
    for k in range(40):
        sa = iv.mpf(k) / 1000
        sb = iv.mpf(k + 1) / 1000
        s_sub = iv.mpf([sa, sb])
        _, JH_sub = eval_tilde_JR_JH_iv(s_sub, order=1)
        min_JH_prime_004 = min(min_JH_prime_004, iv_lower(JH_sub[1]))
        d1H_s, _ = eval_atomic_iv(s_sub, atoms1_H, H_iv, h_iv, order=0)
        _, h2H_s = eval_atomic_iv(s_sub, atoms2_H, H_iv, h_iv, order=0)
        d1h_s, _ = eval_atomic_iv(s_sub, atoms1_h, h_iv, h_iv, order=0)
        _, h2h_s = eval_atomic_iv(s_sub, atoms2_h, h_iv, h_iv, order=0)
        J1_004_up = max(J1_004_up, iv_upper(d1H_s[0] + d1h_s[0] + h2H_s[0] + h2h_s[0]))
    assert min_JH_prime_004 > 2 * M0, f"Origin slope failed on [0, 0.04]: {min_JH_prime_004} <= {2*M0}"
    Vs_004, _, _ = V_short_iv_jet(iv.mpf("0.04"), C_pos, C_neg)
    # The positive incomplete-gamma polynomials give I6/I3 >= 120/x^3.
    assert 120*C_pos > C_neg*(iv.pi*iv.mpf("0.04")/b_iv)**3 and Vs_004 > 0
    JR_004_lo = iv_lower(iv_lower(Vs_004) - J1_004_up)
    assert JR_004_lo > M0, f"J_R failed on (0, 0.04]: {JR_004_lo}"
    print(f"  (0, 0.04]: J_H'(s) >= {display(min_JH_prime_004, 8)} > 2*M0 = {display(2*M0, 6)} ({display(min_JH_prime_004/(2*M0), 5)}x) | J_R(s) >= {display(JR_004_lo, 6)}  [PASS!]", flush=True)

    # 2. Rigorous interval covering of EVERY half-cell on [0.04, 14.5]!
    # Method: For each half-cell [m, m+y] (m in {1, 3, 4, 7, 9, 12, 13}):
    #   - Near node m (|s - m| <= eps_node = 0.04): bound U_m[J_tilde](v) >= min(J_tilde''([m-eps, m+eps])) / 2 directly!
    #     (By Eq. (26): U_m[phi](v) = int_0^1 (1-t) phi''(m+tv) dt >= (1/2) min_{[m, m+v]} phi''!!)
    #   - Away from node m (|s - m| >= 0.04): cover with fine intervals [a, b] and verify
    #     J_tilde([a, b]) / max((a-m)^2, (b-m)^2) > tail_err (with exact delta_0 on [0.04, 0.5] using 2*M0*s for J_H)!
    def certify_half_cell_iv(m, y, err_bound, start_from=None):
        a_seg = min(Fraction(m), Fraction(m) + y)
        b_seg = max(Fraction(m), Fraction(m) + y)
        if start_from is not None:
            a_seg = max(a_seg, Fraction(start_from))
        eps_n = Fraction("0.04")
        worst_R = iv.mpf("inf")
        worst_H = iv.mpf("inf")
        n_boxes = 0

        # Sub-range 1: near node m (within eps_n), adaptive bisection on 2nd derivative!
        near_a = max(a_seg, Fraction(m) - eps_n)
        near_b = min(b_seg, Fraction(m) + eps_n)
        if near_b > near_a:
            step_n = Fraction("0.001")
            n_near = max(8, int(math.ceil((near_b - near_a) / step_n)))
            n_stack = []
            for k in range(n_near):
                sa = near_a + (near_b - near_a) * k / n_near
                sb = near_a + (near_b - near_a) * (k + 1) / n_near
                n_stack.append((sa, sb, 0))
            while n_stack:
                sa, sb, depth = n_stack.pop()
                JR, JH = eval_tilde_JR_JH_iv(iv.mpf([frac_iv(sa), frac_iv(sb)]), order=2)
                ur_lo = iv_lower(JR[2]) / 2
                uh_lo = iv_lower(JH[2]) / 2
                if ur_lo > err_bound and uh_lo > err_bound:
                    worst_R = min(worst_R, iv_lower(ur_lo))
                    worst_H = min(worst_H, iv_lower(uh_lo))
                    n_boxes += 1
                else:
                    assert depth < 12, f"Near-node failed at m={m} [{sa},{sb}]: ur={ur_lo}, uh={uh_lo}, eb={err_bound}"
                    sm = (sa + sb) / 2
                    n_stack.append((sm, sb, depth + 1))
                    n_stack.append((sa, sm, depth + 1))

        # Sub-range 2: away from node m — adaptive MVT bisection (auto-refines near double zeros!)
        far_a = a_seg if y < 0 else near_b
        far_b = near_a if y < 0 else b_seg
        if far_b > far_a:
            step = Fraction("0.04") if far_a < 2 else Fraction("0.08")
            n_init = max(8, int(math.ceil((far_b - far_a) / step)))
            stack = []
            for k in range(n_init):
                sa = far_a + (far_b - far_a) * k / n_init
                sb = far_a + (far_b - far_a) * (k + 1) / n_init
                stack.append((sa, sb, 0))
            while stack:
                sa, sb, depth = stack.pop()
                JR_enc, JH_enc = eval_mvt_iv(sa, sb, order=0)
                max_v2 = max((sa - m) ** 2, (sb - m) ** 2)
                ur_lo = iv_lower(JR_enc) / frac_iv(max_v2)
                if m == 1 and y < 0 and sa <= Fraction("0.5"):
                    rhs_h = err_bound * frac_iv(sb * (2 - sa)) + iv.mpf("1e-18")
                    ratio_h = iv_lower(JH_enc) / rhs_h
                    uh_eff = min(iv_lower(ratio_h * err_bound), iv_lower(iv_lower(JH_enc) / frac_iv(max_v2)))
                    ok_h = (uh_eff > err_bound)
                else:
                    uh_eff = iv_lower(JH_enc) / frac_iv(max_v2)
                    ok_h = (uh_eff > err_bound)
                ok_r = (ur_lo > err_bound)
                if ok_r and ok_h:
                    worst_R = min(worst_R, iv_lower(ur_lo))
                    worst_H = min(worst_H, iv_lower(uh_eff))
                    n_boxes += 1
                else:
                    assert depth < 12, f"Adaptive box failed at m={m} [{sa},{sb}]: ur={ur_lo}, uh={uh_eff}, eb={err_bound}"
                    sm = (sa + sb) / 2
                    stack.append((sm, sb, depth + 1))
                    stack.append((sa, sm, depth + 1))
        return worst_R, worst_H, n_boxes

    cells = [
        (1, -1, "0", "0.04"),
        (1, +1, "1", None),
        (3, -1, "2", None),
        (3, Fraction("0.5"), "2", None),
        (4, Fraction("-0.5"), "2", None),
        (4, Fraction("1.5"), "2", None),
        (7, Fraction("-1.5"), "2", None),
        (7, +1, "2", None),
        (9, -1, "2", None),
        (9, Fraction("1.5"), "2", None),
        (12, Fraction("-1.5"), "2", None),
        (12, Fraction("0.5"), "12", None),
        (13, Fraction("-0.5"), "12", None),
        (13, Fraction("1.5"), "12", None),
    ]

    print(f"\nStep 6B (186-bit EXHAUSTIVE INTERVAL COVERING OF ALL 14 HALF-CELLS ON [0.04, 14.5]):", flush=True)
    print(f"  {'m':>3s} | {'segment':>13s} | {'boxes':>5s} | {'iv_min U_R':>12s} | {'iv_min U_H':>12s} | {'tail_err':>10s} | {'min_ratio':>10s}", flush=True)
    total_boxes = 0
    global_min_ratio = min(x.a for x in (min_JH_prime_004 / (2 * M0), floor_145_23 / K_145, floor_23_inf / K_23))
    cell_records = []
    lean_cells = []
    for m, y, env_key, start_f in cells:
        eb = tail_curv_err(env_key)
        wR, wH, nb = certify_half_cell_iv(m, y, eb, start_from=start_f)
        total_boxes += nb
        rat = min(wR, wH) / eb
        global_min_ratio = min(global_min_ratio, rat.a)
        seg = f"[{float(max(min(m, m+y), Fraction(start_f or 0))):.2f},{float(max(m, m+y)):.2f}]"
        print(f"  {m:3d} | {seg:>13s} | {nb:5d} | {display(wR, 6):>12s} | {display(wH, 6):>12s} | {display(eb, 5):>10s} | {display(rat, 5):>9s}x", flush=True)
        lean_cells.append((seg, env_key, wR, wH))
        cell_records.append(dict(m=m, seg=seg, boxes=nb, iv_min_UR=wR, iv_min_UH=wH, tail_err=eb, ratio=rat))

    norms = dict(N_plus=N_plus, N_minus=N_minus, **{k: v for k, v in ops.items() if k != "curv_env"},
                 Y_T_sum=Y_T_sum_iv, sum_norm_a12=norm_a12_sum_iv, rho_plus=rho_plus_iv, rho_minus=rho_minus_iv,
                 a_tail_l1_bound=a_tail_bound_iv, delta_af_l1_bound=delta_af_bound_iv)
    tails = {
        "14.5": dict(barrier=floor_145_23, K_rem=K_145, ratio=floor_145_23/K_145, sine_floor=bar_145_23, VW=vw_145),
        "23": dict(barrier=floor_23_inf, K_rem=K_23, ratio=floor_23_inf/K_23, sine_floor=bar_all, VW=vw_23),
    }
    origin = dict(min_JH_prime=min_JH_prime_004, bound_2M0=2*M0, ratio=min_JH_prime_004/(2*M0), JR_lo=JR_004_lo)
    for key, env in ops["curv_env"].items():
        env["tail_curv_err"] = tail_curv_err(key)
    report, _, _ = grammar.transcription_checks(
        source, norms, norms["norm_C"] + norms["norm_A"], ops["curv_env"], tails, norm_L_tot_iv,
        origin, lean_cells, C_abs_iv, amplitude, endpoints,
        geometry={"period": iv.pi / kappa_iv, "shell_scale_squared": b_iv**2, "weight": h_iv})
    print(f"Lean source transcription: {report['check_count']} checks passed", flush=True)

    print(f"\n==========================================================================", flush=True)
    print(f"  186-BIT OUTWARD-ROUNDED INTERVAL CERTIFICATION COMPLETE!", flush=True)
    print(f"  Total rigorous interval boxes checked on (0, 14.5]: {total_boxes}", flush=True)
    print(f"  Unbounded range [14.5, 23] certified: {display(floor_145_23/K_145, 5)}x margin", flush=True)
    print(f"  Unbounded range [23, +inf) certified: {display(floor_23_inf/K_23, 5)}x margin", flush=True)
    print(f"  GLOBAL MINIMUM SAFETY RATIO OVER ENTIRE (0, +inf): {display(global_min_ratio, 5)}x", flush=True)
    print(f"  STATUS: CERTIFIED OPERATOR-NORM & BARRIER HYPOTHESES FOR MOD-36 ATOMIC CERTIFICATE", flush=True)
    print(f"  NOTE: Combined with Lean 4 structural reduction (LJMod36AtomicCert.lean) and analytic", flush=True)
    print(f"        Poisson-summation equilibrium identity (fhat(0)=0, -f(0)/2=e_tri).", flush=True)
    print(f"==========================================================================", flush=True)

    out_path = os.path.join(OUT_DIR, "19_phase1a_rigorous_iv_certificate.json")
    def encode_bounds(up, down):
        checked = 0
        def bound(x, *, upper):
            nonlocal checked
            value = up(x) if upper else down(x)
            checked += 1
            return value

        fields = dict(
            operator_norms={key: bound(x, upper=True) for key, x in norms.items()},
            **{group: dict(barrier=bound(row["barrier"], upper=False), K_rem=bound(row["K_rem"], upper=True),
                           ratio=bound(row["ratio"], upper=False))
               for group, row in zip(("tail_145_23", "tail_23_inf"), tails.values(), strict=True)},
            origin_004={key: bound(x, upper=(key == "bound_2M0")) for key, x in origin.items()},
            global_min_safety_ratio=bound(global_min_ratio, upper=False),
            half_cells=[dict(m=r["m"], seg=r["seg"], boxes=r["boxes"], iv_min_UR=bound(r["iv_min_UR"], upper=False),
                             iv_min_UH=bound(r["iv_min_UH"], upper=False), tail_err=bound(r["tail_err"], upper=True),
                             ratio=bound(r["ratio"], upper=False))
                        for r in cell_records])
        return fields, checked

    binary_bounds, binary_count = encode_bounds(float_up, float_down)
    decimal_bounds, decimal_count = encode_bounds(decimal_up, decimal_down)
    assert binary_count == decimal_count == 81

    payload = {
        "certified_mod36_operator_and_barrier_hypotheses": True,
        "lean_constant_crosscheck_passed": True,
        "claim_boundary": {
            "lean_proved_unconditionally": "Bochner universal lower bound, 1D exact zero-gap theorem (-715/691), 2D Gaussian/Laplace-split Fourier bridge, A2 Epstein summability & cluster attainment (hupper eliminated), periodic strict uniqueness of a* A2 within the mod-36 admissible distance class (hypothesis hd) at energy = e_tri, Schur/Neumann contraction, deleted-jet sign transfer, origin-slope transfer, unbounded-tail barrier lemma, Poisson-equilibrium algebraic reduction, and conditional master theorem (Lean Modules 1, 2, 3, 5).",
            "python_zero_oracle_iv_certified": "All constants (Z_A2(6), Z_A2(12), a*, e_tri, C_pos, C_neg), operator norms, contraction rates, curvature envelopes, origin slope (>= 44 > 2*M0 on (0, 0.04]), 14 half-cells on [0.04, 14.5], and unbounded tails [14.5, 23] (bar >= 313/100, +0.017% headroom) and [23, inf) (bar >= 54/1000, +1.45% headroom) certified in 186-bit outward-rounded iv.mpf with ZERO special-function oracles, with a separate 200-bit integer dyadic verifier (script 23).",
            "remaining_analytic_bridge": "Three explicit links connect the dual interval certificates to the conditional Lean master theorem: (i) the exact Poisson-summation + equilibrium identity fhat_LJ(0)=0, -f_LJ(0)/2=e_tri for the infinite-tail modulo-36 fixed point (finite-block agrees to 10^-19); (ii) instantiation of atomic_series_cosine_inversion to the folded modulo-36 ansatz; and (iii) transcription of the externally certified half-cell/tail bounds on J_R and J_H into Lean AtomicBarriers."
        },
        "zero_special_function_oracles": True,
        "precision_bits": iv.prec,
        "total_boxes_checked": total_boxes,
        "numeric_encoding": {
            "binary64_bounds": "Read JSON bound numbers as IEEE 754 binary64, then decode exactly with Fraction.from_float. "
                               "float_up rounds an upper endpoint toward +infinity and float_down a lower endpoint toward -infinity.",
            "exact_directed_decimal_bounds": "Same fields and directions, rounded from interval endpoints to 35 significant "
                                             "decimal digits by decimal_up or decimal_down. Decode the strings directly with Fraction(s).",
            "upper_bounds": ["operator_norms.*", "tail_145_23.K_rem", "tail_23_inf.K_rem", "origin_004.bound_2M0", "half_cells[].tail_err"],
            "lower_bounds": ["tail_145_23.{barrier,ratio}", "tail_23_inf.{barrier,ratio}", "origin_004.{min_JH_prime,ratio,JR_lo}",
                             "global_min_safety_ratio", "half_cells[].{iv_min_UR,iv_min_UH,ratio}"],
            "Y_T_sum_upper_grid": {"fractional_bits": iv.prec, "rounding": "ceil(raw_upper * 2^bits) / 2^bits",
                                   "raw_upper": str(endpoint_fraction(raw_tail_sum._mpi_[1]))},
        },
        **binary_bounds,
        "exact_directed_decimal_bounds": decimal_bounds,
        "strong_endpoint_checks": binary_count,
        "directed_decimal_checks": decimal_count,
        "constants": {k: decimal_enclosure(v) for k, v in const.items()},
        "fixed_rationals": {"c10": "12471189/1000000", "c20": "12471189/1000000", "C1": "-116604/1000000", "C2": "116604/1000000"},
        "lean_source_transcription": report,
        "finite_coeffs_a1": [display(v, 30) for v in a1_iv],
        "finite_coeffs_a2": [display(v, 30) for v in a2_iv],
        "elapsed_sec": time.time() - t0,
    }
    Path(out_path).write_text(json.dumps(payload, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(f"Saved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
