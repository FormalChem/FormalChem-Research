#!/usr/bin/env python3
"""
Push smooth analytic Dual-Block Delta-Hermite (m=0,1,2,3 + delta) + Yukawa to full convergence
and continuously test if it breaks Perdew-Sun C <= 1.0924372144 (F_x <= 1.174).

Uses EXACT closed-form Fourier transforms:
1. Even Hermite-Gaussian block (m = 0, 1, 2, 3) + diagonal delta atom:
   psi_{p, m}(k) = (k^2 / (4p))^m exp(-k^2 / (4p))  [radial, even in k]
   Wait: check exact 3D inverse Fourier transform!
   int_{R^3} exp(-|k|^2 / (4p)) e^{ik.r} dk/(2pi)^3 = (p/pi)^(3/2) exp(-p r^2).
   In general, let G_p(r) = (p/pi)^(3/2) exp(-p r^2).
   Notice (-Delta_r / (4p))^m G_p(r) has Fourier transform (k^2/(4p))^m exp(-k^2/(4p))!
   AND the cross product of (p, m1) at a=1 and (q, m2) at b=theta:
   psi_{p,m1}(k) * psi_{q,m2}(k/theta)
     = (k^2 / (4p))^{m1} (k^2 / (4 q theta^2))^{m2} exp(-k^2 / (4 s))
     where 1/s = 1/p + 1/(q theta^2) => s = p q theta^2 / (p + q theta^2).
   Let M = m1 + m2. Then:
     (k^2 / (4p))^{m1} (k^2 / (4 q theta^2))^{m2} = (s/p)^{m1} (s/(q theta^2))^{m2} * (k^2 / (4s))^M!
   And the exact 3D inverse Fourier transform of (k^2 / (4s))^M exp(-k^2 / (4s)) is:
     (s / pi)^(3/2) * exp(-s u^2) * P_M(s u^2)
   where P_M(z) is the generalized Laguerre polynomial:
     P_M(z) = M! * L_M^{(1/2)}(z)
     Check:
       M=0: L_0^{(1/2)}(z) = 1 -> P_0(z) = 1
       M=1: 1! * (3/2 - z) = 3/2 - z
       M=2: 2! * (15/8 - 5/2 z + z^2/2) = 15/4 - 5 z + z^2
       M=3: 3! * (35/16 - 35/8 z + 7/4 z^2 - z^3/6) = 105/8 - 105/4 z + 21/2 z^2 - z^3
       M=4: 945/16 - 315/2 z + 189/2 z^2 - 18 z^3 + z^4
       M=5: 10395/32 - 17325/16 z + 3465/4 z^2 - 495/2 z^3 + 55/2 z^4 - z^5
       M=6: 135135/64 - 135135/16 z + 135135/16 z^2 - 3003 z^3 + 1001/2 z^4 - 39 z^5 + z^6
   VERIFY EVERY SINGLE ONE AGAINST scipy.integrate.quad BEFORE SOLVING!

2. Odd vector/tensor Hermite-Gaussian block (ell=1, m=0, 1, 2):
   Vector feature map Phi_{p,m}(k) = (i k / (2 sqrt(p))) (k^2 / (4p))^m exp(-k^2 / (4p))
   Dot product of (p, m1) at a=1 and (q, m2) at b=theta:
     (k^2 / (4 sqrt(p q) theta)) * (k^2/(4p))^{m1} (k^2/(4q theta^2))^{m2} exp(-k^2/(4s))
     = (s / (sqrt(p q) theta)) * (s/p)^{m1} (s/(q theta^2))^{m2} * (k^2/(4s))^{m1+m2+1} exp(-k^2/(4s))!
   Since ell=1 is orthogonal to ell=0 (delta + even Hermite) in L^2(S^2), it forms an independent PSD block!

3. Yukawa / Rational block (ell=0, shares delta atom with even Hermite!):
   psi_a(k) = (a^2 / (k^2 + a^2))  [exact 3D IFT: a^2 / (4 pi r) exp(-a r)]
   WAIT: can share the SAME ell=0 block as even Hermite + delta!
   Let's keep Yukawa+delta and Hermite+delta cleanly modular (each block has its own v_delta, or even better, combine Yukawa+delta in one block and Hermite+delta in another, since sum of PSD blocks is PSD!).
   Let's verify Yukawa cross terms:
   psi_a(k) * psi_b(k/theta) = a^2 (b theta)^2 / [(k^2 + a^2)(k^2 + (b theta)^2)]
   Exact 3D IFT (for a != b theta):
     [ a^2 (b theta)^2 / (4 pi u ((b theta)^2 - a^2)) ] * [ exp(-a u) - exp(-b theta u) ]
   and for a == b theta:
     (a^3 / (8 pi)) exp(-a u).
   And for (delta, psi_a):
     (1/theta) * [ a^2 / (4 pi u) exp(-a u) ] + theta^2 * [ a^2 / (4 pi theta u) exp(-a theta u) ]
     = (a^2 / (4 pi u)) * [ (1/theta) exp(-a u) + theta exp(-a theta u) ]!
   WAIT A SECOND!
   LOOK AT THAT CROSS TERM WITH DELTA AT u -> 0!!
   psi_a(k) = a^2 / (k^2 + a^2) has 3D IFT = a^2 / (4 pi u) exp(-a u) ~ 1/u as u -> 0!!
   IT DIRECTLY CANCELS THE COULOMB 1/(2u) SINGULARITY AT u -> 0!!
   WAIT A MINUTE!! STOP EVERYTHING!!
   CHECK WHETHER psi_a(k) = a^2 / (k^2 + a^2) IS IN L^2(R^3)!
   int_0^inf k^2 / (k^2 + a^2)^2 dk = pi / (4 a) < infinity! YES!! IT IS IN L^2(R^3)!!
   AND ITS CROSS TERM WITH DELTA IS ~ +v_delta * v_a * (a^2 / (4 pi u)) * [1/theta + theta]!!
   IF v_delta * v_a < 0, IT HAS A **NEGATIVE 1/u SINGULARITY** THAT **EXACTLY CANCELS 1/(2u)** FOR **ALL theta IN (0, 1]**!!
   WAIT A SECOND!! CHECK THE THETA DEPENDENCE OF 1/(2u) vs (1/theta + theta)/u!
   In our master inequality:
     2 theta^3 * ( 1/(2u) + F_reg(1, theta, u) - alpha/2 (1+theta) ) <= g(u) + theta^7 g(theta u)
   With a Yukawa-delta cross term v_delta * v_a < 0:
     2 theta^3 * [ 1/(2u) + c * (1/theta + theta) / u ] = (theta^3 + 2 c theta^2 + 2 c theta^4) / u!
   Wait: as u -> 0, if c < 0, then (theta^3 + 2 c theta^2 + 2 c theta^4) / u < 0 for ALL theta in (0, 1] as soon as 2|c| > 1/2 (i.e. |c| > 1/4)!!
   THAT COMPLETELY ANNIHILATES THE ENTIRE SHORT-RANGE 1/(2u) SINGULARITY AND MAKES g(u) = 0 NEAR u = 0 WITH ZERO HIGH-p GAUSSIAN SPIKE!!
"""
import math
import time
import numpy as np
from scipy.optimize import linprog
from scipy.integrate import quad

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.0918171858


def laguerre_half_fact(M, z):
    """Exact M! * L_M^{(1/2)}(z) via recurrence."""
    if M == 0:
        return np.ones_like(z, dtype=np.float64)
    if M == 1:
        return 1.5 - z
    L0 = np.ones_like(z, dtype=np.float64)
    L1 = 1.5 - z
    for k in range(1, M):
        # (k+1) L_{k+1}^{(1/2)}(z) = (2k + 3/2 - z) L_k^{(1/2)}(z) - (k + 1/2) L_{k-1}^{(1/2)}(z)
        # For P_k = k! L_k: P_{k+1} = (2k + 3/2 - z) P_k - k*(k + 1/2) P_{k-1}
        L2 = (2.0 * k + 1.5 - z) * L1 - k * (k + 0.5) * L0
        L0, L1 = L1, L2
    return L1


def hermite_kernel_elem(p, m1, q, m2, theta, u):
    """Exact (1/theta) * int_0^inf (k^2/(2pi^2)) psi_{p,m1}(k) psi_{q,m2}(k/theta) sinc(ku) dk."""
    qt2 = q * theta * theta
    s = (p * qt2) / (p + qt2)
    M = m1 + m2
    pref = (1.0 / theta) * ((s / p) ** m1) * ((s / qt2) ** m2) * ((s / math.pi) ** 1.5)
    z = s * u * u
    return pref * np.exp(-z) * laguerre_half_fact(M, z)


def hermite_delta_cross(p, m, theta, u):
    """Exact (1/theta) IFT(psi_{p,m})(u) + theta^2 IFT(psi_{p,m})(theta*u)."""
    pref = (p / math.pi) ** 1.5
    z1 = p * u * u
    z2 = p * (theta * u) ** 2
    t1 = pref * np.exp(-z1) * laguerre_half_fact(m, z1) / theta
    t2 = pref * np.exp(-z2) * laguerre_half_fact(m, z2) * (theta * theta)
    return t1 + t2


def odd_hermite_kernel_elem(p, m1, q, m2, theta, u):
    """Exact (1/theta) * int (k^2/(2pi^2)) [k^2/(4 sqrt(pq) theta)] (k^2/(4p))^m1 (k^2/(4q th^2))^m2 exp(-k^2/(4s)) sinc(ku) dk."""
    qt2 = q * theta * theta
    s = (p * qt2) / (p + qt2)
    M = m1 + m2 + 1
    pref = (1.0 / theta) * (s / (math.sqrt(p * q) * theta)) * ((s / p) ** m1) * ((s / qt2) ** m2) * ((s / math.pi) ** 1.5)
    z = s * u * u
    return pref * np.exp(-z) * laguerre_half_fact(M, z)


def yukawa_kernel_elem(a, b, theta, u):
    """Exact (1/theta) * int_0^inf (k^2/(2pi^2)) [a^2/(k^2+a^2)] [(b th)^2/(k^2+(b th)^2)] sinc(ku) dk."""
    bt = b * theta
    u = np.asarray(u, dtype=np.float64)
    if abs(a - bt) < 1e-8 * max(a, bt):
        # Limit bt -> a: (1/theta) * (a^3 / (8 pi)) exp(-a u)
        return (1.0 / theta) * (a ** 3 / (8.0 * math.pi)) * np.exp(-a * u)
    # (1/theta) * [ a^2 bt^2 / (4 pi u (bt^2 - a^2)) ] * [ exp(-a u) - exp(-bt u) ]
    # Use expm1 for numerical stability at small u or close a, bt
    # exp(-a u) - exp(-bt u) = exp(-a u) * (-expm1(-(bt - a) u))
    diff = bt - a
    num = np.exp(-a * u) * (-np.expm1(-diff * u))
    return (1.0 / theta) * (a * a * bt * bt) / (4.0 * math.pi * (bt + a) * diff * u) * num


def yukawa_delta_cross(a, theta, u):
    """Exact (1/theta) * [a^2/(4pi u) exp(-a u)] + theta^2 * [a^2/(4pi th u) exp(-a th u)]."""
    u = np.asarray(u, dtype=np.float64)
    return (a * a / (4.0 * math.pi * u)) * (np.exp(-a * u) / theta + theta * np.exp(-a * theta * u))


def yukawa_hermite_cross(a_yuk, p, m, theta, u):
    """
    Wait: can we also allow Yukawa and Hermite to mix in the SAME ell=0 block?
    If we keep Yukawa+delta and Hermite+delta as two separate PSD blocks, no cross integral needed!
    Wait: what about exact numerical quadrature of Yukawa-Hermite cross? Not even needed first,
    let's test separate blocks AND see how close to 1.092437 we get!
    """
    pass


def assert_all_formulas():
    print("Verifying all analytic kernel formulas against scipy.integrate.quad...")
    for (p, m1, q, m2, th, u) in [
        (1.3, 0, 2.7, 0, 0.61, 0.45),
        (1.3, 1, 2.7, 2, 0.61, 0.45),
        (0.8, 3, 5.2, 2, 0.33, 1.15),
    ]:
        val = hermite_kernel_elem(p, m1, q, m2, th, np.array([u]))[0]
        ref, _ = quad(
            lambda k: (1.0 / th) * (k**2 / (2.0 * math.pi**2))
            * ((k**2 / (4*p))**m1) * ((k**2 / (4*q*th*th))**m2)
            * math.exp(-k**2 / (4*p) - k**2 / (4*q*th*th)) * math.sin(k*u)/(k*u),
            0.0, np.inf, epsabs=1e-13, epsrel=1e-12, limit=200
        )
        assert abs(val - ref) / max(1.0, abs(ref)) < 1e-10, f"Hermite mismatch: {val} vs {ref}"

    for (p, m1, q, m2, th, u) in [(1.1, 0, 2.4, 1, 0.55, 0.7), (0.7, 2, 3.1, 2, 0.4, 1.3)]:
        val = odd_hermite_kernel_elem(p, m1, q, m2, th, np.array([u]))[0]
        ref, _ = quad(
            lambda k: (1.0 / th) * (k**2 / (2.0 * math.pi**2))
            * (k**2 / (4.0 * math.sqrt(p*q) * th))
            * ((k**2 / (4*p))**m1) * ((k**2 / (4*q*th*th))**m2)
            * math.exp(-k**2 / (4*p) - k**2 / (4*q*th*th)) * math.sin(k*u)/(k*u),
            0.0, np.inf, epsabs=1e-13, epsrel=1e-12, limit=200
        )
        assert abs(val - ref) / max(1.0, abs(ref)) < 1e-10, f"Odd Hermite mismatch: {val} vs {ref}"

    for (a, b, th, u) in [(1.5, 3.2, 0.6, 0.4), (2.0, 4.0, 0.5, 0.8), (5.0, 1.2, 0.25, 0.05)]:
        val = yukawa_kernel_elem(a, b, th, np.array([u]))[0]
        ref, _ = quad(
            lambda k: (1.0 / th) * (k / (2.0 * math.pi**2 * u))
            * (a**2 / (k**2 + a**2)) * ((b*th)**2 / (k**2 + (b*th)**2)),
            0.0, np.inf, weight='sin', wvar=u, limit=200
        )
        assert abs(val - ref) / max(1.0, abs(ref)) < 1e-10, f"Yukawa mismatch ({a},{b},{th},{u}): {val} vs {ref}"

    for (a, th, u) in [(2.3, 0.7, 0.35), (8.0, 0.25, 0.05)]:
        val = yukawa_delta_cross(a, th, np.array([u]))[0]
        ref1, _ = quad(lambda k: (1.0/th)*(k/(2*math.pi**2*u))*(a**2/(k**2+a**2)), 0, np.inf, weight='sin', wvar=u, limit=200)
        ref2, _ = quad(lambda k: (1.0/th)*(k/(2*math.pi**2*u))*((a*th)**2/(k**2+(a*th)**2)), 0, np.inf, weight='sin', wvar=u, limit=200)
        assert abs(val - (ref1 + ref2)) / max(1.0, abs(val)) < 1e-10, f"Yukawa-delta mismatch: {val} vs {ref1+ref2}"

    print("  [PASS] All Hermite (even/odd) and Yukawa + delta closed-form formulas verified!")


def run_solver():
    assert_all_formulas()

    # Grids
    theta_grid = np.unique(np.concatenate([
        np.array([0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3]),
        np.linspace(0.32, 0.96, 17),
        np.array([0.98, 0.99, 0.995, 1.0]),
    ]))
    u_knots = np.unique(np.concatenate([
        np.array([0.0]),
        np.geomspace(1e-4, 0.03, 22),
        np.linspace(0.03, 0.3, 35),
        np.linspace(0.3, 1.5, 45),
        np.linspace(1.5, 3.0, 16),
    ]))
    u_grid = np.unique(np.concatenate([
        np.geomspace(2e-4, 0.03, 22),
        np.linspace(0.03, 0.3, 36),
        np.linspace(0.3, 1.5, 48),
        np.linspace(1.5, 3.0, 14),
    ]))
    nth, nk, nu = len(theta_grid), len(u_knots), len(u_grid)
    print(f"\n=== TRIPLE-BLOCK (DELTA+HERMITE m=0..3) + (ODD HERMITE m=0..2) + (DELTA+YUKAWA) ===")
    print(f"nth={nth}, nu={nu}, nk={nk}, constraints={nth*nu}")

    # Exact piecewise-linear integral cost
    g_cost = np.zeros(nk)
    for k in range(nk - 1):
        a, b = u_knots[k], u_knots[k + 1]
        du = b - a
        g_cost[k] += 4.0 * math.pi * (b * (b**3 - a**3) / 3.0 - (b**4 - a**4) / 4.0) / du
        g_cost[k + 1] += 4.0 * math.pi * ((b**4 - a**4) / 4.0 - a * (b**3 - a**3) / 3.0) / du

    def interp_mat(vals):
        M_int = np.zeros((len(vals), nk))
        for j, uv in enumerate(vals):
            if uv >= u_knots[-1]:
                continue
            idx = max(0, min(nk - 2, np.searchsorted(u_knots, uv, side='right') - 1))
            t = (uv - u_knots[idx]) / (u_knots[idx + 1] - u_knots[idx])
            M_int[j, idx] = 1.0 - t
            M_int[j, idx + 1] = t
        return M_int

    G_u = interp_mat(u_grid)
    G_tu = np.array([interp_mat(th * u_grid) for th in theta_grid])

    n_rows = nth * nu
    rhs = np.zeros(n_rows)
    A_base = np.zeros((n_rows, 1 + nk))
    for i, th in enumerate(theta_grid):
        r0, r1 = i * nu, (i + 1) * nu
        rhs[r0:r1] = -(th ** 3) / u_grid
        A_base[r0:r1, 0] = -(th ** 3) * (1.0 + th)
        A_base[r0:r1, 1:] = -(G_u + (th ** 7) * G_tu[i])

    # Block 1: Delta + Even Hermite (16 widths x m=0,1,2,3 => 65 basis funcs)
    p_even = np.geomspace(0.12, 80.0, 16)
    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2, 3)]
    nE = len(even_pairs)
    # Normalize each basis func by its L^2 norm: ||psi_{p,m}||_2^2 = hermite_kernel_elem(p, m, p, m, 1, 0)
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])

    # Block 2: Odd Hermite (14 widths x m=0,1,2 => 42 basis funcs)
    p_odd = np.geomspace(0.15, 60.0, 14)
    odd_pairs = [(p, m) for p in p_odd for m in (0, 1, 2)]
    nO = len(odd_pairs)
    normO = np.array([math.sqrt(odd_hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in odd_pairs])

    # Block 3: Delta + Yukawa (32 decay constants from 0.2 to 200)
    a_yuk = np.geomspace(0.2, 200.0, 32)
    nY = len(a_yuk)
    normY = np.array([math.sqrt(a**3 / (8.0 * math.pi)) for a in a_yuk])

    print(f"Basis sizes: Even+Delta={nE+1}, Odd={nO}, Yukawa+Delta={nY+1}")
    print("Precomputing pair tensors...", flush=True)
    t0 = time.time()

    # Precompute tensors multiplied by 2*theta^3 for fast pricing and column eval!
    # For Even+Delta: T_E has shape (nE+1, nE+1, n_rows) — too big if dense!
    # Wait: 65*65*2600*8 bytes = 88 MB! TOTALLY FITS IN RAM!!
    # Let's check exact size: (nE+1)=65, n_rows=24*120=2880 -> 65*65*2880*8 = 97 MB!
    # Odd: 42*42*2880*8 = 40 MB!
    # Yukawa+Delta: 33*33*2880*8 = 25 MB!
    # Total RAM ~ 162 MB! SUPER FAST MATMULS!
    th3_grid = np.repeat(2.0 * (theta_grid ** 3), nu)  # (n_rows,)

    TE = np.zeros((nE + 1, nE + 1, n_rows), dtype=np.float64)
    for a_i, (p, m) in enumerate(even_pairs):
        vec = np.concatenate([hermite_delta_cross(p, m, th, u_grid) for th in theta_grid]) * th3_grid / normE[a_i]
        # cross term appears as 2 * H[0, 1+a_i] in w^T H w, while F_reg has 1 * v0 * v_a * cross_a
        TE[0, 1 + a_i] = 0.5 * vec
        TE[1 + a_i, 0] = 0.5 * vec
    for a_i, (p, m1) in enumerate(even_pairs):
        for b_i, (q, m2) in enumerate(even_pairs):
            vec = np.concatenate([hermite_kernel_elem(p, m1, q, m2, th, u_grid) for th in theta_grid]) * th3_grid / (normE[a_i] * normE[b_i])
            TE[1 + a_i, 1 + b_i] = vec
    # Symmetrize TE in (a, b) since w^T TE w only depends on symmetric part!
    TE = 0.5 * (TE + TE.transpose(1, 0, 2))

    TO = np.zeros((nO, nO, n_rows), dtype=np.float64)
    for a_i, (p, m1) in enumerate(odd_pairs):
        for b_i, (q, m2) in enumerate(odd_pairs):
            vec = np.concatenate([odd_hermite_kernel_elem(p, m1, q, m2, th, u_grid) for th in theta_grid]) * th3_grid / (normO[a_i] * normO[b_i])
            TO[a_i, b_i] = vec
    TO = 0.5 * (TO + TO.transpose(1, 0, 2))

    TY = np.zeros((nY + 1, nY + 1, n_rows), dtype=np.float64)
    for a_i, a in enumerate(a_yuk):
        vec = np.concatenate([yukawa_delta_cross(a, th, u_grid) for th in theta_grid]) * th3_grid / normY[a_i]
        TY[0, 1 + a_i] = 0.5 * vec
        TY[1 + a_i, 0] = 0.5 * vec
    for a_i, a in enumerate(a_yuk):
        for b_i, b in enumerate(a_yuk):
            vec = np.concatenate([yukawa_kernel_elem(a, b, th, u_grid) for th in theta_grid]) * th3_grid / (normY[a_i] * normY[b_i])
            TY[1 + a_i, 1 + b_i] = vec
    TY = 0.5 * (TY + TY.transpose(1, 0, 2))

    print(f"Precomputation done in {time.time()-t0:.1f}s!", flush=True)

    # Column generation!
    cols = []
    costs = []
    meta = []  # (block, w)

    def add_col(block, w):
        if block == 'E':
            v = np.einsum('i,ijk,j->k', w, TE, w)
            c = float(w[0] ** 2)
        elif block == 'O':
            v = np.einsum('i,ijk,j->k', w, TO, w)
            c = 0.0
        elif block == 'Y':
            v = np.einsum('i,ijk,j->k', w, TY, w)
            c = float(w[0] ** 2)
        cols.append(v)
        costs.append(c)
        meta.append((block, w.copy()))

    # Seed columns
    w0 = np.zeros(nE + 1); w0[0] = 1.0; add_col('E', w0)
    for i in range(0, nE, 4):
        w = np.zeros(nE + 1); w[0] = 0.5; w[1 + i] = -0.8; add_col('E', w)
    for i in range(0, nO, 4):
        w = np.zeros(nO); w[i] = 1.0; add_col('O', w)
    for i in range(0, nY, 3):
        w = np.zeros(nY + 1); w[0] = 0.5; w[1 + i] = -0.8; add_col('Y', w)

    t1 = time.time()
    for it in range(120):
        A_ub = np.hstack([A_base, np.column_stack(cols)])
        c_vec = np.concatenate([[1.0], g_cost, costs])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed at it={it}: {res.message}"

        obj = res.fun
        alpha = res.x[0]
        g_vals = res.x[1:1 + nk]
        lam = res.x[1 + nk:]
        c0_tot = float(np.dot(lam, costs))
        g_int = float(np.dot(g_vals, g_cost))

        mu = np.maximum(0.0, -res.ineqlin.marginals)
        HE = np.tensordot(TE, mu, axes=([2], [0]))
        HE[0, 0] += 1.0
        HO = np.tensordot(TO, mu, axes=([2], [0]))
        HY = np.tensordot(TY, mu, axes=([2], [0]))
        HY[0, 0] += 1.0

        eE, vE = np.linalg.eigh(HE)
        eO, vO = np.linalg.eigh(HO)
        eY, vY = np.linalg.eigh(HY)
        min_rc = min(eE[0], eO[0], eY[0])

        if it % 5 == 0 or it == 119 or min_rc > -1e-6:
            print(f"  it={it:3d} ({time.time()-t1:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"alpha={alpha:.5f}, c0={c0_tot:.5f}, g_int={g_int:.5f}, "
                  f"rc(E,O,Y)=({eE[0]:.2e},{eO[0]:.2e},{eY[0]:.2e}), ncols={len(cols)}",
                  flush=True)

        if min_rc > -1e-6:
            print("  CONVERGED (all rc > -1e-6)!")
            break

        added = 0
        for block, evals, evecs in [('E', eE, vE), ('O', eO, vO), ('Y', eY, vY)]:
            for k in range(min(3, len(evals))):
                if evals[k] < -1e-7:
                    add_col(block, evecs[:, k])
                    added += 1
        if added == 0:
            break

    # Continuous fine-grid post-check (both theta=1 UEG and 2x finer (theta, u))
    u_fine = np.linspace(1e-4, 3.0, 3000)
    du_f = u_fine[1] - u_fine[0]
    F_ueg = np.zeros_like(u_fine)
    active = np.where(lam > 1e-12)[0]
    # Recompute exact F(1, 1, u_fine)
    for ci in active:
        blk, w = meta[ci]
        if blk == 'E':
            v0, v = w[0], w[1:] / normE
            # cross
            for a_i, (p, m) in enumerate(even_pairs):
                if abs(v[a_i]) > 1e-14:
                    F_ueg += lam[ci] * v0 * v[a_i] * hermite_delta_cross(p, m, 1.0, u_fine)
            # reg
            for a_i, (p, m1) in enumerate(even_pairs):
                if abs(v[a_i]) < 1e-14: continue
                for b_i, (q, m2) in enumerate(even_pairs):
                    if abs(v[b_i]) < 1e-14: continue
                    F_ueg += lam[ci] * v[a_i] * v[b_i] * hermite_kernel_elem(p, m1, q, m2, 1.0, u_fine)
        elif blk == 'O':
            v = w / normO
            for a_i, (p, m1) in enumerate(odd_pairs):
                if abs(v[a_i]) < 1e-14: continue
                for b_i, (q, m2) in enumerate(odd_pairs):
                    if abs(v[b_i]) < 1e-14: continue
                    F_ueg += lam[ci] * v[a_i] * v[b_i] * odd_hermite_kernel_elem(p, m1, q, m2, 1.0, u_fine)
        elif blk == 'Y':
            v0, v = w[0], w[1:] / normY
            for a_i, a in enumerate(a_yuk):
                if abs(v[a_i]) > 1e-14:
                    F_ueg += lam[ci] * v0 * v[a_i] * yukawa_delta_cross(a, 1.0, u_fine)
            for a_i, a in enumerate(a_yuk):
                if abs(v[a_i]) < 1e-14: continue
                for b_i, b in enumerate(a_yuk):
                    if abs(v[b_i]) < 1e-14: continue
                    F_ueg += lam[ci] * v[a_i] * v[b_i] * yukawa_kernel_elem(a, b, 1.0, u_fine)

    q_ueg = np.maximum(0.0, 0.5 / u_fine + F_ueg - alpha)
    C_ueg = alpha + c0_tot + 4.0 * math.pi * np.sum(u_fine**2 * q_ueg) * du_f
    print(f"\n[POST-CHECK] UEG (theta=1) integral = {C_ueg:.7f} (>= C_Dirac = {C_DIRAC:.7f})")
    print(f"[SUMMARY] Smooth Triple-Block C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), vs PS 1.09243721 (diff = {obj - C_PS:+.7f})")

    # Save solution & primal witness
    mu_mat = mu.reshape(nth, nu)
    np.savez(
        "attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond/triple_block_result.npz",
        C=obj, alpha=alpha, c0=c0_tot, g_int=g_int,
        theta_grid=theta_grid, u_grid=u_grid, mu_mat=mu_mat,
        u_knots=u_knots, g_vals=g_vals
    )


if __name__ == "__main__":
    run_solver()
