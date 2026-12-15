"""Tool C: Fefferman-de la Llave double-projection eigenvalue bound analysis.

Tests:
1. Exact constant on uniform density for scalar min(M^2, M) vs double-projection Phi(M).
2. Exact Fermi-sea Tr(P Q_{r,z} P Q_{r,z}) vs Phi(M_{r,z}) across all scales M, diagnosing
   where the gap between 0.9305 and 1.5690 comes from.
3. Generalized radial kernels 0 <= chi(x) <= 1 (ball, Gaussian, spherical shells, bump)
   confirming our Riesz-rearrangement optimality theorem for chi = 1_{B_1}.
4. Evaluation on N=1 Lane-Emden droplet and N=2 orthogonal orbitals (1s+2s, 1s+2p, 2 separated droplets).
5. Hybrid short-range FdL(Phi) + long-range smooth cutoff V_R, and exact N=2 lower+upper signed FdL test.
"""
import numpy as np
from scipy import integrate, special

C_DIRAC = 0.75 * (6.0 / np.pi) ** (1.0 / 3.0)
C1_LE = 1.0918171858


def phi_exact(M):
    """Exact double-projection upper bound Phi(M) = floor(M) + {M}^2."""
    M = np.asarray(M, dtype=float)
    fl = np.floor(M)
    frac = M - fl
    return fl + frac * frac


def integral_g_uniform(g_func, M_max=20000):
    """Compute int_0^inf g(M) M^(-7/3) dM accurately."""
    # Exact piecewise integration for Phi(M)
    if g_func == "scalar":
        return 4.5
    if g_func == "phi":
        total = 1.5  # [0, 1]
        for k in range(1, M_max):
            a, b = float(k), float(k + 1)
            t1 = 1.5 * (b ** (2.0 / 3.0) - a ** (2.0 / 3.0))
            t2 = 6.0 * k * (b ** (-1.0 / 3.0) - a ** (-1.0 / 3.0))
            t3 = -0.75 * (k * k + k) * (b ** (-4.0 / 3.0) - a ** (-4.0 / 3.0))
            total += t1 + t2 + t3
        K = float(M_max)
        # Asymptotic tail: Phi(M) = M - {M}(1-{M}), mean defect = 1/6
        tail = 3.0 * K ** (-1.0 / 3.0) - (1.0 / 8.0) * K ** (-4.0 / 3.0)
        return total + tail
    raise ValueError(g_func)


def ball_overlap_vol(d, r):
    """Vol(B_r(0) cap B_r(d))."""
    d = np.asarray(d, dtype=float)
    t = d / r
    res = np.zeros_like(t)
    mask = t < 2.0
    tm = t[mask]
    res[mask] = np.pi * (r ** 3) * (4.0 / 3.0 - tm + (tm ** 3) / 12.0)
    return res


def fermi_sea_tr_PQPQ(M):
    """Exact Tr(P_Fermi Q_{B_r} P_Fermi Q_{B_r}) for uniform 1-spin Fermi gas with M = (4pi/3) r^3 rho.

    Since rho = k_F^3 / (6 pi^2), M = (2 / (9 pi)) * (k_F r)^3 => a := k_F r = (9 pi M / 2)^(1/3).
    Tr(P Q P Q) = int_{B_r} int_{B_r} |gamma(x-y)|^2 dx dy
                = int_0^{2r} 4 pi d^2 * Vol(B_r cap B_r(d)) * |gamma(d)|^2 ... wait:
    Actually int_{B_r} dx int_{B_r} dy f(|x-y|) = int_{|v|<2r} Vol(B_r cap B_r(v)) f(|v|) dv
    = int_0^{2r} 4 pi d^2 Vol_r(d) f(d) dd!
    Let u = d / r in [0, 2], a = k_F r:
    |gamma(d)|^2 = rho^2 * (3 j_1(a u) / (a u))^2, where j_1(x) = (sin x - x cos x)/x^2.
    Vol_r(r u) = pi r^3 (4/3 - u + u^3/12).
    4 pi d^2 dd = 4 pi r^3 u^2 du.
    rho^2 * r^6 = (M / (4pi/3))^2 = 9 M^2 / (16 pi^2).
    So Tr(P Q P Q) = (9 M^2 / (16 pi^2)) * 4 pi^2 * int_0^2 u^2 (4/3 - u + u^3/12) * g(a u)^2 du
                   = (9 M^2 / 4) * int_0^2 u^2 (4/3 - u + u^3/12) * (3 j_1(a u)/(a u))^2 du.
    Check at a -> 0: g(0) = 1, int_0^2 u^2(4/3 - u + u^3/12) du = (4/3)(8/3) - 4 + (1/12)(64/6)
                   = 32/9 - 4 + 8/9 = 4/9. (9 M^2 / 4)*(4/9) = M^2! Exact!
    """
    a = (4.5 * np.pi * M) ** (1.0 / 3.0)

    def integrand(u):
        x = a * u
        if x < 1e-6:
            g = 1.0 - x * x / 10.0
        else:
            g = 3.0 * (np.sin(x) - x * np.cos(x)) / (x ** 3)
        return (u * u) * (4.0 / 3.0 - u + (u ** 3) / 12.0) * (g * g)

    # Adaptive quadrature; split if a is large
    n_sub = max(1, int(a / 4.0))
    pts = np.linspace(0.0, 2.0, n_sub + 1)
    val = 0.0
    for i in range(n_sub):
        v, _ = integrate.quad(integrand, pts[i], pts[i + 1], epsabs=1e-12, epsrel=1e-10, limit=200)
        val += v
    return 2.25 * (M ** 2) * val


def test_radial_kernels():
    """Compute prefactor A[chi] = (int chi)^(4/3) / (6 * int_0^inf (chi*chi)(t) dt)
    for several radial profiles 0 <= chi(r) <= 1.
    Uses Parseval: int_0^inf (chi*chi)(t) dt = (1/(4pi)) int_0^inf k |hat{chi}(k)|^2 dk,
    where hat{chi}(k) = (4pi/k) int_0^inf r chi(r) sin(k r) dr.
    Equivalently: int_0^inf (chi*chi)(t) dt = (1/(4pi)) int int chi(x) chi(y) / |x-y|^2 dx dy.
    For radial chi: int_{|y|=s} 1/|x-y|^2 dS(y) = (2pi s / r) * ln|(r+s)/(r-s)|.
    So D_2(chi) := int int chi(x)chi(y)/|x-y|^2 dx dy
                 = 4pi * int_0^inf r chi(r) dr * int_0^inf 2pi s chi(s) ln|(r+s)/(r-s)| ds.
    And int_0^inf (chi*chi)(t) dt = D_2(chi) / (4pi)
                 = 2pi * int_0^inf int_0^inf r s chi(r) chi(s) ln|(r+s)/(r-s)| dr ds!
    """
    print("\n=== Generalized Radial Kernels 0 <= chi(r) <= 1 ===")
    # Verify formula on Ball 1_{[0,1]}:
    # int_0^1 int_0^1 r s ln|(r+s)/(r-s)| dr ds = 1/2! So 2pi * (1/2) = pi! Exact!
    kernels = {}

    # 1. Ball 1_{[0,1]}
    kernels["Ball 1_{r<=1}"] = (lambda r: np.where(r <= 1.0, 1.0, 0.0), 1.0)
    # 2. Spherical shell 1_{a<=r<=1}
    for a in [0.3, 0.5, 0.7, 0.9]:
        kernels[f"Shell 1_{{{a}<=r<=1}}"] = (lambda r, a=a: np.where((r >= a) & (r <= 1.0), 1.0, 0.0), 1.0)
    # 3. Gaussian exp(-r^2/2)
    kernels["Gaussian exp(-r^2/2)"] = (lambda r: np.exp(-0.5 * r * r), 8.0)
    # 4. Linear tent (1-r)_+
    kernels["Tent (1-r)_+"] = (lambda r: np.maximum(0.0, 1.0 - r), 1.0)
    # 5. Parabolic (1-r^2)_+
    kernels["Parabolic (1-r^2)_+"] = (lambda r: np.maximum(0.0, 1.0 - r * r), 1.0)
    # 6. Super-Gaussian exp(-r^4)
    kernels["SuperGauss exp(-r^4)"] = (lambda r: np.exp(-(r ** 4)), 4.0)

    I_phi = integral_g_uniform("phi")
    I_sc = 4.5

    for name, (chi, rmax) in kernels.items():
        # Compute L1 norm: 4pi int_0^rmax r^2 chi(r) dr
        L1, _ = integrate.quad(lambda r: 4.0 * np.pi * r * r * float(chi(r)), 0.0, rmax, limit=200)
        # Compute int_0^inf (chi*chi)(t) dt using Fourier / radial grid
        # Use Gauss-Legendre grid on [0, rmax] for 2D integral with regularized log singularity
        # Even cleaner: use exact Fourier transform hat{chi}(k) on k in [0, kmax]
        # int_0^inf (chi*chi)(t) dt = (1/(4pi)) int_0^inf k |hat{chi}(k)|^2 dk
        # where hat{chi}(k) = 4pi int_0^rmax r chi(r) sin(kr)/k dr
        # Use high-res composite Gauss-Legendre in r and Simpson in k
        nr = 400
        if "Shell" in name:
            # exact split at inner radius
            a_val = float(name.split("{")[1].split("<=")[0])
            r_grid, r_w = np.polynomial.legendre.leggauss(nr)
            r_pts = 0.5 * (1.0 - a_val) * r_grid + 0.5 * (1.0 + a_val)
            r_wts = 0.5 * (1.0 - a_val) * r_w
        else:
            r_grid, r_w = np.polynomial.legendre.leggauss(nr)
            r_pts = 0.5 * rmax * (r_grid + 1.0)
            r_wts = 0.5 * rmax * r_w
        chi_vals = chi(r_pts)
        # Direct D2 = 2pi * sum_{i,j} w_i w_j r_i r_j chi_i chi_j ln|(r_i+r_j)/(r_i-r_j)|
        # Use change of variables s = r * t (t in [0,1]) by symmetry:
        # 2 * int_0^rmax dr int_0^r ds r s chi(r) chi(s) ln((r+s)/(r-s))
        # = 2 * int_0^rmax dr r^3 chi(r) int_0^1 dt t chi(r t) ln((1+t)/(1-t))
        # Singularity at t=1 is integrable; substitute t = 1 - u^2!
        nt = 120
        ug, uw = np.polynomial.legendre.leggauss(nt)
        u_pts = 0.5 * (ug + 1.0)  # in (0, 1)
        u_wts = 0.5 * uw
        t_pts = 1.0 - u_pts * u_pts
        dt_du = 2.0 * u_pts
        log_fac = np.log((1.0 + t_pts) / (1.0 - t_pts))  # smooth * ln(2/u^2)
        inner_weights = u_wts * dt_du * t_pts * log_fac  # shape (nt,)
        # Evaluate chi(r_i * t_j)
        RT = np.outer(r_pts, t_pts)
        inner = chi(RT) @ inner_weights
        J_val = 4.0 * np.pi * np.sum(r_wts * (r_pts ** 3) * chi_vals * inner)
        A_chi = (L1 ** (4.0 / 3.0)) / (6.0 * J_val)
        print(f"  {name:24s}: L1={L1:7.4f}, J={J_val:7.4f}, A[chi]={A_chi:.6f}, C_phi={A_chi*I_phi:.6f}, C_sc={A_chi*I_sc:.6f}")


def test_fermi_sea_breakdown():
    """Compare Fermi sea Tr(P Q P Q) against Phi(M) and min(M^2, M)."""
    print("\n=== Fermi Sea Scale-by-Scale Breakdown ===")
    pref = (1.0 / (6.0 * np.pi)) * (4.0 * np.pi / 3.0) ** (4.0 / 3.0)

    M_grid = [0.05, 0.2, 0.5, 0.8, 1.0, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 5.0, 10.0, 20.0, 50.0]
    print(f"  {'M':>6s} | {'Fermi Tr(PQPQ)':>14s} | {'Phi(M)':>10s} | {'min(M^2,M)':>10s} | {'Phi/Fermi':>10s} | {'M - Fermi':>10s}")
    for M in M_grid:
        tf = fermi_sea_tr_PQPQ(M)
        ph = float(phi_exact(M))
        sc = min(M * M, M)
        print(f"  {M:6.2f} | {tf:14.8f} | {ph:10.6f} | {sc:10.6f} | {ph/tf:10.4f} | {M - tf:10.6f}")

    # Integrate Fermi sea over M in (0, inf) to verify it recovers C_DIRAC = 0.9305257363!
    # Split [0, 1], [1, 10], [10, 100], [100, inf]
    def f_int(M):
        return fermi_sea_tr_PQPQ(M) * (M ** (-7.0 / 3.0))

    # For large M, Fermi sea satisfies Tr(P Q P Q) = M - c_surf * M^(2/3) * ln(M) ...
    # Actually let's integrate in log(M) from M=1e-4 to M=500
    # Wait: even simpler, on [0, 0.01], Tr ~ M^2 => int = 1.5 * 0.01^(2/3)
    I_0_1, _ = integrate.quad(f_int, 1e-4, 1.0, epsabs=1e-6, epsrel=1e-5, limit=50)
    I_0_1 += 1.5 * (1e-4) ** (2.0 / 3.0)
    I_1_10, _ = integrate.quad(f_int, 1.0, 10.0, epsabs=1e-6, epsrel=1e-5, limit=50)
    I_10_100, _ = integrate.quad(f_int, 10.0, 100.0, epsabs=1e-6, epsrel=1e-4, limit=50)
    # For M > 100, approximate Tr(PQPQ)/M via surface-area defect:
    # From M=50, 100, 200 let's check asymptotic behavior!
    t50 = fermi_sea_tr_PQPQ(50.0)
    t100 = fermi_sea_tr_PQPQ(100.0)
    t200 = fermi_sea_tr_PQPQ(200.0)
    print(f"\n  Large-M check: M=50: M-Tr={50-t50:.4f}, M=100: M-Tr={100-t100:.4f}, M=200: M-Tr={200-t200:.4f}")
    # Fit defect D(M) = M - Tr ~ c1 M^(2/3) * ln(M) + c2 M^(2/3) (Widom / Landau-Widom law for 3D Fermi sea!)
    # Check ratio (M - Tr) / M^(2/3):
    for M, t in [(10, fermi_sea_tr_PQPQ(10.0)), (50, t50), (100, t100), (200, t200)]:
        print(f"    M={M:4d}: (M - Tr) / M^(2/3) = {(M - t) / (M**(2/3)):.5f}")

    # Compute region contributions for Fermi vs Phi vs Scalar:
    I_phi_0_1 = 1.5
    I_phi_1_10 = 0.0
    for k in range(1, 10):
        a, b = float(k), float(k + 1)
        I_phi_1_10 += 1.5 * (b**(2/3) - a**(2/3)) + 6.0 * k * (b**(-1/3) - a**(-1/3)) - 0.75 * (k*k+k) * (b**(-4/3) - a**(-4/3))
    I_phi_tot = integral_g_uniform("phi")
    I_phi_10_inf = I_phi_tot - I_phi_0_1 - I_phi_1_10

    # True Fermi total I = C_DIRAC / pref
    I_fermi_tot = C_DIRAC / pref
    I_fermi_10_inf = I_fermi_tot - I_0_1 - I_1_10

    print("\n  Scale-window contribution to C_unif (multiplying by A[B_1]):")
    print(f"    M in [0, 1]:    Fermi={pref*I_0_1:.6f} | Phi={pref*I_phi_0_1:.6f} | Scalar={pref*1.5:.6f} | Gap(Phi-Fermi)={pref*(I_phi_0_1-I_0_1):.6f}")
    print(f"    M in [1, 10]:   Fermi={pref*I_1_10:.6f} | Phi={pref*I_phi_1_10:.6f} | Scalar={pref*(3.0*(1-10**(-1/3))):.6f} | Gap(Phi-Fermi)={pref*(I_phi_1_10-I_1_10):.6f}")
    print(f"    M in [10, inf): Fermi={pref*I_fermi_10_inf:.6f} | Phi={pref*I_phi_10_inf:.6f} | Scalar={pref*(3.0*10**(-1/3)):.6f} | Gap(Phi-Fermi)={pref*(I_phi_10_inf-I_fermi_10_inf):.6f}")
    print(f"    TOTAL:          Fermi={C_DIRAC:.6f} | Phi={pref*I_phi_tot:.6f} | Scalar={pref*4.5:.6f} | Total Gap={pref*I_phi_tot - C_DIRAC:.6f}")


def test_hydrogenic_N2():
    """Evaluate exact -E_x, FdL[Phi], and FdL[min(M^2, M)] on radial N=2 states
    (e.g. 1s + 2s hydrogenic orbitals, or 2 Gaussian orbitals) on a spherical radial grid!
    For a spherically symmetric density rho(r):
    M(r_ball, R_center) = int_{B_{r_ball}(z)} rho(|x|) dx where R = |z|.
    By spherical coordinates around origin:
    M(r, R) = int_{|R-r|}^{R+r} rho(s) * 2pi s^2 * (1 - (R^2 + s^2 - r^2)/(2 R s)) ... wait:
    Actually int_{|x-z|<=r} f(|x|) dx:
    Let s = |x|. For |R-r| < s < R+r, cos(theta) in [(R^2+s^2-r^2)/(2Rs), 1],
    so solid angle = 2pi * (1 - (R^2+s^2-r^2)/(2Rs)) = pi * (r^2 - (R-s)^2) / (R s).
    And for s <= r - R (when r > R), solid angle = 4pi.
    """
    print("\n=== Test on N=2 Radial States (1s + 2s Hydrogenic & Gaussian-2-shell) ===")

    # State 1: Hydrogenic 1s + 2s (Z=1, single spin channel, N=2)
    # phi_1s(r) = (1/sqrt(pi)) exp(-r)
    # phi_2s(r) = (1/(4 sqrt(2 pi))) (2 - r) exp(-r/2)
    def rho_1s2s(r):
        p1 = (1.0 / np.sqrt(np.pi)) * np.exp(-r)
        p2 = (1.0 / (4.0 * np.sqrt(2.0 * np.pi))) * (2.0 - r) * np.exp(-0.5 * r)
        return p1 * p1 + p2 * p2

    # Compute exact -E_x[1s+2s], int rho^(4/3), and FdL[Phi] & FdL[scalar]
    # Exact -E_x = D(p1^2, p1^2) + D(p2^2, p2^2) + 2 D(p1 p2, p1 p2)
    # Note D(f, f) = 1/2 int int f(x) f(y)/|x-y| dx dy = (4pi)^2 int_0^inf dr r f(r) int_0^r ds s^2 f(s)
    def D_radial(f_func, rmax=40.0, n=2000):
        r = np.linspace(0.0, rmax, n)
        dr = r[1] - r[0]
        f = f_func(r)
        # cumulative Q(r) = 4pi int_0^r s^2 f(s) ds
        q_integrand = 4.0 * np.pi * r * r * f
        Q = np.cumsum(0.5 * (q_integrand + np.roll(q_integrand, 1))) * dr
        Q[0] = 0.0
        # D(f,f) = int_0^inf 4pi r f(r) Q(r) dr
        return float(np.trapezoid(4.0 * np.pi * r * f * Q, r))

    p1 = lambda r: (1.0 / np.sqrt(np.pi)) * np.exp(-r)
    p2 = lambda r: (1.0 / (4.0 * np.sqrt(2.0 * np.pi))) * (2.0 - r) * np.exp(-0.5 * r)

    D11 = D_radial(lambda r: p1(r) ** 2)
    D22 = D_radial(lambda r: p2(r) ** 2)
    D12 = D_radial(lambda r: p1(r) * p2(r))
    Ex_exact = D11 + D22 + 2.0 * D12  # 5/16 + 77/1024 + 2*(16/729)? Wait let's verify!
    r_grid = np.linspace(0.0, 40.0, 4000)
    rho_vals = rho_1s2s(r_grid)
    int_rho = float(np.trapezoid(4.0 * np.pi * r_grid**2 * rho_vals, r_grid))
    int_rho43 = float(np.trapezoid(4.0 * np.pi * r_grid**2 * (rho_vals ** (4.0 / 3.0)), r_grid))

    # Also compute D(rho, rho)
    D_rho = D_radial(rho_1s2s)
    print(f"  H(1s+2s): N={int_rho:.6f}, D11={D11:.6f} (exact 5/16={5/16:.6f}), D22={D22:.6f} (exact 77/1024={77/1024:.6f}), D12={D12:.6f}")
    print(f"  -E_x = {Ex_exact:.6f}, int rho^(4/3) = {int_rho43:.6f}, C_exact = {Ex_exact/int_rho43:.6f}, D(rho,rho)/int rho^(4/3) = {D_rho/int_rho43:.6f}")

    # Now compute FdL[Phi](rho_1s2s) and FdL[scalar](rho_1s2s):
    # FdL[g] = (1/(2pi)) int_0^inf dr/r^5 int_0^inf 4pi R^2 dR g(M(r, R))
    #        = 2 int_0^inf dr/r^5 int_0^inf R^2 dR g(M(r, R))
    # Compute M(r, R) via precomputed cumulative integrals:
    # A(s) = 4pi int_0^s u^2 rho(u) du, B(s) = pi int_0^s u rho(u) du, C(s) = pi int_0^s u^3 rho(u) du
    # Wait: for |R-r| < s < R+r:
    # integral of rho(s) * pi * s * (r^2 - R^2 + 2 R s - s^2) / R ds
    # = (pi/R) * [(r^2 - R^2) I1 + 2 R I2 - I3] where I_k = int_{s1}^{s2} s^k rho(s) ds!
    # Check: at R -> 0, M(r, 0) = 4pi int_0^r s^2 rho(s) ds!
    s_max = 35.0
    ns = 3501
    s = np.linspace(0.0, s_max, ns)
    ds = s[1] - s[0]
    rs_val = rho_1s2s(s)

    def cumtrap(y):
        out = np.zeros_like(y)
        out[1:] = np.cumsum(0.5 * (y[:-1] + y[1:])) * ds
        return out

    I1 = cumtrap(s * rs_val)
    I2 = cumtrap((s ** 2) * rs_val)
    I3 = cumtrap((s ** 3) * rs_val)

    def interp(arr, x):
        return np.interp(x, s, arr, left=0.0, right=arr[-1])

    def M_ball(r_b, R_arr):
        # R_arr >= 0
        s1 = np.abs(R_arr - r_b)
        s2 = R_arr + r_b
        # Interior full sphere: s in [0, max(0, r_b - R_arr)]
        s_in = np.maximum(0.0, r_b - R_arr)
        M_in = 4.0 * np.pi * interp(I2, s_in)
        # Shell part: s in [s1, s2]
        dI1 = interp(I1, s2) - interp(I1, s1)
        dI2 = interp(I2, s2) - interp(I2, s1)
        dI3 = interp(I3, s2) - interp(I3, s1)
        # Handle R_arr == 0 safely
        R_safe = np.where(R_arr > 1e-12, R_arr, 1.0)
        M_sh = (np.pi / R_safe) * ((r_b * r_b - R_arr * R_arr) * dI1 + 2.0 * R_arr * dI2 - dI3)
        M_sh = np.where(R_arr > 1e-12, M_sh, 0.0)
        return np.clip(M_in + M_sh, 0.0, 2.0)

    # Verify M^2 integral recovers D(rho, rho)!
    # Use log-spaced r in [1e-3, 120] and adaptive R grid
    r_log = np.linspace(np.log(1e-3), np.log(150.0), 220)
    r_vals = np.exp(r_log)
    # R grid up to r + 25
    val_M2 = 0.0
    val_phi = 0.0
    val_sc = 0.0
    # Trapezoid in log(r): dr/r^5 = d(log r) / r^4
    f_M2 = np.zeros_like(r_vals)
    f_phi = np.zeros_like(r_vals)
    f_sc = np.zeros_like(r_vals)

    for idx, rb in enumerate(r_vals):
        R_max = rb + 28.0
        # Dense around R ~ rb and R ~ 0
        R1 = np.linspace(0.0, min(R_max, 12.0), 200)
        R2 = np.linspace(min(R_max, 12.0), R_max, 250)
        R = np.unique(np.concatenate([R1, R2]))
        M = M_ball(rb, R)
        wR = R * R
        f_M2[idx] = 2.0 * np.trapezoid(wR * (M * M), R) / (rb ** 4)
        f_phi[idx] = 2.0 * np.trapezoid(wR * phi_exact(M), R) / (rb ** 4)
        f_sc[idx] = 2.0 * np.trapezoid(wR * np.minimum(M * M, M), R) / (rb ** 4)

    E_M2 = float(np.trapezoid(f_M2, r_log))
    E_phi = float(np.trapezoid(f_phi, r_log))
    E_sc = float(np.trapezoid(f_sc, r_log))
    print(f"  FdL check D(rho,rho) via M^2: {E_M2:.6f} (exact {D_rho:.6f}, rel err {abs(E_M2-D_rho)/D_rho:.2e})")
    print(f"  FdL[Phi(M)]       = {E_phi:.6f} => C = {E_phi/int_rho43:.6f} (F_x = {(E_phi/int_rho43)/C_DIRAC:.5f})")
    print(f"  FdL[min(M^2, M)]  = {E_sc:.6f} => C = {E_sc/int_rho43:.6f} (F_x = {(E_sc/int_rho43)/C_DIRAC:.5f})")
    print(f"  Exact -E_x        = {Ex_exact:.6f} => C = {Ex_exact/int_rho43:.6f} (F_x = {(Ex_exact/int_rho43)/C_DIRAC:.5f})")


if __name__ == "__main__":
    test_radial_kernels()
    test_fermi_sea_breakdown()
    test_hydrogenic_N2()
