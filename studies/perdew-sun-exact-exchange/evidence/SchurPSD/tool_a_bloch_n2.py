"""Tool A: Grassmannian / Bloch-sphere geometry for arbitrary non-spherical N=2 (and general N),
plus our new Lane-Emden Birman-Schwinger spectral bound B_rho(x,y) = (1/2) rho(x)^(1/3) rho(y)^(1/3) / |x-y|.

Tests:
1. Exact N=1 Lane-Emden droplet solution (solving theta'' + (2/r)theta' + theta^3 = 0) and exact C1 = 1.0918171858.
2. Exact sharp HLS(6/5) constant vs C1, and spectrum of B_rho (nu_0, nu_1, nu_{perp, rho^(1/3)})
   on:
   (a) N=1 Lane-Emden droplet (check nu_0(B_{rho_1}) vs C1!)
   (b) Uniform ball of mass N=1 and N=2
   (c) Two separated / overlapping Lane-Emden droplets (mass N=2)
   (d) Hydrogenic 1s+2s, 1s+2p_z, 2p_x+2p_y (non-spherical!)
   (e) Hedgehog / Skyrmion N=2 state n(x) = x/|x| on uniform ball and optimal radial density!
3. Exact evaluation of Pathway A1 (naive drop), Pathway A2 (optimal SO(3) axis + drop cross term on perp axes),
   Pathway A3 (keeping -2 D(f_+, f_-)), and our NEW Birman-Schwinger Spectral Bound:
      -E_x / int rho^(4/3) <= (1/N) D(rho,rho)/int rho^(4/3) + (1 - 1/N) nu_{perp, rho^(1/3)}(B_rho)
   and Ky Fan K_rho bound: -E_x <= mu_0(K_rho) + mu_1(K_rho)!
4. Direct non-spherical axisymmetric (r, z) numerical maximization of -E_x[rho, n] / int rho^(4/3)
   for N=2 to test whether any non-spherical state can beat C1 = 1.091817.
"""
import numpy as np
from scipy import integrate, special, linalg

C_DIRAC = 0.75 * (6.0 / np.pi) ** (1.0 / 3.0)
C1_LE = 1.0918171858


def solve_lane_emden_n3():
    """Solve Lane-Emden equation of index n=3: theta'' + (2/xi) theta' + theta^3 = 0,
    theta(0) = 1, theta'(0) = 0, up to first zero xi_1 ~ 6.89684861937696.
    Recall: rho(r) = theta(r)^3 is the exact N=1 maximizer of D(rho,rho) / (M^(2/3) int rho^(4/3))!
    Wait: check Euler-Lagrange!
      -Delta phi = 4 pi rho,  phi = c rho^(1/3) + mu  =>  rho = ((phi - mu)/c)^3 = theta^3!
      YES! Index n=3 Lane-Emden!
    """
    def rhs(xi, y):
        th, dth = y
        if th <= 0:
            return [dth, 0.0]
        ddth = -(2.0 / xi) * dth - (th ** 3) if xi > 1e-10 else -(th ** 3) / 3.0
        return [dth, ddth]

    def zero_ev(xi, y):
        return y[0]
    zero_ev.terminal = True
    zero_ev.direction = -1

    sol = integrate.solve_ivp(rhs, (1e-8, 10.0), [1.0, 0.0], events=zero_ev,
                              rtol=1e-12, atol=1e-14, dense_output=True)
    xi1 = float(sol.t_events[0][0])
    dth1 = float(sol.y_events[0][0][1])
    # Exact analytical mass & energies of Lane-Emden n=3:
    # M = 4pi int_0^{xi1} xi^2 theta^3 dxi = 4pi (-xi1^2 theta'(xi1))
    M = 4.0 * np.pi * (-(xi1 ** 2) * dth1)
    # Wait: compute D(rho, rho) and int rho^(4/3) directly on fine grid to verify C1 = 1.0918171858!
    xi = np.linspace(0.0, xi1, 4000)
    th = np.maximum(0.0, sol.sol(xi)[0])
    rho = th ** 3
    rho = rho / (4.0 * np.pi * np.trapezoid(xi * xi * rho, xi))  # normalize mass = 1
    # Cumulative charge Q(xi) = 4pi int_0^xi s^2 rho(s) ds
    q_int = 4.0 * np.pi * xi * xi * rho
    Q = np.zeros_like(xi)
    Q[1:] = np.cumsum(0.5 * (q_int[:-1] + q_int[1:]) * np.diff(xi))
    D_val = float(np.trapezoid(4.0 * np.pi * xi * rho * Q, xi))
    I43 = float(np.trapezoid(4.0 * np.pi * xi * xi * (rho ** (4.0 / 3.0)), xi))
    C1_num = D_val / I43
    print(f"=== Lane-Emden (n=3) N=1 Exact Check ===")
    print(f"  xi_1 = {xi1:.10f}, -xi1^2 theta'(xi1) = {-xi1*xi1*dth1:.10f}")
    print(f"  C1_num = {C1_num:.10f} (exact {C1_LE:.10f}, err={abs(C1_num-C1_LE):.2e})")

    # Also compute Sharp HLS constant C_HLS(p=6/5) for (1/2) int int g(x) g(y)/|x-y| dx dy <= C_HLS ||g||_{6/5}^2:
    # Lieb (1983): int int g(x)g(y)/|x-y|^lam dx dy <= C_Lieb ||g||_p^2, p = 2d/(2d-lam) = 6/5 (d=3, lam=1)
    # C_Lieb = pi^(lam/2) * Gamma((d-lam)/2)/Gamma(d - lam/2) * (Gamma(d)/Gamma(d/2))^(1 - lam/d)
    #        = pi^(1/2) * Gamma(1)/Gamma(5/2) * (Gamma(3)/Gamma(3/2))^(2/3)
    C_Lieb_65 = (np.sqrt(np.pi) * special.gamma(1.0) / special.gamma(2.5)
                 * (special.gamma(3.0) / special.gamma(1.5)) ** (2.0 / 3.0))
    C_HLS_half = 0.5 * C_Lieb_65
    print(f"  Sharp HLS(6/5) constant (with 1/2): C_HLS(6/5) = {C_HLS_half:.10f} (vs C1 = {C1_LE:.10f}, ratio = {C_HLS_half/C1_LE:.6f})")
    print(f"  Note: For N=1, ||B_rho||_op <= C_HLS(6/5) = {C_HLS_half:.6f} > C1! (Why? B_rho max uses Aubin-Talenti, not compact Lane-Emden!)")
    return xi1, sol


def radial_birman_schwinger_spectrum(rho_func, rmax, nr=250, l_max=2):
    """Compute exact eigenvalues of B_rho(x,y) = (1/2) rho(x)^(1/3) rho(y)^(1/3) / |x-y|
    and K_rho(x,y) = (1/2) sqrt(rho(x) rho(y)) / |x-y| for a spherically symmetric rho(r),
    decomposed by angular momentum l = 0, 1, ..., l_max!
    For angular momentum l:
      1/|x-y| = sum_{l,m} (4pi/(2l+1)) (r_<^l / r_>^(l+1)) Y_{lm}(x) Y_{lm}^*(y).
    In radial L^2(r^2 dr) -> u(r) = r f(r) in L^2(dr):
      (B_rho^{(l)} u)(r) = (1/2) * (4pi / (2l+1)) * int_0^inf rho(r)^(1/3) rho(s)^(1/3) (r_<^l / r_>^(l+1)) r s u(s) ds!
    Wait: check! For f(x) = (u(r)/r) Y_{lm}(hat{x}), ||f||_{L^2(R^3)}^2 = int_0^inf |u(r)|^2 dr!
    And <f, B_rho f> = (1/2) * (4pi/(2l+1)) int_0^inf int_0^inf u(r) u(s) rho(r)^(1/3) rho(s)^(1/3) (r_<^l / r_>^(l+1)) r s dr ds!
    Check l=0 with u(r) = r rho(r)^(2/3) * sqrt(4pi) (since Y_{00} = 1/sqrt(4pi)):
      ||u||^2 = 4pi int r^2 rho^(4/3) dr = int rho^(4/3) dx!
      <u, B^{(0)} u> = (1/2) * (4pi)^2 int int r^2 s^2 rho(r) rho(s) / max(r,s) dr ds = D(rho, rho)! EXACT!
    """
    # Gauss-Legendre quadrature on [0, rmax]
    xg, wg = np.polynomial.legendre.leggauss(nr)
    r = 0.5 * rmax * (xg + 1.0)
    w = 0.5 * rmax * wg
    sw = np.sqrt(w)
    rho = np.maximum(0.0, rho_func(r))

    mass = float(4.0 * np.pi * np.sum(w * r * r * rho))
    I43 = float(4.0 * np.pi * np.sum(w * r * r * (rho ** (4.0 / 3.0))))

    R_min = np.minimum(r[:, None], r[None, :])
    R_max = np.maximum(r[:, None], r[None, :])

    # Compute D(rho, rho)
    # l=0 kernel: 2pi * r s / max(r,s)
    psi0_B = np.sqrt(4.0 * np.pi) * sw * r * (rho ** (2.0 / 3.0))  # ||psi0_B||^2 = I43
    v_orth_B = np.sqrt(4.0 * np.pi) * sw * r * (rho ** (1.0 / 3.0))  # constraint <h, rho^(1/3)> = 0
    v_orth_B = v_orth_B / np.linalg.norm(v_orth_B)

    K0_base = 2.0 * np.pi * np.outer(sw * r, sw * r) / R_max
    B0 = K0_base * np.outer(rho ** (1.0 / 3.0), rho ** (1.0 / 3.0))
    D_rho = float(psi0_B @ (B0 @ psi0_B))

    # Project B0 onto complement of rho^(1/3)
    P_perp = np.eye(nr) - np.outer(v_orth_B, v_orth_B)
    B0_perp = P_perp @ B0 @ P_perp

    eigs_B = {}
    eigs_B[0] = np.sort(linalg.eigvalsh(B0))[::-1][:3]
    nu_perp_l0 = float(linalg.eigvalsh(B0_perp)[-1])

    # Also l >= 1 (automatically orthogonal to radial rho^(1/3)!)
    nu_perp_all = nu_perp_l0
    for l in range(1, l_max + 1):
        Kl_base = (2.0 * np.pi / (2 * l + 1)) * np.outer(sw * r, sw * r) * ((R_min ** l) / (R_max ** (l + 1)))
        Bl = Kl_base * np.outer(rho ** (1.0 / 3.0), rho ** (1.0 / 3.0))
        ev = np.sort(linalg.eigvalsh(Bl))[::-1][:3]
        eigs_B[l] = ev
        if ev[0] > nu_perp_all:
            nu_perp_all = float(ev[0])

    # Also compute K_rho = (1/2) sqrt(rho(x) rho(y)) / |x-y| top eigenvalues (l=0 and l=1)
    K0 = K0_base * np.outer(np.sqrt(rho), np.sqrt(rho))
    K1 = (2.0 * np.pi / 3.0) * np.outer(sw * r, sw * r) * (R_min / (R_max ** 2)) * np.outer(np.sqrt(rho), np.sqrt(rho))
    mu0_K = float(linalg.eigvalsh(K0)[-1])
    mu1_K_l0 = float(linalg.eigvalsh(K0)[-2])
    mu1_K_l1 = float(linalg.eigvalsh(K1)[-1])
    mu1_K = max(mu1_K_l0, mu1_K_l1)

    return {
        "mass": mass, "I43": I43, "D_rho": D_rho,
        "D_over_I43": D_rho / I43,
        "eigs_B": eigs_B,
        "nu_perp_l0": nu_perp_l0,
        "nu_perp_all": nu_perp_all,
        "B_bound_N2": 0.5 * (D_rho / I43) + 0.5 * nu_perp_all,
        "K_bound_N2": (mu0_K + mu1_K) / I43,
        "mu0_K": mu0_K / I43, "mu1_K": mu1_K / I43,
    }


def test_radial_and_hedgehog(xi1, sol):
    print("\n=== Test Birman-Schwinger B_rho & K_rho Spectral Bounds on Radial Densities ===")

    # Helper for Lane-Emden density of mass M
    xi_tab = np.linspace(0.0, xi1, 2000)
    th_tab = np.maximum(0.0, sol.sol(xi_tab)[0])
    rho1_raw = th_tab ** 3
    m_raw = float(4.0 * np.pi * np.trapezoid(xi_tab ** 2 * rho1_raw, xi_tab))

    def le_rho(r, M=1.0):
        th = np.interp(r, xi_tab, th_tab, left=1.0, right=0.0)
        return (M / m_raw) * (th ** 3)

    # 1. N=1 Lane-Emden droplet
    res_le1 = radial_birman_schwinger_spectrum(lambda r: le_rho(r, 1.0), xi1, nr=200)
    print(f"\n  [N=1 Lane-Emden droplet (mass=1)]")
    print(f"    D/I43 = {res_le1['D_over_I43']:.6f} (exact C1={C1_LE:.6f})")
    print(f"    B_rho eigs (l=0): {np.round(res_le1['eigs_B'][0], 6)}, (l=1): {np.round(res_le1['eigs_B'][1], 6)}")
    print(f"    --> nu_0(B_rho_1) = {res_le1['eigs_B'][0][0]:.6f} (vs C1 = {C1_LE:.6f}, ratio = {res_le1['eigs_B'][0][0]/C1_LE:.6f})")
    print(f"    --> Hence for TWO INFINITELY SEPARATED LE droplets (N=2):")
    print(f"        B_rho spectral bound = 0.5*C1 + 0.5*nu_0(B_rho_1) = {0.5*(C1_LE + res_le1['eigs_B'][0][0]):.6f}")

    # 2. N=2 densities (mass=2):
    densities_N2 = [
        ("Single LE droplet (mass=2)", lambda r: le_rho(r, 2.0), xi1),
        ("Uniform Ball (mass=2)", lambda r: np.where(r <= 1.0, 2.0 / (4.0 * np.pi / 3.0), 0.0), 1.0),
        ("Gaussian exp(-r^2) (mass=2)", lambda r: (2.0 / (np.pi ** 1.5)) * np.exp(-r * r), 6.0),
        ("Hydrogenic 1s+2s (mass=2)",
         lambda r: (1.0 / np.pi) * np.exp(-2.0 * r) + (1.0 / (32.0 * np.pi)) * ((2.0 - r) ** 2) * np.exp(-r), 25.0),
        ("Exponential exp(-r) (mass=2)", lambda r: (2.0 / (8.0 * np.pi)) * np.exp(-r), 25.0),
    ]

    for name, fn, rmax in densities_N2:
        res = radial_birman_schwinger_spectrum(fn, rmax, nr=220)
        # Also compute exact Hedgehog exchange energy on this radial density!
        # -E_x[hedgehog] = 0.5 * D(rho, rho) + 0.5 * D_1(rho, rho)
        # where D_1 = (1/3) * (4pi)^2 * (1/2) int int r^2 s^2 rho(r) rho(s) (r_< / r_>^2) dr ds
        xg, wg = np.polynomial.legendre.leggauss(220)
        r = 0.5 * rmax * (xg + 1.0)
        w = 0.5 * rmax * wg
        rho = np.maximum(0.0, fn(r))
        R_min = np.minimum(r[:, None], r[None, :])
        R_max = np.maximum(r[:, None], r[None, :])
        D1 = (2.0 * np.pi / 3.0) * float((w * r * r * rho) @ ((R_min / (R_max ** 2)) @ (w * r * r * rho)))
        # Wait check factor: 1/2 int int (rho(r) rho(s) / |x-y|) (hat{x}.hat{y}) dx dy
        # = (1/2) * (4pi)^2 * (1/3) int_0^inf int_0^inf r^2 s^2 rho(r) rho(s) (r_< / r_>^2) dr ds
        # Wait: (1/2) * 16 pi^2 / 3 = 8 pi^2 / 3! Let's check with uniform ball R=1, Q=2:
        # 4pi rho = 3 Q = 6. int_0^1 int_0^1 r^2 s^2 (r_</r_>^2) dr ds = 2 int_0^1 dr int_0^r ds s^3 = 2 * (1/20) = 1/10!
        # So (1/2) * (4pi rho)^2 * (1/3) * (1/10) = (1/2) * 36 * (1/30) = 3/5 = 0.6!
        # And HALF of that (from 1/2 sum D(rho n_a)) is 0.3 = (3/40) Q^2 = 3/40 * 4 = 0.3! EXACT!
        D1_exact = (8.0 * np.pi * np.pi / 3.0) * float((w * r * r * rho) @ ((R_min / (R_max ** 2)) @ (w * r * r * rho)))
        Ex_hedge = 0.5 * res["D_rho"] + 0.5 * D1_exact
        C_hedge = Ex_hedge / res["I43"]

        print(f"\n  [{name}]")
        print(f"    (1/2) D(rho,rho)/I43 = {0.5*res['D_over_I43']:.6f},  Exact Hedgehog C = {C_hedge:.6f} (F_x = {C_hedge/C_DIRAC:.5f})")
        print(f"    nu_perp(B_rho): l=0 -> {res['nu_perp_l0']:.6f}, l=1 -> {res['eigs_B'][1][0]:.6f}, max -> {res['nu_perp_all']:.6f}")
        print(f"    OUR B_rho Spectral Bound (N=2):  C <= {res['B_bound_N2']:.6f}  (vs C1 = {C1_LE:.6f}, diff = {res['B_bound_N2']-C1_LE:+.6f})")
        print(f"    OUR K_rho Ky-Fan Bound (N=2):    C <= {res['K_bound_N2']:.6f}  (mu0={res['mu0_K']:.5f}, mu1={res['mu1_K']:.5f})")


def test_optimal_hedgehog_radial():
    """Find the EXACT radial density rho(r) maximizing -E_x[hedgehog] / int rho^(4/3)!"""
    nr = 200
    rmax = 10.0
    xg, wg = np.polynomial.legendre.leggauss(nr)
    r = 0.5 * rmax * (xg + 1.0)
    w = 0.5 * rmax * wg
    R_min = np.minimum(r[:, None], r[None, :])
    R_max = np.maximum(r[:, None], r[None, :])
    # Effective radial kernel: (1/2) * (1/r_> + r_< / (3 r_>^2))
    K_eff = 4.0 * np.pi * np.pi * np.outer(w * r * r, w * r * r) * (1.0 / R_max + R_min / (3.0 * R_max ** 2))
    # Fixed-point power iteration for Lane-Emden with K_eff:
    # Maximize (rho^T K_eff rho) / (sum 4pi w r^2 rho^(4/3)) with sum 4pi w r^2 rho = 2
    rho = np.exp(-0.5 * r * r)
    vw = 4.0 * np.pi * w * r * r
    for _ in range(300):
        rho = rho * (2.0 / np.sum(vw * rho))
        # Potential V(r) = (1 / (4pi w r^2)) * (2 K_eff rho) -> grad of E wrt rho is 2 K_eff rho / vw
        V = (2.0 * (K_eff @ rho)) / vw
        I43 = np.sum(vw * (rho ** (4.0 / 3.0)))
        E = float(rho @ (K_eff @ rho))
        C = E / I43
        # Euler-Lagrange: V(r) = (4/3) C rho^(1/3) + mu  =>  rho_new = [(V - mu)_+ / ((4/3) C)]^3
        # Find mu so that sum vw rho_new = 2
        lo, hi = -10.0, float(np.max(V)) - 1e-9
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            r_try = (np.maximum(0.0, V - mid) / ((4.0 / 3.0) * C)) ** 3
            if np.sum(vw * r_try) > 2.0:
                lo = mid
            else:
                hi = mid
        rho_new = (np.maximum(0.0, V - 0.5 * (lo + hi)) / ((4.0 / 3.0) * C)) ** 3
        rho = 0.5 * rho + 0.5 * rho_new
    I43 = np.sum(vw * (rho ** (4.0 / 3.0)))
    E = float(rho @ (K_eff @ rho))
    C_opt = E / I43
    print(f"\n=== Optimal Radial Hedgehog State (N=2, n(x) = x/|x|) ===")
    print(f"  Max C_hedgehog over all radial rho(r): C = {C_opt:.8f} (F_x = {C_opt/C_DIRAC:.6f}, vs C1 = {C1_LE:.8f})")


def test_nonspherical_N2_states(xi1, sol):
    """Test non-spherical N=2 states on a 3D axisymmetric (cylindrical r_perp, z) grid:
    1. Two Lane-Emden droplets at separation d = 0, 0.5 R, 1.0 R, 1.5 R, 2.0 R, 3.0 R, 5.0 R
       (computing EXACT -E_x for orthogonalized orbitals, AND our B_rho spectral bound,
        AND Pathway A2 Bloch-axis bound!)
    2. Hydrogenic 1s + 2p_z (non-spherical!) and 2p_x + 2p_y!
    """
    print("\n=== Non-Spherical N=2 States: Two-Droplet Merger & Hydrogenic 1s+2p_z ===")
    # Use 3D Cartesian grid? Better: exact cylindrical (rho_cyl, z) quadrature for axisymmetric densities!
    # For axisymmetric f(r, z) and g(r', z'), the azimuthal average of 1/|x-y| is:
    #   int_0^{2pi} dphi / sqrt(r^2 + r'^2 - 2 r r' cos(phi) + (z-z')^2)
    #   = 4 K(m) / sqrt((r + r')^2 + (z - z')^2),  where m = 4 r r' / ((r + r')^2 + (z - z')^2)!
    # Check: K(0) = pi/2, so at r'=0: 4*(pi/2)/sqrt(r^2+(z-z')^2) = 2pi / dist! Exact!
    # And for m=1 (cos(phi) harmonic, e.g. n_1 ~ cos(phi), n_2 ~ sin(phi)):
    #   int_0^{2pi} cos(phi) dphi / dist = (4 / sqrt((r+r')^2+(z-z')^2)) * [ ((2-m)/m) K(m) - (2/m) E(m) ]!

    # Build a clean axisymmetric grid (nr_c = 22, nz_c = 44 -> 968 grid points; 968x968 matrix is fast!)
    # First test Two Lane-Emden droplets of radius R = 1 (rescaled xi1 -> 1) at separation 2*a along z!
    xi_tab = np.linspace(0.0, xi1, 2000)
    th_tab = np.maximum(0.0, sol.sol(xi_tab)[0])
    rho1_unit = th_tab ** 3
    # Rescale r = xi / xi1 in [0, 1], mass = 1:
    r_tab = xi_tab / xi1
    m_u = float(4.0 * np.pi * np.trapezoid(r_tab ** 2 * rho1_unit, r_tab))
    rho1_unit = rho1_unit / m_u

    def psi_le(r_cyl, z, z0):
        dist = np.sqrt(r_cyl * r_cyl + (z - z0) ** 2)
        val = np.interp(dist, r_tab, rho1_unit, left=rho1_unit[0], right=0.0)
        return np.sqrt(np.maximum(0.0, val))

    def build_axisym_kernel(r_max, z_max, nr=22, nz=44):
        rg, rwg = np.polynomial.legendre.leggauss(nr)
        r = 0.5 * r_max * (rg + 1.0)
        wr = 0.5 * r_max * rwg
        zg, zwg = np.polynomial.legendre.leggauss(nz)
        z = z_max * zg
        wz = z_max * zwg
        RR, ZZ = np.meshgrid(r, z, indexing="ij")
        WR, WZ = np.meshgrid(wr, wz, indexing="ij")
        rf = RR.ravel()
        zf = ZZ.ravel()
        # Volume element: 2 pi r dr dz
        vol = (2.0 * np.pi * rf * WR.ravel() * WZ.ravel())
        # Coulomb kernel D(f,g) = 1/2 int int f(x)g(y)/|x-y| dx dy
        # = 1/2 sum_{i,j} (r_i wr_i wz_i) (r_j wr_j wz_j) (2pi) * [4 K(m) / S] f_i g_j
        # Note vol_i = 2pi r_i wr_i wz_i, so:
        # 1/2 * (vol_i * vol_j / (2pi)) * (4 K(m) / S) = vol_i * vol_j * (K(m) / (pi S))!
        # Check at r_j -> 0: K(0) = pi/2, so vol_i vol_j * (1 / (2 S)) = (1/2) vol_i vol_j / dist! EXACT!
        S2 = (rf[:, None] + rf[None, :]) ** 2 + (zf[:, None] - zf[None, :]) ** 2
        S = np.sqrt(np.maximum(S2, 1e-12))
        m = np.clip(4.0 * rf[:, None] * rf[None, :] / np.maximum(S2, 1e-12), 0.0, 1.0 - 1e-10)
        # Regularize diagonal i==j using effective cell self-energy:
        # On a toroidal ring of cross-section A_i = wr_i * wz_i, effective radius a_i = sqrt(A_i / pi)
        # Replace diagonal S_ii with effective distance:
        Km = special.ellipk(m)
        # Regularize diagonal: replace m_ii using small offset delta^2 = (wr*wz)/pi
        delta2 = (WR.ravel() * WZ.ravel()) / np.pi
        S2_reg = S2 + np.diag(delta2)
        S_reg = np.sqrt(S2_reg)
        m_reg = np.clip(4.0 * rf[:, None] * rf[None, :] / S2_reg, 0.0, 1.0 - 1e-9)
        K_mat = special.ellipk(m_reg) / (np.pi * S_reg)  # D(f,g) = (vol*f)^T K_mat (vol*g)
        return rf, zf, vol, K_mat

    # Verify accuracy on single LE droplet (z0 = 0):
    rf, zf, vol, K_mat = build_axisym_kernel(1.1, 1.1, nr=22, nz=44)
    rho_test = psi_le(rf, zf, 0.0) ** 2
    rho_test /= np.sum(vol * rho_test)
    D_t = float((vol * rho_test) @ (K_mat @ (vol * rho_test)))
    I43_t = float(np.sum(vol * (rho_test ** (4.0 / 3.0))))
    print(f"  Axisymmetric grid accuracy check on N=1 LE droplet: C = {D_t/I43_t:.6f} (exact {C1_LE:.6f}, rel err {abs(D_t/I43_t - C1_LE)/C1_LE:.2e})")

    # Now scan Two Lane-Emden droplets at center-to-center distance d = 2*a (radii R=1):
    print(f"\n  {'Sep d/R':>8s} | {'Exact C':>9s} | {'F_x':>8s} | {'0.5 D/I43':>9s} | {'B_rho Bnd':>9s} | {'Path A2':>9s} | {'Overlap S12':>11s}")
    print("  " + "-" * 80)
    for d in [0.2, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0]:
        a = 0.5 * d
        z_max = a + 1.15
        rf, zf, vol, K_mat = build_axisym_kernel(1.15, z_max, nr=20, nz=46)
        u1 = psi_le(rf, zf, +a)
        u2 = psi_le(rf, zf, -a)
        u1 /= np.sqrt(np.sum(vol * u1 * u1))
        u2 /= np.sqrt(np.sum(vol * u2 * u2))
        S12 = float(np.sum(vol * u1 * u2))
        # Löwdin symmetric orthogonalization!
        p_plus = (u1 + u2) / np.sqrt(2.0 * (1.0 + S12))
        p_minus = (u1 - u2) / np.sqrt(2.0 * (1.0 - S12))
        # Rotate back to localized basis: phi1 = (p_plus + p_minus)/sqrt(2), phi2 = (p_plus - p_minus)/sqrt(2)
        phi1 = (p_plus + p_minus) / np.sqrt(2.0)
        phi2 = (p_plus - p_minus) / np.sqrt(2.0)
        rho = phi1 ** 2 + phi2 ** 2
        I43 = float(np.sum(vol * (rho ** (4.0 / 3.0))))

        # Exact exchange energy: D(phi1^2) + D(phi2^2) + 2 D(phi1 phi2)
        f11 = vol * (phi1 ** 2)
        f22 = vol * (phi2 ** 2)
        f12 = vol * (phi1 * phi2)
        Ex = float(f11 @ (K_mat @ f11) + f22 @ (K_mat @ f22) + 2.0 * (f12 @ (K_mat @ f12)))
        D_rho = float((vol * rho) @ (K_mat @ (vol * rho)))

        # Compute Pathway A2 bound (choosing localized axis e3 -> phi1, phi2, dropping -2 D(f1+, f1-)):
        # -E_x <= C1 int (phi1^(8/3) + phi2^(8/3)) + (1/2) * 2^(-2/3) * C1 * M1^(2/3) * int |2 phi1 phi2|^(4/3)
        M1 = float(np.sum(vol * np.abs(2.0 * phi1 * phi2)))
        I_a2 = (np.sum(vol * (phi1 ** (8.0 / 3.0) + phi2 ** (8.0 / 3.0)))
                + 0.5 * (2.0 ** (-2.0 / 3.0)) * (M1 ** (2.0 / 3.0)) * np.sum(vol * (np.abs(2.0 * phi1 * phi2) ** (4.0 / 3.0))))
        C_A2 = C1_LE * float(I_a2) / I43

        # Compute OUR B_rho spectral bound on the axisymmetric grid (m=0 sector)!
        # Note B_rho matrix in L^2(vol): M_{ij} = sqrt(vol_i vol_j) rho_i^(1/3) rho_j^(1/3) K_mat_{ij}
        sv = np.sqrt(vol)
        wB = sv * (rho ** (1.0 / 3.0))
        B_mat = K_mat * np.outer(wB, wB)
        v_orth = sv * (rho ** (1.0 / 3.0))
        v_orth /= np.linalg.norm(v_orth)
        P_perp = np.eye(len(rf)) - np.outer(v_orth, v_orth)
        B_perp = P_perp @ B_mat @ P_perp
        nu_perp = float(linalg.eigvalsh(B_perp)[-1])
        C_B = 0.5 * (D_rho / I43) + 0.5 * nu_perp

        print(f"  {d:8.2f} | {Ex/I43:9.6f} | {(Ex/I43)/C_DIRAC:8.5f} | {0.5*D_rho/I43:9.6f} | {C_B:9.6f} | {C_A2:9.6f} | {S12:11.6f}")

    # Also test Hydrogenic 1s + 2p_z (non-spherical density and orbitals!)
    rf, zf, vol, K_mat = build_axisym_kernel(14.0, 14.0, nr=24, nz=48)
    r3 = np.sqrt(rf ** 2 + zf ** 2)
    p1s = (1.0 / np.sqrt(np.pi)) * np.exp(-r3)
    p2pz = (1.0 / (4.0 * np.sqrt(2.0 * np.pi))) * zf * np.exp(-0.5 * r3)
    p1s /= np.sqrt(np.sum(vol * p1s ** 2))
    p2pz /= np.sqrt(np.sum(vol * p2pz ** 2))
    rho = p1s ** 2 + p2pz ** 2
    I43 = float(np.sum(vol * (rho ** (4.0 / 3.0))))
    f11, f22, f12 = vol * (p1s ** 2), vol * (p2pz ** 2), vol * (p1s * p2pz)
    Ex = float(f11 @ (K_mat @ f11) + f22 @ (K_mat @ f22) + 2.0 * (f12 @ (K_mat @ f12)))
    D_rho = float((vol * rho) @ (K_mat @ (vol * rho)))
    sv = np.sqrt(vol)
    wB = sv * (rho ** (1.0 / 3.0))
    B_mat = K_mat * np.outer(wB, wB)
    v_orth = wB / np.linalg.norm(wB)
    B_perp = (np.eye(len(rf)) - np.outer(v_orth, v_orth)) @ B_mat @ (np.eye(len(rf)) - np.outer(v_orth, v_orth))
    nu_perp = float(linalg.eigvalsh(B_perp)[-1])
    C_B = 0.5 * (D_rho / I43) + 0.5 * nu_perp
    M1 = float(np.sum(vol * np.abs(2.0 * p1s * p2pz)))
    C_A2 = C1_LE * float(np.sum(vol * (p1s**(8/3) + p2pz**(8/3))) + 0.5 * (2**(-2/3)) * (M1**(2/3)) * np.sum(vol * (np.abs(2*p1s*p2pz)**(4/3)))) / I43
    print(f"\n  [Hydrogenic 1s + 2p_z (non-spherical N=2)]")
    print(f"    Exact C = {Ex/I43:.6f} (F_x = {(Ex/I43)/C_DIRAC:.5f}),  0.5 D/I43 = {0.5*D_rho/I43:.6f}")
    print(f"    B_rho spectral bound (m=0): {C_B:.6f},  Pathway A2 bound: {C_A2:.6f}")


if __name__ == "__main__":
    xi1, sol = solve_lane_emden_n3()
    test_radial_and_hedgehog(xi1, sol)
    test_optimal_hedgehog_radial()
    test_nonspherical_N2_states(xi1, sol)
