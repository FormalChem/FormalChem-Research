"""Tool A (follow-up):
1. Exact comparison: Ising u in [-1, 1] vs Bloch vector n in S^2 on Uniform Ball & LE droplet.
2. Exact box-constrained spectral bound (|u| <= 1, int rho u = 0) on 1s+2s and exp(-r).
3. Fixed Pathway A2 on two-droplet merger and Hydrogenic 1s+2p_z.
4. Direct non-spherical axisymmetric (r, z) variational search over N=2 states (rho, n) to verify
   whether C_max(N=2, arbitrary non-spherical) == C1 = 1.0918171858!
"""
import numpy as np
from scipy import integrate, special, linalg, optimize

C_DIRAC = 0.75 * (6.0 / np.pi) ** (1.0 / 3.0)
C1_LE = 1.0918171858


def test_ising_vs_hedgehog_ball():
    """On a uniform ball B_1 of mass Q=2:
    Compare:
      - Hedgehog n(x) = x/|x| (S^2 vector): sum_a D(rho n_a, rho n_a) = 3 * D(rho cos(th), rho cos(th))
      - Ising hemisphere u(x) = sgn(z) (in {-1, +1}): D(rho sgn(z), rho sgn(z)) = sum_{l odd} c_l^2 D_l!
    For uniform ball R=1, 1/|x-y| = sum_l (r_<^l / r_>^(l+1)) P_l(x.y):
      int_0^1 dr int_0^1 ds r^2 s^2 (r_<^l / r_>^(l+1))
      = 2 int_0^1 dr r^(1-l) int_0^r ds s^(l+2) = 2/(l+3) * int_0^1 r^4 dr = 2 / (5 (l+3))!
    Wait: check l=0: 2/(5*3) = 2/15. (1/2)*(4pi rho)^2 * (2/15) = (1/2)*(3Q)^2*(2/15) = 3/5 Q^2! EXACT!
    Check l=1: 2/(5*4) = 1/10. With 1/(2l+1) = 1/3: (1/2)*(3Q)^2*(1/3)*(1/10) = 3/20 Q^2!
    Now for u(x) = sgn(cos(theta)):
      c_l = ((2l+1)/2) int_{-1}^1 sgn(mu) P_l(mu) dmu = (2l+1) int_0^1 P_l(mu) dmu (for odd l).
      And D(rho u, rho u) = sum_{l odd} (c_l^2 / (2l+1)) * (1/2)*(3Q)^2 * (2 / (5(l+3)))!
    Wait: check for f(x) = P_l(cos(theta)):
      D(rho P_l, rho P_l) = (1/2) * (4pi rho)^2 * (1/(2l+1))^2 * (2/(5(l+3)))?
      WAIT: check the (2l+1) normalization!!
      int_{S^2} P_l(x.y) P_l(x.e_z) dOmega_x / (4pi) = (1/(2l+1)) P_l(y.e_z).
      Then int_{S^2} P_l(y.e_z)^2 dOmega_y / (4pi) = 1/(2l+1)!
      So D(rho P_l, rho P_l) = (1/2) * (4pi rho)^2 * (1/(2l+1))^2 * (2 / (5(l+3)))!
      Check for Hedgehog: sum_{a=1}^3 D(rho n_a) = 3 * D(rho P_1) = 3 * (1/2)*(3Q)^2 * (1/9) * (2/20) = (3/20) Q^2! EXACT!
      Check for Ising sgn(z) = sum_{l odd} c_l P_l:
      D(rho sgn(z)) = sum_{l odd} c_l^2 D(rho P_l) = (1/2)*(3Q)^2 * sum_{l odd} (c_l / (2l+1))^2 * (2 / (5(l+3)))!
    """
    print("=== Ising u in {-1, +1} vs Bloch Hedgehog n in S^2 on Uniform Ball (Q=2) ===")
    # Compute int_0^1 P_l(mu) dmu = (-1)^((l-1)/2) * (l-2)!! / (2^((l+1)/2) * ((l+1)/2)!) ... use quadrature!
    I_hedge_coeff = 3.0 * (1.0 / 9.0) * (2.0 / 20.0)  # = 1/30 -> times 4.5 Q^2 = 3/20 Q^2
    I_ising_coeff = 0.0
    for l in range(1, 100, 2):
        # c_l / (2l+1) = int_0^1 P_l(mu) dmu
        # Exact formula: int_0^1 P_{2k+1}(mu) dmu = (-1)^k * (2k)! / (2^(2k+1) k! (k+1)!)
        k = (l - 1) // 2
        val = ((-1) ** k) * special.comb(2 * k, k, exact=False) / ((2.0 ** (2 * k + 1)) * (k + 1))
        I_ising_coeff += (val ** 2) * (2.0 / (5.0 * (l + 3.0)))

    # Multiply by (1/2)*(3Q)^2 = 4.5 Q^2 (Q=2 -> 18) and convert to C = E / I43:
    # Recall D0 = 0.6 Q^2, and 0.5 D0 / I43 = 0.76766847
    scale = 0.76766847 / (0.3 * 4.0)  # converts energy (for Q=2, R=1) to C!
    D0 = 0.6 * 4.0
    D_hedge = 4.5 * 4.0 * I_hedge_coeff
    D_ising = 4.5 * 4.0 * I_ising_coeff
    C_hedge = (0.5 * D0 + 0.5 * D_hedge) * scale
    C_ising = (0.5 * D0 + 0.5 * D_ising) * scale
    print(f"  D(rho n_a) sum (Hedgehog S^2):  {D_hedge:.8f}  => Total C = {C_hedge:.8f}")
    print(f"  D(rho sgn(z)) (Ising {{-1,+1}}):  {D_ising:.8f}  => Total C = {C_ising:.8f}")
    print(f"  Ratio Ising / Hedgehog (exchange part): {D_ising / D_hedge:.8f}  (Ising is STRICTLY SMALLER than S^2 Hedgehog!)")


def test_box_constrained_1s2s():
    """Check whether adding |u(x)| <= 1 (with int rho u = 0) to the B_rho spectral bound
    brings 1s+2s (where unconstrained B_rho gave 1.1221) and exp(-r) (1.0989) BELOW C1 = 1.091817!
    For a radial density rho(r) (l=0 radial u(r) in [-1, 1] with int 4pi r^2 rho(r) u(r) dr = 0):
    Maximize D(rho u, rho u) = (4pi)^2 * (1/2) int int r^2 s^2 rho(r) rho(s) u(r) u(s) / max(r,s) dr ds
    subject to -1 <= u(r) <= 1,  int 4pi r^2 rho(r) u(r) dr = 0!
    Since D(rho u, rho u) is convex quadratic in u, its maximum on the polytope {-1<=u<=1, w^T u = 0}
    is achieved at an extreme point (bang-bang: u(r) in {-1, +1} with 1 or 2 sign changes!).
    """
    print("\n=== Box-Constrained Radial Bound (|u(r)| <= 1, int rho u = 0) on 1s+2s and exp(-r) ===")
    for name, fn, rmax in [
        ("Hydrogenic 1s+2s (mass=2)",
         lambda r: (1.0 / np.pi) * np.exp(-2.0 * r) + (1.0 / (32.0 * np.pi)) * ((2.0 - r) ** 2) * np.exp(-r), 25.0),
        ("Exponential exp(-r) (mass=2)",
         lambda r: (2.0 / (8.0 * np.pi)) * np.exp(-r), 25.0),
        ("Single LE-like (1-r^2)_+^3 (mass=2)",
         lambda r: np.where(r < 1.0, (1.0 - r * r) ** 3, 0.0), 1.0),
    ]:
        nr = 220
        xg, wg = np.polynomial.legendre.leggauss(nr)
        r = 0.5 * rmax * (xg + 1.0)
        w = 0.5 * rmax * wg
        rho = np.maximum(0.0, fn(r))
        vw = 4.0 * np.pi * w * r * r
        mass = float(np.sum(vw * rho))
        rho = rho * (2.0 / mass)
        I43 = float(np.sum(vw * (rho ** (4.0 / 3.0))))

        R_max = np.maximum(r[:, None], r[None, :])
        # D(rho u, rho u) = u^T M u where M_{ij} = (1/2) vw_i rho_i vw_j rho_j / max(r_i, r_j)
        m_vec = vw * rho
        M = 0.5 * np.outer(m_vec, m_vec) / R_max
        D_rho = float(np.sum(M))

        # Find best bang-bang u in {-1, +1} with sum m_vec * u = 0!
        # Test single-cut (inner +1, outer -1) -> EXACT unique radius r_cut where cumulative mass = 1!
        cum_m = np.cumsum(m_vec)
        k_cut = int(np.searchsorted(cum_m, 1.0))
        u_1cut = np.ones(nr)
        u_1cut[k_cut:] = -1.0
        # Fine-tune boundary bin to make sum m_vec u = 0 exact
        rem = float(np.dot(m_vec, u_1cut))
        if k_cut < nr:
            u_1cut[k_cut] -= rem / m_vec[k_cut]
        D_1cut = float(u_1cut @ (M @ u_1cut))

        # Also run projected gradient ascent on u in [-1, 1], m_vec^T u = 0 from 20 random starts!
        rng = np.random.default_rng(7)
        best_D = D_1cut
        for trial in range(20):
            if trial == 0:
                u = u_1cut.copy()
            else:
                u = rng.uniform(-1.0, 1.0, nr)
            for _ in range(150):
                g = M @ u
                # Greedy LP step: max g^T v s.t. -1 <= v <= 1, m_vec^T v = 0!
                # Exact bathtub solution: sort by g_i / m_vec_i!
                ratio = g / np.maximum(m_vec, 1e-30)
                order = np.argsort(ratio)[::-1]
                v = -np.ones(nr)
                acc = 0.0
                for idx in order:
                    if acc + m_vec[idx] <= 1.0:
                        v[idx] = 1.0
                        acc += m_vec[idx]
                    else:
                        # fraction f in [0, 1] gets +1, (1-f) gets -1 => v = 2f - 1
                        f = (1.0 - acc) / m_vec[idx]
                        v[idx] = 2.0 * f - 1.0
                        break
                val = float(v @ (M @ v))
                if val <= float(u @ (M @ u)) + 1e-13:
                    u = v
                    break
                u = v
            val = float(u @ (M @ u))
            if val > best_D:
                best_D = val

        # Also compute exact l=1 unconstrained nu_1(B_rho) (from l=1 harmonic)
        R_min = np.minimum(r[:, None], r[None, :])
        sw = np.sqrt(w)
        B1 = (2.0 * np.pi / 3.0) * np.outer(sw * r, sw * r) * (R_min / (R_max ** 2)) * np.outer(rho ** (1.0 / 3.0), rho ** (1.0 / 3.0))
        nu_l1 = float(linalg.eigvalsh(B1)[-1])

        C_box_l0 = (0.5 * D_rho + 0.5 * best_D) / I43
        C_l1_bnd = 0.5 * (D_rho / I43) + 0.5 * nu_l1
        print(f"  [{name}]")
        print(f"    0.5 D/I43 = {0.5*D_rho/I43:.6f},  0.5 max_{{radial |u|<=1}} D(rho u)/I43 = {0.5*best_D/I43:.6f}")
        print(f"    --> Radial Ising max C = {C_box_l0:.6f}  (vs C1 = {C1_LE:.6f}, margin = {C1_LE - C_box_l0:+.6f}!)")
        print(f"    --> l=1 B_rho bound  C = {C_l1_bnd:.6f}  (vs C1 = {C1_LE:.6f}, margin = {C1_LE - C_l1_bnd:+.6f}!)")


def test_fixed_pathway_a2():
    """Re-run Pathway A2 with abs(phi) fixed on two-droplet merger and 1s+2p_z."""
    print("\n=== Fixed Pathway A2 (Optimal SO(3) axis + dropping -2D(f_+, f_-) on perp axes) ===")
    # Lane-Emden n=3
    def rhs(xi, y):
        th, dth = y
        if th <= 0:
            return [dth, 0.0]
        return [dth, -(2.0 / xi) * dth - th**3 if xi > 1e-10 else -(th**3) / 3.0]
    ev = lambda xi, y: y[0]
    ev.terminal = True
    ev.direction = -1
    sol = integrate.solve_ivp(rhs, (1e-8, 10.0), [1.0, 0.0], events=ev, rtol=1e-11, atol=1e-13, dense_output=True)
    xi1 = float(sol.t_events[0][0])
    r_tab = np.linspace(0.0, 1.0, 2000)
    rho1_u = np.maximum(0.0, sol.sol(r_tab * xi1)[0]) ** 3
    rho1_u /= float(4.0 * np.pi * np.trapezoid(r_tab ** 2 * rho1_u, r_tab))

    def build_grid(rmax, zmax, nr=20, nz=46):
        rg, rw = np.polynomial.legendre.leggauss(nr)
        r = 0.5 * rmax * (rg + 1.0)
        wr = 0.5 * rmax * rw
        zg, zw = np.polynomial.legendre.leggauss(nz)
        z = zmax * zg
        wz = zmax * zw
        RR, ZZ = np.meshgrid(r, z, indexing="ij")
        WR, WZ = np.meshgrid(wr, wz, indexing="ij")
        rf, zf = RR.ravel(), ZZ.ravel()
        vol = 2.0 * np.pi * rf * WR.ravel() * WZ.ravel()
        return rf, zf, vol

    for d in [0.2, 0.5, 1.0, 1.5, 2.0]:
        a = 0.5 * d
        rf, zf, vol = build_grid(1.15, a + 1.15)
        u1 = np.sqrt(np.interp(np.sqrt(rf**2 + (zf - a)**2), r_tab, rho1_u, left=rho1_u[0], right=0.0))
        u2 = np.sqrt(np.interp(np.sqrt(rf**2 + (zf + a)**2), r_tab, rho1_u, left=rho1_u[0], right=0.0))
        u1 /= np.sqrt(np.sum(vol * u1**2))
        u2 /= np.sqrt(np.sum(vol * u2**2))
        S12 = float(np.sum(vol * u1 * u2))
        pp = (u1 + u2) / np.sqrt(2.0 * (1.0 + S12))
        pm = (u1 - u2) / np.sqrt(2.0 * (1.0 - S12))
        phi1 = (pp + pm) / np.sqrt(2.0)
        phi2 = (pp - pm) / np.sqrt(2.0)
        rho = phi1**2 + phi2**2
        I43 = float(np.sum(vol * (rho ** (4.0 / 3.0))))
        M1 = float(np.sum(vol * np.abs(2.0 * phi1 * phi2)))
        I_a2 = (np.sum(vol * (np.abs(phi1) ** (8.0 / 3.0) + np.abs(phi2) ** (8.0 / 3.0)))
                + 0.5 * (2.0 ** (-2.0 / 3.0)) * (M1 ** (2.0 / 3.0)) * np.sum(vol * (np.abs(2.0 * phi1 * phi2) ** (4.0 / 3.0))))
        print(f"  Two-droplet d/R={d:4.2f}: M1={M1:.4f}, Pathway A2 bound = {C1_LE * I_a2 / I43:.6f} (ratio to C1 = {I_a2/I43:.5f})")

    # 1s + 2p_z
    rf, zf, vol = build_grid(14.0, 14.0, 24, 48)
    r3 = np.sqrt(rf**2 + zf**2)
    p1s = (1.0 / np.sqrt(np.pi)) * np.exp(-r3)
    p2pz = (1.0 / (4.0 * np.sqrt(2.0 * np.pi))) * zf * np.exp(-0.5 * r3)
    p1s /= np.sqrt(np.sum(vol * p1s**2))
    p2pz /= np.sqrt(np.sum(vol * p2pz**2))
    # Optimize rotation angle alpha in [0, pi/2] between (p1s, p2pz) for Pathway A2!
    best_ratio = 99.0
    for ang in np.linspace(0.0, np.pi / 2.0, 37):
        q1 = np.cos(ang) * p1s + np.sin(ang) * p2pz
        q2 = -np.sin(ang) * p1s + np.cos(ang) * p2pz
        rho = q1**2 + q2**2
        I43 = float(np.sum(vol * (rho ** (4.0 / 3.0))))
        M1 = float(np.sum(vol * np.abs(2.0 * q1 * q2)))
        I_a2 = (np.sum(vol * (np.abs(q1) ** (8.0 / 3.0) + np.abs(q2) ** (8.0 / 3.0)))
                + 0.5 * (2.0 ** (-2.0 / 3.0)) * (M1 ** (2.0 / 3.0)) * np.sum(vol * (np.abs(2.0 * q1 * q2) ** (4.0 / 3.0))))
        if I_a2 / I43 < best_ratio:
            best_ratio = I_a2 / I43
    print(f"  Hydrogenic 1s+2p_z (best SO(2) rotation): Pathway A2 bound = {C1_LE * best_ratio:.6f} (ratio to C1 = {best_ratio:.5f})")


if __name__ == "__main__":
    test_ising_vs_hedgehog_ball()
    test_box_constrained_1s2s()
    test_fixed_pathway_a2()
