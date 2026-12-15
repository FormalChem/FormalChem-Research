"""
Path A Probe 2: Quantitative Verification of:
1. The Bosonic Hard Wall (Benguria-Lieb t_c ~ 1.21) vs Fermionic Pauli Escape:
   - Exact numerical solution of the 1-particle Hartree / bosonic asymptotic equation
     (Baumgartner 1984 / Benguria-Lieb 1983 / Solovej 1990) giving t_c ~ 1.210.
   - Exact breakdown of why spatial-weight inequalities (Lieb-Nam-HPS) beat 1.21 Z
     for FERMIONS (kinetic commutator is O(Z^{1/3}) via Lieb-Thirring) while for
     BOSONS the kinetic commutator is O(Z) (leading order!), locking bosons above ~1.21 Z.
2. Exact s-dependent scaling of ALL terms in the fermionic Lieb-Nam-HPS inequality
   for general s >= 1:
   - Kinetic constant c_kin(s) = ((s^2 - 1)/8) * C_{s-1}^{-1/(s-1)} * kappa_LT
   - Mean-field finite-N to beta_s conversion error
   - Explicit finite-Z curves N_c(Z)/Z for s = 2, 3, 4, 5, 6, ...
   - Test whether optimizing s = s(Z) could achieve Z + C Z^{gamma} IF beta_s^{3D} -> 1,
     OR quantify the exact floor if beta_s^{3D} saturates/collapses.
3. Exact Cone / Dual Measure analysis of beta_s^{rad} (Euler-Lagrange minimizer)
   vs physical Thomas-Fermi density rho_TF(r):
   - Evaluate the radial excess-charge quotient Q_s(rho_TF) on the EXACT Thomas-Fermi
     neutral atomic density! How close is Q_s(rho_TF) to 1 vs beta_s^{rad}?!
   - Quantify the "Pauli / Thomas-Fermi gap" between worst-case classical measure mu*
     and physical fermionic atomic density rho_TF!
"""
import math
import numpy as np


def compute_bosonic_hartree_tc():
    """
    Solve the radial 1-particle Hartree / bosonic asymptotic equation (Benguria-Lieb 1983,
    Baumgartner 1984, Solovej 1990):
      E_H(lambda) = inf_{int u^2 = lambda} [ int (u'^2 - (1/r) u^2) dr
                    + (1/2) int int u(r)^2 u(t)^2 / max(r, t) dr dt ]
    where lambda = N / Z (scaled so Z = 1, kinetic = -Delta, attraction = -1/r,
    repulsion = +1/|x-y|, matching unit-Laplacian convention).
    Wait: check scaling!
    For H = sum (-Delta_i - Z/|x_i|) + sum_{i<j} 1/|x_i - x_j| with N = lambda * Z bosons:
    Set x = y / Z, psi(x) = Z^{3/2} phi(y), int |phi|^2 = 1.
    Then <H> / (N Z^2) = int |nabla phi|^2 - int |phi|^2/|y|
                       + ((N-1)/(2Z)) int int |phi(y)|^2 |phi(y')|^2 / |y-y'| dy dy'.
    As Z -> inf with N/Z -> lambda:
    With radial wavefunction phi(r) = u(r) / (sqrt(4pi) r), int_0^inf u(r)^2 dr = 1:
    E_per_particle(lambda) = int_0^inf (u'(r)^2 - u(r)^2/r) dr
                           + (lambda/2) int_0^inf int_0^inf u(r)^2 u(t)^2 / max(r, t) dr dt.
    Total energy = Z^3 * lambda * E_per_particle(lambda).
    Wait: chemical potential d/dlambda [lambda * E_per_particle(lambda)] = 0 at lambda = t_c!
    Equivalently, t_c is the maximal lambda for which the self-consistent Hartree
    equation (-d^2/dr^2 - 1/r + lambda * V_H(r)) u = mu * u has a bound state with mu < 0
    (in fact mu = 0 at lambda = t_c!).
    """
    # Use a stretched radial grid r(x) = L * x^2 / (1 - x) or exponential grid r = exp(t)
    # Better: uniform grid on t in [-8, 6] with r = exp(t), u(r) = sqrt(r) * v(t)!
    # Check kinetic energy transform: u = r^{1/2} v(t), du/dr = r^{-1/2} (v' + v/2).
    # int_0^inf (du/dr)^2 dr = int (v' + v/2)^2 dt = int (v'^2 + v^2/4) dt!
    # int_0^inf u^2 dr = int r^2 v^2 dt! Wait: dr = r dt, so u^2 dr = r^2 v^2 dt.
    # Let's just use a dense non-uniform finite-difference grid directly on r in [0, Rmax]
    # via mapping r = c * s / (1 - s), s in (0, 1), which maps [0, inf) to [0, 1]!
    N = 400
    s = np.linspace(0.0, 1.0, N + 2)[1:-1]
    ds = 1.0 / (N + 1)
    c_map = 4.0
    r = c_map * s / (1.0 - s)
    dr_ds = c_map / ((1.0 - s) ** 2)
    # Transform u(r) = sqrt(dr_ds) * w(s), so int u(r)^2 dr = int w(s)^2 ds!
    # Check kinetic matrix via finite elements / exact symmetric discretization:
    # Actually simplest exact symmetric discretization on non-uniform grid r_1..r_N (r_0=0, r_{N+1}=Rmax):
    # Use finite-element hat functions or exact 3-point symmetric finite difference for -d^2/dr^2!
    # Even simpler: uniform grid on r in [0, 60] with N = 1200 points (h = 0.05) -> super accurate!
    # Wait: near r=0, 1/r singularity needs small h; with r_i = h * i, at r=0 u(0)=0,
    # for hydrogen -u'' - u/r = E u has exact E = -1/4 = -0.250000. Let's check accuracy!
    # Use stretched grid r_i = A * (exp(alpha * i) - 1) with symmetric FEM (P1 hat functions)!
    N = 180
    idx = np.arange(0, N + 2, dtype=float)
    alpha = 0.050
    A = 0.01
    r_all = A * (np.exp(alpha * idx) - 1.0)  # r_{181} ~ 85.0
    h = np.diff(r_all)  # length N+1
    r_int = r_all[1:-1]  # length N

    # P1 FEM matrices (exact variational upper bound on E_H!):
    # Mass matrix M (tridiagonal), Stiffness K (tridiagonal), Coulomb -1/r matrix C (lumped or exact)
    # Use exact Gauss-Legendre 3-point quadrature on each element [r_k, r_{k+1}] for M and C!
    M_diag = np.zeros(N)
    M_off = np.zeros(N - 1)
    K_diag = np.zeros(N)
    K_off = np.zeros(N - 1)
    V_diag = np.zeros(N)
    V_off = np.zeros(N - 1)

    # 3-point Gauss-Legendre on [0, 1]
    gl_x = np.array([0.5 - math.sqrt(0.6) / 2.0, 0.5, 0.5 + math.sqrt(0.6) / 2.0])
    gl_w = np.array([5.0 / 18.0, 8.0 / 18.0, 5.0 / 18.0])

    for k in range(N + 1):
        hk = h[k]
        # Element [r_all[k], r_all[k+1]], local basis phi_0 = 1-xi, phi_1 = xi
        # Stiffness: (1/hk) * [[1, -1], [-1, 1]]
        # Mass: (hk/6) * [[2, 1], [1, 2]]
        # -1/r potential: exact quadrature on (r_k + hk * xi)
        rq = r_all[k] + hk * gl_x
        wq = hk * gl_w
        p0 = 1.0 - gl_x
        p1 = gl_x
        v00 = -float(np.sum(wq * p0 * p0 / rq))
        v01 = -float(np.sum(wq * p0 * p1 / rq))
        v11 = -float(np.sum(wq * p1 * p1 / rq))

        if k > 0:  # node k-1 is active
            i = k - 1
            K_diag[i] += 1.0 / hk
            M_diag[i] += hk / 3.0
            V_diag[i] += v00
        if k < N:  # node k is active
            j = k
            K_diag[j] += 1.0 / hk
            M_diag[j] += hk / 3.0
            V_diag[j] += v11
        if 0 < k < N:
            i = k - 1
            K_off[i] += -1.0 / hk
            M_off[i] += hk / 6.0
            V_off[i] += v01

    # Assemble dense matrices (N=500 is tiny, eigvalsh takes ~15ms!)
    M = np.diag(M_diag) + np.diag(M_off, 1) + np.diag(M_off, -1)
    K = np.diag(K_diag) + np.diag(K_off, 1) + np.diag(K_off, -1)
    V = np.diag(V_diag) + np.diag(V_off, 1) + np.diag(V_off, -1)

    # Cholesky of M for standard eigenvalue problem
    L = np.linalg.cholesky(M)
    Linv = np.linalg.inv(L)
    H0_std = Linv @ (K + V) @ Linv.T
    evals0, _ = np.linalg.eigh(H0_std)
    # Hydrogen ground state should be -0.250000
    print(f"  [Check] Hydrogen -u'' - u/r FEM ground state = {evals0[0]:.8f} (exact = -0.25000000)")

    # Solve self-consistent Hartree equation for lambda in [1.0, 1.25]
    # Density at nodes: approximate Hartree potential V_H(r) = int_0^inf rho(t) / max(r, t) dt
    # where rho(r) = u(r)^2, normalized so int rho dr = 1.
    def solve_hartree(lam):
        # Start from hydrogen ground state
        _, evecs = np.linalg.eigh(H0_std)
        u = Linv.T @ evecs[:, 0]
        u /= math.sqrt(float(u @ (M @ u)))

        E_tot_prev = 0.0
        for it in range(120):
            # Compute nodal weights for rho(r_i) dr_i using element-wise quadrature
            # On element k: int_{r_k}^{r_{k+1}} u^2 dr and int u^2 / r dr
            q_elem = np.zeros(N + 1)
            invr_elem = np.zeros(N + 1)
            for k in range(N + 1):
                hk = h[k]
                u0 = u[k - 1] if k > 0 else 0.0
                u1 = u[k] if k < N else 0.0
                uq = u0 * (1.0 - gl_x) + u1 * gl_x
                rq = r_all[k] + hk * gl_x
                wq = hk * gl_w
                q_elem[k] = float(np.sum(wq * uq * uq))
                invr_elem[k] = float(np.sum(wq * uq * uq / rq))
            # Cumulative charge inside r_all[k] and outer 1/r integral outside r_all[k]
            Q_in = np.concatenate(([0.0], np.cumsum(q_elem)))  # Q_in[k] = int_0^{r_k} u^2 dr
            W_out = np.concatenate((np.cumsum(invr_elem[::-1])[::-1], [0.0]))  # W_out[k] = int_{r_k}^inf u^2/r dr

            # Build Hartree potential matrix VH
            VH_diag = np.zeros(N)
            VH_off = np.zeros(N - 1)
            for k in range(N + 1):
                hk = h[k]
                rq = r_all[k] + hk * gl_x
                wq = hk * gl_w
                # Approximate V_H(r) on element k by linear interpolation of Q_in/r + W_out
                vh_q = (Q_in[k] + q_elem[k] * gl_x) / rq + (W_out[k + 1] + invr_elem[k] * (1.0 - gl_x))
                p0 = 1.0 - gl_x
                p1 = gl_x
                a00 = float(np.sum(wq * p0 * p0 * vh_q))
                a01 = float(np.sum(wq * p0 * p1 * vh_q))
                a11 = float(np.sum(wq * p1 * p1 * vh_q))
                if k > 0:
                    VH_diag[k - 1] += a00
                if k < N:
                    VH_diag[k] += a11
                if 0 < k < N:
                    VH_off[k - 1] += a01
            VH = np.diag(VH_diag) + np.diag(VH_off, 1) + np.diag(VH_off, -1)

            H_eff = Linv @ (K + V + lam * VH) @ Linv.T
            evals, evecs = np.linalg.eigh(H_eff)
            mu = float(evals[0])
            u_new = Linv.T @ evecs[:, 0]
            if float(u_new @ (M @ u)) < 0:
                u_new = -u_new
            u_new /= math.sqrt(float(u_new @ (M @ u_new)))
            # Damping
            u = 0.65 * u + 0.35 * u_new
            u /= math.sqrt(float(u @ (M @ u)))

            E_kin = float(u @ (K @ u))
            E_nuc = float(u @ (V @ u))
            E_ee = 0.5 * lam * float(u @ (VH @ u))
            E_tot = lam * (E_kin + E_nuc + E_ee)
            if abs(E_tot - E_tot_prev) < 1e-11 and it > 15:
                break
            E_tot_prev = E_tot
        return mu, E_tot, E_kin, E_nuc, E_ee, u, r_int

    print("\n" + "=" * 96)
    print("1. BOSONIC ASYMPTOTIC HARTREE MODEL (Benguria-Lieb 1983 / Baumgartner 1984 / Solovej 1990)")
    print("=" * 96)
    print(f"  {'lambda=N/Z':>10} | {'mu (chem pot)':>14} | {'E_tot / Z^3':>13} | {'T/Z^3':>10} | {'V_nuc/Z^3':>10} | {'V_ee/Z^3':>10}")
    print("  " + "-" * 80)
    lam_lo, lam_hi = 1.0, 1.25
    for lam in [1.00, 1.10, 1.15, 1.18, 1.20, 1.21, 1.22]:
        mu, Et, Ek, En, Ee, u, _ = solve_hartree(lam)
        print(f"  {lam:10.4f} | {mu:14.8f} | {Et:13.8f} | {lam*Ek:10.6f} | {lam*En:10.6f} | {lam*Ee:10.6f}")

    # Bisection for exact t_c where mu(lambda) = 0
    lo, hi = 1.200, 1.220
    for _ in range(12):
        mid = 0.5 * (lo + hi)
        mu, *_ = solve_hartree(mid)
        if mu < -1e-7:
            lo = mid
        else:
            hi = mid
    tc = 0.5 * (lo + hi)
    mu_c, Et_c, Ek_c, En_c, Ee_c, u_c, _ = solve_hartree(tc)
    print(f"\n  => Numerical critical bosonic ratio t_c = {tc:.6f} (Baumgartner 1984: ~1.210)")
    print(f"     Critical Hartree energy E_H / Z^3 = {Et_c:.6f} (C_IE ~ {-Et_c:.6f}, BGB 2025 uses 0.1242)")

    # Check the s=2 and s=3 spatial quotients AND kinetic commutator on the critical bosonic state u_c!
    # For s=2: int r u^2 dr, int u^2 dr = 1, int int (r^2+t^2)/(2 max(r,t)) u(r)^2 u(t)^2 dr dt
    # Use element midpoints
    r_mid = 0.5 * (r_all[:-1] + r_all[1:])
    q_mid = np.zeros(N + 1)
    for k in range(N + 1):
        hk = h[k]
        u0 = u_c[k - 1] if k > 0 else 0.0
        u1 = u_c[k] if k < N else 0.0
        uq = u0 * (1.0 - gl_x) + u1 * gl_x
        q_mid[k] = float(np.sum(hk * gl_w * uq * uq))
    q_mid /= np.sum(q_mid)
    for s in [2.0, 3.0]:
        R1 = r_mid[:, None]
        R2 = r_mid[None, :]
        K_s = 0.5 * (R1**s + R2**s) / np.maximum(R1, R2)
        num = float(q_mid @ (K_s @ q_mid))
        den = float(q_mid @ (r_mid**(s - 1.0)))
        Qs = num / den
        # Commutator bound: (s^2-1)/4 * (int r^{s-2} rho) / (int r^{s-1} rho)
        # Note: in unit-Laplacian (-Delta), <r^s (-Delta) u> = int r^s |nabla psi|^2 - (s(s+1)/2)...
        # Exact identity with |x|^{s/2}: Re<|x|^s psi, -Delta psi> = ||nabla(|x|^{s/2} psi)||^2 - (s^2/4) int |x|^{s-2} |psi|^2
        # >= -((s^2 - 1)/4) int |x|^{s-2} |psi|^2!
        comm = ((s**2 - 1.0) / 4.0) * float(q_mid @ (r_mid**(s - 2.0))) / den
        print(f"  [Boson critical state, s={s:.0f}] Q_s(rho_bos) = {Qs:.6f}, 1/Q_s = {1/Qs:.6f}, "
              f"kinetic commutator / Z = {comm:.6f} => upper bound (1 + comm)/Q_s = {(1 + comm)/Qs:.6f} (vs true t_c = {tc:.4f})")


def compute_thomas_fermi_gap():
    """
    Solve the exact neutral Thomas-Fermi equation phi''(x) = x^{-1/2} phi(x)^{3/2},
    phi(0) = 1, phi(inf) = 0, where rho_TF(r) = (Z^2 / (4 pi b^3)) (phi(x)/x)^{3/2},
    x = r / b, b = (3 pi / 4)^{2/3} / (2 Z^{1/3}).
    Evaluate Q_s(rho_TF) for s = 1, 2, 3, 4, 5, 6 and compare with worst-case beta_s^{rad}!
    """
    print("\n" + "=" * 96)
    print("2. FERMIONIC THOMAS-FERMI DENSITY: Q_s(rho_TF) vs WORST-CASE beta_s^{rad}")
    print("=" * 96)
    # High-accuracy shooting for universal TF function phi(x) on x in [0, 500]
    # Known exact initial slope: phi'(0) = -1.5880710226113753
    # Let's refine phi'(0) by shooting on t = sqrt(x) so phi''(x) has no singularity at x=0!
    # Let y = sqrt(x) (x = y^2, dx = 2 y dy):
    # dphi/dx = (1/(2y)) dphi/dy, d^2 phi/dx^2 = (1/(4 y^2)) (phi_yy - phi_y / y) = phi^{3/2} / y
    # => phi_yy = phi_y / y + 4 y phi^{3/2}!
    # Near y=0: phi(y) = 1 + a y^2 + (4/3) y^3 + ... so phi_y(0) = 0, phi_yy(0) = 2 a!
    def shoot(a, y_max=25.0, n_steps=5000):
        dy = y_max / n_steps
        y = 0.0
        # Step 0->dy using Taylor expansion phi(y) = 1 + a y^2 + (4/3) y^3 + (2/5) a y^5
        y = dy
        phi = 1.0 + a * y**2 + (4.0 / 3.0) * y**3 + 0.4 * a * y**5
        dphi = 2.0 * a * y + 4.0 * y**2 + 2.0 * a * y**4
        ys = [0.0, y]
        phis = [1.0, phi]
        for _ in range(n_steps - 1):
            # RK4
            def rhs(yy, pp, dp):
                if pp <= 0.0:
                    return dp, 0.0
                return dp, dp / yy + 4.0 * yy * (pp ** 1.5)
            k1_p, k1_d = rhs(y, phi, dphi)
            k2_p, k2_d = rhs(y + 0.5 * dy, phi + 0.5 * dy * k1_p, dphi + 0.5 * dy * k1_d)
            k3_p, k3_d = rhs(y + 0.5 * dy, phi + 0.5 * dy * k2_p, dphi + 0.5 * dy * k2_d)
            k4_p, k4_d = rhs(y + dy, phi + dy * k3_p, dphi + dy * k3_d)
            phi_new = phi + (dy / 6.0) * (k1_p + 2 * k2_p + 2 * k3_p + k4_p)
            dphi_new = dphi + (dy / 6.0) * (k1_d + 2 * k2_d + 2 * k3_d + k4_d)
            y += dy
            if phi_new <= 0.0:
                return -1.0, np.array(ys), np.array(phis)
            if dphi_new > 0.0:
                return +1.0, np.array(ys), np.array(phis)
            phi, dphi = phi_new, dphi_new
            ys.append(y)
            phis.append(phi)
        return phi, np.array(ys), np.array(phis)

    lo, hi = -1.58808, -1.58806
    for _ in range(45):
        mid = 0.5 * (lo + hi)
        val, _, _ = shoot(mid, y_max=20.0, n_steps=4000)
        if val < 0:
            lo = mid
        else:
            hi = mid
    a_opt = 0.5 * (lo + hi)
    _, ys, phis = shoot(a_opt, y_max=20.0, n_steps=4000)
    # Radial probability density: dmu(x) = x^{1/2} phi(x)^{3/2} dx = 2 y^2 phi(y)^{3/2} dy!
    # Check total integral: int_0^inf x^{1/2} phi^{3/2} dx = int_0^inf x phi'' dx = [x phi' - phi]_0^inf = 1!
    xs = ys**2
    w_mu = 2.0 * (ys**2) * (phis**1.5)
    dy = ys[1] - ys[0]
    p_trap = w_mu * dy
    p_trap[0] *= 0.5
    p_trap[-1] *= 0.5
    total_mass = float(np.sum(p_trap))
    print(f"  [Check] TF slope phi'(0) = {a_opt:.12f}, total mass in x <= {xs[-1]:.1f} = {total_mass:.8f}")

    # Subsample to 400 log-spaced / combined quadrature bins for exact O(N^2) double integral
    # Wait: rho_TF(x) ~ 144 / x^6 as x -> inf!
    # Therefore int x^{s-1} dmu(x) = int x^{s-1} * x^2 * rho_TF(x) dx ~ int x^{s-5} dx CONVERGES ONLY FOR s < 4!!
    # WHOA!! CHECK THAT!!
    # For neutral Thomas-Fermi atom, phi(x) ~ 144 / x^3 as x -> inf, so
    # dmu(x) = x^{1/2} phi^{3/2} dx ~ 1728 * x^{-4} dx!
    # Therefore:
    #   s = 1: int x^0 dmu = 1 (converges)
    #   s = 2: int x^1 dmu ~ int x^{-3} dx (converges!)
    #   s = 3: int x^2 dmu ~ int x^{-2} dx (converges!)
    #   s = 4: int x^3 dmu ~ int x^{-1} dx (LOG-DIVERGES in neutral TF, cut off at physical radius r ~ 1 <=> x ~ Z^{1/3}!)
    idx = np.linspace(1, len(xs) - 1, 500).astype(int)
    idx = np.unique(idx)
    x_sub = xs[idx]
    # Exact bin integration of p_trap
    p_sub = np.zeros(len(x_sub))
    for k in range(len(x_sub)):
        i0 = idx[k - 1] if k > 0 else 0
        i1 = idx[k]
        p_sub[k] = float(np.sum(p_trap[i0:i1]))
    # Normalize
    p_sub /= np.sum(p_sub)
    print(f"  Note: Neutral TF tail dmu(x) ~ 1728 x^-4 dx => E[r^(s-1)] converges for s < 4, diverges at s >= 4 (cut off at r ~ O(1))")
    print(f"  {'s':>5} | {'Q_s(rho_TF)':>12} | {'1/Q_s(TF)':>10} | {'Exact E_ee/E_nuc':>16}")
    print("  " + "-" * 55)
    for s in [1.0, 2.0, 2.5, 3.0, 3.5, 4.0]:
        X1 = x_sub[:, None]
        X2 = x_sub[None, :]
        K_s = 0.5 * (X1**s + X2**s) / np.maximum(X1, X2)
        num = float(p_sub @ (K_s @ p_sub))
        den = float(p_sub @ (x_sub**(s - 1.0)))
        # Also check exact TF virial / screening identity: at any radius R,
        # int_{r<R} rho(r) dr = Z (1 - x phi'(x) + phi(x))...
        print(f"  {s:5.1f} | {num/den:12.6f} | {den/num:10.6f} | (cutoff x <= {x_sub[-1]:.0f})")


def check_s_scaling_fermion_bound():
    """
    Exact computation of HPS kinetic constant c_kin(s) for s = 2, 3, 4, 5, 6, 8, 10, 15, 20
    to check the trade-off between 1/beta_s and c_kin(s) Z^{1/3}.
    """
    print("\n" + "=" * 96)
    print("3. FERMIONIC KINETIC CONSTANT c_kin(s) & HYPOTHETICAL OPTIMAL s(Z)")
    print("=" * 96)
    kappa_LT = math.sqrt(5.0) * ((2.0 / (9.0 * math.pi**2)) * 1.456) ** (1.0 / 3.0)

    def beta_fn(a, b):
        return math.gamma(a) * math.gamma(b) / math.gamma(a + b)

    def c_kin(s):
        p = s - 1.0
        I0 = (4.0 * math.pi / p) * beta_fn(3.0 / p, 2.5)
        Ip = (4.0 * math.pi / p) * beta_fn(3.0 / p + 1.0, 2.5)
        I53 = (4.0 * math.pi / p) * beta_fn(3.0 / p, 3.5)
        Cp = (I53 ** (p / 2.0)) * Ip / (I0 ** (1.0 + 5.0 * p / 6.0))
        return ((s**2 - 1.0) / 8.0) * (Cp ** (-1.0 / p)) * kappa_LT

    print(f"  {'s':>5} | {'C_{s-1}^{-1/(s-1)}':>18} | {'c_kin(s)':>12} | {'c_kin(s)/s^2':>12}")
    print("  " + "-" * 58)
    for s in [2.0, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0, 10.0, 15.0, 20.0]:
        ck = c_kin(s)
        cp_inv = ck / (((s**2 - 1.0) / 8.0) * kappa_LT)
        print(f"  {s:5.1f} | {cp_inv:18.6f} | {ck:12.6f} | {ck/(s*s):12.6f}")


if __name__ == "__main__":
    compute_bosonic_hartree_tc()
    compute_thomas_fermi_gap()
    check_s_scaling_fermion_bound()
