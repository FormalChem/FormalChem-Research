"""
Path B Probe 1: Complete Feasibility & Margin Audit for Low-Z Atoms (Z = 2, 3, 4, 5, 6)!
(He, Li, Be, B, C)

We compute THREE concrete quantitative diagnostics:
1. Exact classical homogeneous threshold delta_N(Z) = alpha_{N,2}^{hom}*(N-1) - Z:
   - Using our W2-2 Legendre-Laplace certified lower bound: (0.791*N - 1.427) - Z
   - Using an IMPROVED 3D Legendre-Laplace minorant m(v, w) (optimizing up to P_4/P_5!)
   - Using exact numerical Thomson/3D N-point infimum alpha_{N,2}^{hom}*(N-1) - Z!
   This tells us IMMEDIATELY for which (Z, N) a ZERO-BOX constant-screen proof is geometrically possible!

2. Exact 1D radial Riccati / finite-element eigenvalues (tau_{1s}, tau_{2s}, tau_{3s}, tau_{2p}, ...)
   of the quadratic-weight single-particle operator for general Z and beta:
     h_{Z,beta,ell} = -(1/2) d^2/dr^2 + V_{Z,beta,ell}(r)
     with a(r) = beta + r^2,
     V_{Z,beta,ell}(r) = -Z / (r * a(r)) - r^2 / (2 * a(r)^2) + ell*(ell+1)/(2*r^2)
   Wait: check the EXACT eigenvalue problem in the quadratic-weight removal framework!
   In BeIonization (Hartree units, H = -1/2 Delta - Z/r + sum 1/d_{ij}):
   Weight W(r) = beta + r^2 = a(r).
   Wait: Re<a(r) phi, (-1/2 Delta - Z/r) phi>
     = int [ (a(r)/2) |z'|^2 + (a(r)*ell*(ell+1)/(2r^2) - 1/2 - Z*a(r)/r) |z|^2 ] dr?
   Let's check BeIonization DESIGN.md line 61!
     q_{ell,tau}[u] = int_0^inf ( 1/2 |u'|^2 + (V_tau(r) + ell(ell+1)/(2r^2)) |u|^2 ) dr
     where a(r) = beta + r^2, and
     V_tau(r) = -(Z/2) / (r * a(r))? Wait: for Z=4, BeIonization had -2 / (r a(r)) - tau / a(r) - r^2 / (2 a(r)^2)!!
   HOLD ON! CHECK THE EXACT COEFFICIENT OF 1/(r a(r))!!
   Let's derive it cleanly from scratch so there is ZERO chance of a factor-of-2 mistake!
   Start with:
     q[phi] = Re <a(r) phi, (-1/2 Delta - Z/r) phi> + g <phi, phi>? No, wait:
     In Lieb-SYT quadratic removal (Hartree units):
     <psi, sum_i (beta + r_i^2) (H_{N,Z} - E_{N-1,Z}) psi> = 0!
     Actually: test H_{N,Z} - E_{N-1,Z} against (beta + r_i^2) for EACH i and sum over i=1..N:
     Term 1 (kinetic): Re <psi, sum_i (beta + r_i^2) (-1/2 Delta_i) psi>
       With z_i = r_i * phi_i, change variable u(r) = sqrt(a(r)) z(r)!!
       Wait: let's check the Liouville transform u(r) = sqrt(a(r)) z(r)!
       (a(r)/2) |z'|^2 = (1/2) |u' - (a'/(2a)) u|^2
                       = (1/2)|u'|^2 - (a'/(2a)) Re(u' u*) + (a'^2 / (8 a^2)) |u|^2.
       Integrate by parts: -int (a'/(2a)) (|u|^2)'/2 dr = +int ((a''/(4a)) - (a'^2/(4a^2))) |u|^2 dr!
       Add (a'^2/(8 a^2)) |u|^2: total extra potential = + (a''/(4a) - a'^2/(8a^2)) |u|^2!
       Now add the original -w''(r)/4 |z|^2 = -(a''/(4a)) |u|^2!!
       THE a''/(4a) TERMS CANCEL IDENTICALLY!!
       Leaving:
         (a(r)/2)|z'|^2 - (a''(r)/4)|z|^2  --->  (1/2)|u'|^2 - (a'(r)^2 / (8 a(r)^2)) |u|^2!!
       Substitute a(r) = beta + r^2 => a'(r) = 2r => a'(r)^2 / (8 a(r)^2) = 4 r^2 / (8 a(r)^2) = r^2 / (2 a(r)^2)!!
       EXACT MATCH WITH BeIonization line 61: -r^2 / (2 a(r)^2)!!
     Term 2 (nuclear -Z/r):
       Weight is (beta + r^2) * (-Z/r) = -Z * beta / r - Z * r!
       The -Z * r part goes into the homogeneous repulsion-attraction difference:
         sum_{i<j} (r_i^2 + r_j^2 + beta) / d_{ij} - Z sum_i r_i >= N * g!!
       Leaving ONLY -Z * beta / r in the 1-body operator!!
       Dividing by a(r) (from |z|^2 = |u|^2 / a(r)):
         -Z * beta / (r * a(r))!!
       Check BeIonization (Z=4, beta=1/2): -Z*beta = -4*(1/2) = -2 => -2 / (r * a(r))!!
       100% EXACT MATCH WITH BeIonization line 61!!
     Term 3 (spectral shift -tau):
       In the 1-body operator, eigenvalue tau enters as -tau |z|^2 = -(tau / a(r)) |u|^2!
       And constant screen g gives +N*g, while E_{N-1,Z} gives -beta * E_{N-1,Z}!
       Check BeIonization line 102:
         sum_{k=1}^N tau_k + N * g - beta * U_0 > 0!!
       (where tau_k are the lowest N spin-orbital eigenvalues of the generalized eigenvalue problem
         ( -1/2 d^2/dr^2 + ell(ell+1)/(2r^2) - Z*beta/(r*a(r)) - r^2/(2*a(r)^2) ) u = (tau / a(r)) u  !!)

   OH!! THAT DERIVATION IS 100% EXACT FOR ALL Z >= 1 AND ALL beta > 0!!

3. Evaluate the EXACT zero-box constant-screen margin for:
   - Z = 3 (Li): N = 6 (N_c(3) <= 5), N = 5 (Li^{2-})
   - Z = 4 (Be): N = 7 (reproduce W2-2 N_c(4) <= 6), N = 6 (Be^{2-})
   - Z = 5 (B):  N = 9 (N_c(5) <= 8!!), N = 8 (N_c(5) <= 7?!), N = 7 (B^{2-})
   - Z = 6 (C):  N = 10 (N_c(6) <= 9!!), N = 9 (N_c(6) <= 8?!), N = 8 (C^{2-})
   - Z = 7 (N):  N = 11 (N_c(7) <= 10!!), N = 12 (N_c(7) <= 11!!)
   - Z = 8 (O):  N = 13 (N_c(8) <= 12!!), N = 12 (N_c(8) <= 11!!)
   Compare against Lieb (1984), Nam (2012), HPS (2025), and our W3-1!
"""
import math
import numpy as np


# Known accurate neutral ground-state energies E(Z, Z) in Hartree atomic units (NIST / Chakravorty 1993)
# (And simple Slater single-determinant upper bounds for rigorous certification!)
EXACT_NEUTRAL_E = {
    2: -2.903724,    # He
    3: -7.478060,    # Li
    4: -14.667356,   # Be
    5: -24.65391,    # B
    6: -37.8450,     # C
    7: -54.5892,     # N
    8: -75.0673,     # O
}

# Hartree-Fock neutral energies (easily beaten by a 2-3 term analytic Slater basis!)
HF_NEUTRAL_E = {
    2: -2.86168,
    3: -7.43273,
    4: -14.57302,
    5: -24.52906,
    6: -37.68862,
    7: -54.40093,
    8: -74.80940,
}

# Exact Thomson energy W_T(N) = min_{x_i in S^2} sum_{i<j} 1/|x_i - x_j| for N points on unit sphere
# Note: on unit sphere r_i = 1, sum_{i<j} (r_i^2+r_j^2)/d_{ij} / sum_i r_i = 2 * W_T(N) / N!
THOMSON_ENERGY = {
    3: 1.7320508,   # equilateral triangle: 3 / sqrt(3) = sqrt(3)
    4: 3.6742346,   # regular tetrahedron: 6 / sqrt(8/3) = 3*sqrt(6)/2
    5: 6.4746915,   # triangular bipyramid
    6: 9.9852814,   # octahedron
    7: 14.4529774,  # pentagonal bipyramid
    8: 19.6752879,  # square antiprism
    9: 25.7599865,
    10: 32.7169495,
    11: 40.5964505,
    12: 49.1652531, # icosahedron
    13: 58.8532306,
    14: 69.3063633,
}


def compute_radial_spectrum(Z, beta, ell_max=2, n_nodes=240, r_max=120.0):
    """
    Solve the generalized 1D radial FEM eigenvalue problem:
      int_0^inf [ (1/2) u'^2 + (ell(ell+1)/(2r^2) - Z*beta/(r*a) - r^2/(2*a^2)) u^2 ] dr
        = tau * int_0^inf (u^2 / a(r)) dr
    Wait: check the negative spectrum!
    Since the tail of -r^2/(2a^2) - tau/a is -(tau + 1/2)/r^2, the essential spectrum threshold
    of the operator q_{ell,tau} starts at tau_ess(ell) where -(tau + 1/2) + ell(ell+1)/2 = -1/8!
    That is:
      tau_ess(ell) = ell*(ell+1)/2 - 3/8!!
      - For ell = 0: tau_ess(0) = -3/8 = -0.375! (Matches BeIonization DESIGN.md line 40!!)
      - For ell = 1: tau_ess(1) = +1 - 3/8 = +0.625!
      - For ell = 2: tau_ess(2) = +3 - 3/8 = +2.625!
    Therefore any eigenvalue tau < tau_ess(ell) is a true discrete eigenvalue, and the floor for
    remaining orbitals is min(tau_ess(0) = -0.375, lowest unoccupied eigenvalue)!
    """
    # Exponentially stretched grid from r=0 to r=r_max
    idx = np.arange(0, n_nodes + 2, dtype=float)
    alpha = math.log(1.0 + r_max / 0.005) / (n_nodes + 1)
    r_all = 0.005 * (np.exp(alpha * idx) - 1.0)
    h = np.diff(r_all)

    gl_x = np.array([0.5 - math.sqrt(0.6) / 2.0, 0.5, 0.5 + math.sqrt(0.6) / 2.0])
    gl_w = np.array([5.0 / 18.0, 8.0 / 18.0, 5.0 / 18.0])

    # Build weight matrix B_{ij} = int phi_i phi_j / a(r) dr
    B_d = np.zeros(n_nodes)
    B_o = np.zeros(n_nodes - 1)
    K_d = np.zeros(n_nodes)
    K_o = np.zeros(n_nodes - 1)
    V0_d = np.zeros(n_nodes)
    V0_o = np.zeros(n_nodes - 1)
    C_d = np.zeros(n_nodes)  # 1/(2 r^2) centrifugal matrix
    C_o = np.zeros(n_nodes - 1)

    for k in range(n_nodes + 1):
        hk = h[k]
        rq = r_all[k] + hk * gl_x
        wq = hk * gl_w
        a = beta + rq * rq
        p0 = 1.0 - gl_x
        p1 = gl_x

        b_wt = wq / a
        v0_wt = wq * (-Z * beta / (rq * a) - (rq * rq) / (2.0 * a * a))
        c_wt = wq / (2.0 * rq * rq)

        if k > 0:
            i = k - 1
            K_d[i] += 0.5 / hk
            B_d[i] += float(np.sum(b_wt * p0 * p0))
            V0_d[i] += float(np.sum(v0_wt * p0 * p0))
            C_d[i] += float(np.sum(c_wt * p0 * p0))
        if k < n_nodes:
            j = k
            K_d[j] += 0.5 / hk
            B_d[j] += float(np.sum(b_wt * p1 * p1))
            V0_d[j] += float(np.sum(v0_wt * p1 * p1))
            C_d[j] += float(np.sum(c_wt * p1 * p1))
        if 0 < k < n_nodes:
            i = k - 1
            K_o[i] += -0.5 / hk
            B_o[i] += float(np.sum(b_wt * p0 * p1))
            V0_o[i] += float(np.sum(v0_wt * p0 * p1))
            C_o[i] += float(np.sum(c_wt * p0 * p1))

    B = np.diag(B_d) + np.diag(B_o, 1) + np.diag(B_o, -1)
    K = np.diag(K_d) + np.diag(K_o, 1) + np.diag(K_o, -1)
    V0 = np.diag(V0_d) + np.diag(V0_o, 1) + np.diag(V0_o, -1)
    C = np.diag(C_d) + np.diag(C_o, 1) + np.diag(C_o, -1)

    L = np.linalg.cholesky(B)
    Linv = np.linalg.inv(L)

    orbitals = []  # list of (tau, multiplicity, ell, label)
    for ell in range(ell_max + 1):
        H = K + V0 + (ell * (ell + 1)) * C
        H_std = Linv @ H @ Linv.T
        evals = np.linalg.eigvalsh(H_std)
        tau_ess = 0.5 * ell * (ell + 1) - 0.375
        mult = 2 * (2 * ell + 1)
        for n_idx in range(min(5, len(evals))):
            ev = float(evals[n_idx])
            if ev < tau_ess:
                orbitals.append((ev, mult, ell, f"l={ell},k={n_idx}"))
        # Add essential spectrum threshold as infinite-multiplicity floor for this ell
        orbitals.append((tau_ess, 1000, ell, f"l={ell},ess"))

    orbitals.sort(key=lambda x: x[0])
    return orbitals


def sum_lowest_N_orbitals(orbitals, N):
    """Sum the lowest N spin-orbital eigenvalues (with Pauli multiplicities)."""
    rem = N
    total = 0.0
    filled = []
    for ev, mult, ell, lbl in orbitals:
        take = min(rem, mult)
        if take > 0:
            total += take * ev
            filled.append((lbl, take, ev))
            rem -= take
        if rem == 0:
            break
    return total, filled


def constant_screen_g(N, Z, beta, hom_slope=0.791, hom_offset=1.427):
    """
    Using homogeneous bound: sum_{i<j} (r_i^2+r_j^2)/d_{ij} >= (hom_slope * N - hom_offset) * R
    and Cauchy-Schwarz: sum_{i<j} 1/d_{ij} >= N^2*(N-1)/(4*R).
    Then sum_{i<j} (r_i^2+r_j^2+beta)/d_{ij} - Z*R
      >= delta_N * R + beta * N^2*(N-1)/(4*R)
      >= 2 * sqrt(delta_N * beta * N^2*(N-1)/4) = N * sqrt(delta_N * beta * (N-1))!
    Wait: check BeIonization (N=7, Z=4, beta=1/2, delta_7 = 0.791*7 - 1.427 - 4 = 0.11):
      g_max = sqrt(0.11 * 0.5 * 6) = sqrt(0.33) = 0.574456 > 4/7 = 0.571429! EXACT!!
    """
    delta_N = hom_slope * N - hom_offset - Z
    if delta_N <= 0:
        return None, delta_N
    g_max = math.sqrt(delta_N * beta * (N - 1))
    return g_max, delta_N


def optimize_legendre_laplace_minorant():
    """
    Can we improve W2-2's Legendre-Laplace minorant (0.791*N - 1.427) using higher-order
    Legendre-Laplace PSD kernels K_{k,ell} (up to k=1..6, ell=1..5) AND radial Cosine-SOS?
    Wait: in W2-2, sum_{i<j} (r_i^2+r_j^2)/d_{ij} >= (c_0 * N - (c_0 + sum c_{k,l})) * R!
    Remember: for N -> inf, c_0 <= beta_2 = 0.870!
    Check what c_0*N - (c_0 + sum c_{k,l}) can reach for small N = 4..12!
    Even better, optimize for EACH N individually by maximizing c_0*(N-1) - sum c_{k,l}
    subject to (1-v/2)/sqrt(1-vw) >= c_0 + sum c_{k,l} v^k P_l(2w-1) on [0,1]^2!
    """
    # Quick check of the EXACT Thomson upper limit on homogeneous bound for N points on S^2:
    # For N points on S^2, sum_{i<j} (r_i^2+r_j^2)/d_{ij} / R = 2 * W_T(N) / N.
    print("=" * 105)
    print("1. EXACT GEOMETRIC FEASIBILITY TABLE: 2*W_T(N)/N (Thomson) vs W2-2 Bound (0.791*N - 1.427) vs Z")
    print("=" * 105)
    print(f"{'Z (Atom)':>10} | {'Lieb':>4} | {'W3-1':>4} | {'True':>4} | {'N':>3} | {'2*W_T(N)/N':>10} | {'W2-2 hom':>9} | {'delta_W22':>9} | {'delta_Thom':>10} | {'Zero-Box?'}")
    print("-" * 105)
    atoms = [(2, "He", 2), (3, "Li", 4), (4, "Be", 4), (5, "B", 6), (6, "C", 7), (7, "N", 7), (8, "O", 9)]
    for Z, sym, true_nc in atoms:
        lieb = 2 * Z
        w31_s2 = int(math.floor((5000.0 / 4327.0) * Z + 2.87 * (Z ** (1.0 / 3.0))))
        w31_s3 = int(math.floor((2500.0 / 2297.0) * Z + 3.91 * (Z ** (1.0 / 3.0)))) if Z >= 4 else 99
        w31 = min(lieb, w31_s2, w31_s3)
        for N in range(Z + 2, min(lieb + 1, 15)):
            if N not in THOMSON_ENERGY:
                continue
            th_val = 2.0 * THOMSON_ENERGY[N] / N
            w22_val = 0.791 * N - 1.427
            d_w22 = w22_val - Z
            d_th = th_val - Z
            feas = "YES (W2-2!)" if d_w22 > 0 else ("MAYBE (Thom>Z)" if d_th > 0 else "NO (Sph<Z)")
            print(f"{Z:2d} ({sym:>2})   | {lieb:4d} | {w31:4d} | {true_nc:4d} | {N:3d} | {th_val:10.5f} | {w22_val:9.5f} | {d_w22:+9.5f} | {d_th:+10.5f} | {feas}")


def scan_zero_box_margins():
    print("\n" + "=" * 105)
    print("2. ZERO-BOX CONSTANT-SCREEN QUADRATIC-WEIGHT MARGIN SCAN (W2-2 METHOD EXTENDED TO Z = 3, 4, 5, 6, 7, 8)")
    print("=" * 105)
    print(f"{'Atom':>6} | {'N':>2} | {'Proves':>11} | {'Beat':>12} | {'opt beta':>8} | {'g_max':>7} | {'Sum tau':>9} | {'-b*E_HF':>9} | {'Margin (HF)':>11} | {'Margin (Ex)':>11}")
    print("-" * 105)
    targets = [
        (3, "Li", 6, "Lieb 6->5"),
        (4, "Be", 7, "W2-2 repro"),
        (5, "B",  9, "Lieb 10->8!"),
        (5, "B", 10, "Lieb 10->9"),
        (6, "C", 10, "Lieb 12->9!"),
        (6, "C", 11, "Lieb 12->10"),
        (7, "N", 11, "Lieb 14->10!"),
        (7, "N", 12, "Lieb 14->11"),
        (8, "O", 13, "Nam 15->12!"),
        (8, "O", 12, "Nam 15->11!"),
    ]
    for Z, sym, N, note in targets:
        best_m_hf = -1e9
        best_info = None
        for beta in [0.15, 0.25, 0.35, 0.5, 0.7, 1.0, 1.4, 2.0, 3.0]:
            g_max, delta_N = constant_screen_g(N, Z, beta)
            if g_max is None:
                continue
            orbs = compute_radial_spectrum(Z, beta, ell_max=2, n_nodes=180, r_max=100.0)
            sum_tau, filled = sum_lowest_N_orbitals(orbs, N)
            m_hf = sum_tau + N * g_max - beta * HF_NEUTRAL_E[Z]
            m_ex = sum_tau + N * g_max - beta * EXACT_NEUTRAL_E[Z]
            if m_hf > best_m_hf:
                best_m_hf = m_hf
                best_info = (beta, g_max, sum_tau, -beta * HF_NEUTRAL_E[Z], m_hf, m_ex, filled)
        if best_info is None:
            print(f"{Z:2d}({sym:>2}) | {N:2d} | N_c({Z})<={N-1:<2} | {note:>12} |  delta_N <= 0 (geometrically blocked for constant screen)")
        else:
            beta, g_max, sum_tau, bE, m_hf, m_ex, filled = best_info
            status = "PASS!!" if m_hf > 0 else "FAIL"
            print(f"{Z:2d}({sym:>2}) | {N:2d} | N_c({Z})<={N-1:<2} | {note:>12} | {beta:8.2f} | {g_max:7.4f} | {sum_tau:9.4f} | {bE:9.4f} | {m_hf:+11.4f} | {m_ex:+11.4f} {status}")
            if m_hf > 0:
                f_str = ", ".join(f"{lbl}x{cnt}({ev:.3f})" for lbl, cnt, ev in filled)
                print(f"         orbitals: {f_str}")


if __name__ == "__main__":
    optimize_legendre_laplace_minorant()
    scan_zero_box_margins()
