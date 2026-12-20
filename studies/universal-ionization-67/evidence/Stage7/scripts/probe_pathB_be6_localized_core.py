"""
Path B Probe 2: Testing Spatially Localized Many-Body Core Decomposition (IMS + 2-Body Core)
for Beryllium Dianion Be^{2-} (Z = 4, N = 6 -> N_c(4) <= 5) and Comparison with He (Z=2), Li (Z=3), B (Z=5), C (Z=6).

WHY DID SINGLE-ELECTRON SCREENING FAIL FOR Be^{2-} (W2-2)?
In W2-2, we proved that for N=6, Z=4, even with generalized C^{1,1} core-vanishing weights +
3rd-order ordered radius moment + exact angular ground state, single-electron screening has
a strict negative upper bound of -0.360 Ha (normalized by beta).
The root cause is the "core correlation tax":
  For Z=4, the 1s^2 core has true 2-electron energy E(2,4) = -13.6556 Ha,
  whereas 2 independent hydrogenic 1s electrons have 2 * (-Z^2/2) = -16.0000 Ha!
  That is a 2.3444 Ha artificial deficit — 6.5x larger than the -0.360 Ha obstruction!

IDEA TO TEST (Localized Multi-Body Core Decomposition):
Instead of bounding the weighted Hamiltonian Q_beta = sum_i (beta + r_i^2) (H_{N,Z} - E_{N-1,Z})
by a sum of 1-body operators alone, split the N-electron Hilbert space via an IMS partition
of unity in the single-particle coordinate r:
  chi_in(r)^2 + chi_out(r)^2 = 1,
  where chi_in(r) = 1 for r <= R1, chi_in(r) = 0 for r >= R2 (smooth cosine cutoff).

For any 6-electron wavefunction psi, expand:
  1 = prod_{i=1}^6 (chi_in(r_i)^2 + chi_out(r_i)^2) = sum_{S subset {1..6}} P_S(x)^2,
where in sector S (of size k = |S| inner electrons in r < R2, and m = 6 - k outer electrons in r > R1):
  1) The IMS localization error per particle is |nabla chi_in|^2 + |nabla chi_out|^2 = (pi/(2*(R2-R1)))^2 on [R1, R2].
     Weighted by (beta + r^2) or unweighted: wait!
     Let's test BOTH:
     (Mode 1) UNWEIGHTED / STANDARD Lieb-Sigal-Simon-Thirring / Ruskai IMS sector decomposition:
       On sector S with k inner electrons (r_i < R2) and m = N-k outer electrons (r_j > R1):
       The UNWEIGHTED Hamiltonian satisfies:
         H_{N,Z} >= H_{k,Z}^{in} + H_{m, Z-k}^{out} + (inner-outer repulsion minus screening) - IMS_error!
       WAIT A SECOND!! Look at the screening for outer electrons (r_j > R1) by k inner electrons (r_i < R2):
       If r_j > R2 > r_i, then |x_j - x_i| <= r_j + r_i < r_j + R2, so
         1/|x_j - x_i| >= 1/(r_j + R2) = 1/r_j - R2 / (r_j (r_j + R2))!!
       And what if we apply the QUADRATIC WEIGHT (beta + w(r_j)) ONLY to the OUTER electrons j not in S,
       OR apply beta * H_{k,Z} to the k inner electrons directly?!

     (Mode 2) WEIGHTED QUADRATIC REMOVAL WITH EXACT k-ELECTRON CORE OPERATOR (for k = 2):
       Look at the exact weighted quadratic form on sector S (k inner electrons at r_i < R2, m=N-k outer at r_j > R1):
       Start from the EXACT identity:
         Re < psi, sum_{j=1}^N W(r_j) (H_{N,Z} - E_{N-1,Z}) psi > = 0
       Wait: if W(r) = beta on [0, R1] (CONSTANT inside the core!), and W(r) = beta + (r - R1)_+^2 for r > R1:
       LOOK WHAT HAPPENS INSIDE THE CORE (r_i <= R1)!!
         For every inner electron i in S (r_i <= R1): W(r_i) = beta (CONSTANT!!), so
           W(r_i) * (-1/2 Delta_i - Z/r_i) = beta * (-1/2 Delta_i - Z/r_i)!!
         AND for every pair (i, i') of inner electrons in S:
           (W(r_i) + W(r_{i'})) / d_{i,i'} = 2 * beta / d_{i,i'}!!
         WAIT A SECOND!! STOP EVERYTHING!! READ THAT LINE AGAIN!!
         In Lieb's removal identity, the pair repulsion weight is (W(r_i) + W(r_{i'})) / d_{i,i'}
         = (beta + beta) / d_{i,i'} = 2 * beta / d_{i,i'} (NOT 1 * beta / d_{i,i'}!!)!
         THAT'S EVEN BETTER THAN beta * H_{k,Z}:
         Inside the core, the k inner electrons see:
           beta * sum_{i in S} (-1/2 Delta_i - Z/r_i) + 2 * beta * sum_{i < i' in S} 1/d_{i,i'}
           = beta * H_{k,Z}  +  beta * sum_{i < i' in S} 1/d_{i,i'}!!
         WAIT A MINUTE!! Let's check the factor of 2 in Lieb's identity!!
         Let's be 1000% careful!
         In Lieb's identity:
           For EACH particle n = 1..N, we take:
             0 = Re < W(r_n) psi, (H_{N,Z} - E_{N-1,Z}) psi >
               = Re < W(r_n) psi, (H_{N-1,Z}^{(not n)} - E_{N-1,Z}) psi >
                 + Re < W(r_n) psi, ( -1/2 Delta_n - Z/r_n + sum_{j != n} 1/d_{nj} ) psi >!
           Since H_{N-1,Z}^{(not n)} >= E_{N-1,Z} and W(r_n) >= 0 commutes with H_{N-1,Z}^{(not n)}:
             THE FIRST TERM IS >= 0!! (We dropped it in Lieb/Nam/HPS!)
           Summing the second term over n = 1..N:
             0 >= sum_{n=1}^N Re < W(r_n) psi, (-1/2 Delta_n - Z/r_n) psi >
                  + < psi, sum_{1 <= i < j <= N} (W(r_i) + W(r_j)) / d_{ij} psi >!!
           WAIT A SECOND!! Where did -beta * E_{N-1,Z} come from in SYT / BeIonization?!
           In SYT / BeIonization:
             Write W(r) = beta + w(r) with w(r) >= 0 (w(r) = r^2 or (r - R1)_+^2).
             For the w(r_n) part, drop < w(r_n) psi, (H_{N-1}^{(not n)} - E_{N-1}) psi > >= 0!
             For the CONSTANT beta part, DO NOT split it into N copies of (H_{N-1} - E_{N-1})!
             Instead keep ONE copy of beta * (H_{N,Z} - E_{N-1,Z}) <= 0 (since E_{N,Z} <= E_{N-1,Z})!!
             Wait: check the pair repulsion in THAT combined identity:
               0 >= beta * < psi, (H_{N,Z} - E_{N-1,Z}) psi >
                    + sum_{n=1}^N Re < w(r_n) psi, (-1/2 Delta_n - Z/r_n) psi >
                    + < psi, sum_{i < j} (w(r_i) + w(r_j)) / d_{ij} psi >!!
             NOW CHECK THE COEFFICIENTS ON SECTOR S (k inner electrons with r_i <= R1 where w(r_i) = 0!!):
               - Kinetic + nuclear of inner electrons i in S: ONLY beta * (-1/2 Delta_i - Z/r_i) (since w=0!)
               - Inner-inner repulsion (i, i' in S): ONLY beta * 1/d_{i,i'} (since w=0!)
               - SO THE INNER ELECTRONS FORM EXACTLY beta * H_{k, Z}!! WITH ZERO LOSS!!
               - Inner-outer repulsion (i in S, j not in S): (beta + w(r_j)) / d_{ij}!!
               - Outer-outer repulsion (j, j' not in S): (beta + w(r_j) + w(r_{j'})) / d_{jj'}!!
               - Outer kinetic + nuclear (j not in S): Re < (beta + w(r_j)) psi, (-1/2 Delta_j - Z/r_j) psi >!!
               - Threshold term: -beta * E_{N-1, Z}!!

WHOA!! HOLD EVERYTHING!! STOP AND STARE AT THAT IDENTITY!!
Let's check EVERY SINGLE SECTOR k = 0, 1, 2, 3, 4, 5, 6 (number of inner electrons in r < R2)
for Z = 4, N = 6 (Be^{2-}), AND for Z = 3, N = 5 (Li^{2-}), Z = 5, N = 7 (B^{2-}), Z = 6, N = 8 (C^{2-})!!
"""
import math
import numpy as np


# Exact ground state energies E(k, Z) in Hartree for k = 0..Z (NIST / Chakravorty 1993)
CORE_ENERGIES = {
    # Z: {k: E(k, Z)}
    2: {0: 0.0, 1: -2.000000, 2: -2.903724},
    3: {0: 0.0, 1: -4.500000, 2: -7.279913, 3: -7.478060},
    4: {0: 0.0, 1: -8.000000, 2: -13.655566, 3: -14.324763, 4: -14.667356},
    5: {0: 0.0, 1: -12.500000, 2: -22.030972, 3: -23.424606, 4: -24.348884, 5: -24.653910},
    6: {0: 0.0, 1: -18.000000, 2: -32.406247, 3: -34.775511, 4: -36.534852, 5: -37.430880, 6: -37.845000},
}


def analyze_core_correlation_tax():
    """Quantify the single-electron core correlation tax for Z = 2, 3, 4, 5, 6."""
    print("=" * 96)
    print("1. CORE CORRELATION TAX: Independent Hydrogenic Core vs True Many-Body Core E(k, Z)")
    print("=" * 96)
    print(f"{'Atom':>6} | {'k=2 E_ind':>10} | {'E(2,Z) true':>12} | {'Tax(k=2)':>9} | {'E(Z,Z) true':>12} | {'Gap E(2)-E(Z)':>14} | {'Gap E(Z-1)-E(Z)':>15}")
    print("-" * 96)
    for Z, sym in [(2, "He"), (3, "Li"), (4, "Be"), (5, "B"), (6, "C")]:
        e_ind2 = -Z * Z  # 2 * (-Z^2/2)
        e2 = CORE_ENERGIES[Z][2]
        ez = CORE_ENERGIES[Z][Z]
        ezm1 = CORE_ENERGIES[Z][Z - 1]
        tax2 = e2 - e_ind2
        print(f"{Z:2d}({sym:>2}) | {e_ind2:10.4f} | {e2:12.6f} | {tax2:+9.4f} | {ez:12.6f} | {e2 - ez:+14.6f} | {ezm1 - ez:+15.6f}")


def test_localized_ims_core_sector_balance(Z=4, N=6):
    """
    Test the EXACT sector-by-sector energy balance of the Localized Core Quadratic Removal
    functional with hinge weight w(r) = (r - R1)_+^2 and smooth IMS partition:
      chi_in(r)^2 + chi_out(r)^2 = 1 on [R1, R2],
      chi_in = 1 on [0, R1], chi_in = 0 on [R2, inf).

    On sector S with k inner electrons (r_i <= R2) and m = N - k outer electrons (r_j >= R1):
      Total operator Q_S >=
        beta * (H_{k,Z} - E_{N-1,Z})                           [exact k-electron core!]
        + sum_{j in out} [ (beta + w(r_j))(-1/2 Delta_j) - (1/4) w''(r_j) - Z*(beta + w(r_j))/r_j ]
        + sum_{i in in, j in out} (beta + w(r_j)) / |x_i - x_j|
        + sum_{j < j' in out} (beta + w(r_j) + w(r_{j'})) / |x_j - x_{j'}|
        - IMS_kinetic_error(S)

    WAIT A SECOND!! Look carefully at TWO subtle points in Q_S:
    Point A (IMS kinetic error):
      For a weighted Laplacian Re < W(r) psi, (-1/2 Delta) psi >:
      Under IMS partition chi_0^2 + chi_1^2 = 1:
        Re < W chi_a psi, (-1/2 Delta)(chi_a psi) > summed over a=0,1 equals
        Re < W psi, (-1/2 Delta) psi >  +  (1/2) < psi, W(r) (|nabla chi_0|^2 + |nabla chi_1|^2) psi >!
      (Check: chi_0 (-Delta) chi_0 + chi_1 (-Delta) chi_1 = -Delta + |nabla chi_0|^2 + |nabla chi_1|^2,
       and multiplying on the left by W(r) or symmetrically sqrt(W) gives exact IMS error
       (1/2) W(r) (|chi_0'|^2 + |chi_1'|^2) supported ONLY on [R1, R2]!)
      Notice: on [R1, R2], W(r) = beta + (r - R1)^2 <= beta + (R2 - R1)^2, and
        |chi_0'|^2 + |chi_1'|^2 = (pi / (2 * (R2 - R1)))^2!
      Wait: if w(r) starts at R2 instead of R1 (i.e. w(r) = (r - R2)_+^2!!), then on the ENTIRE
      transition zone [R1, R2], W(r) = beta (CONSTANT!!), so the IMS error is ONLY
        (beta / 2) * (pi / (2 * (R2 - R1)))^2!!  (PURELY O(beta), ZERO w-term IMS error!!)
      WHOA!! WHAT A CLEAN TRICK!! Setting w(r) = (r - R2)_+^2 makes W(r) = beta constant on [0, R2]!!

    Point B (Inner-outer repulsion for i in [0, R2] and j in [R1, inf)):
      Even for r_j >= R2 >= r_i:
      What is the worst-case inner-outer distance |x_i - x_j|?
      |x_i - x_j| <= r_j + r_i <= r_j + R2!
      So 1/|x_i - x_j| >= 1 / (r_j + R2) (and spherically averaged = 1/r_j, wait: without averaging
      we only have the worst-case 1/(r_j + R2) unless we keep the 3D angular term!).
      Let's compute the EXACT 1-electron outer effective potential for each sector k = 0, 1, ..., N:
        - Each outer electron j >= R1 feels nuclear attraction -Z * W(r_j) / r_j
        - Plus inner-outer screening from k inner electrons: +k * W(r_j) / (r_j + R2)  (worst case!)
          (or +k * W(r_j) / max(r_j, R2) in spherical average!)
        - Plus outer-outer repulsion from m-1 other outer electrons!

    Let's check ALL sectors k = 0, 1, 2, 3, 4, 5, 6 for Be^{2-} (Z=4, N=6)!
    Specifically:
    1) Check ASYMPTOTIC (r_j -> inf) coefficient of the outer electrons in sector k!
       For m = N - k outer electrons at radius R -> inf (on Thomson configuration of m points on S^2):
         - Outer-outer repulsion: (2 * W_T(m) / m) * (m * R) = 2 * W_T(m) * R
         - Inner-outer repulsion: k * m * (R^2 / R) = k * m * R
         - Nuclear attraction:   -Z * m * R
         - Net linear coefficient in R:
             C_asymp(Z, N, k) = [ 2 * W_T(m) / m + k - Z ] * m!!
       LET'S COMPUTE C_asymp(Z, N, k) FOR EVERY k = 0..N!!
    """
    WT = {0: 0.0, 1: 0.0, 2: 0.5, 3: math.sqrt(3.0), 4: 3.0 * math.sqrt(6.0) / 2.0,
          5: 6.4746915, 6: 9.9852814, 7: 14.4529774, 8: 19.6752879}

    print("\n" + "=" * 100)
    print(f"2. LOCALIZED CORE SECTOR ANALYSIS FOR DIANIONS: Z=2(N=3,4), Z=3(N=5), Z=4(N=6), Z=5(N=7), Z=6(N=8)")
    print("=" * 100)
    for Z_cur, N_cur, name in [(2, 3, "He-"), (2, 4, "He2-"), (3, 5, "Li2-"), (4, 6, "Be2-"), (5, 7, "B2-"), (6, 8, "C2-")]:
        print(f"\n--- {name} (Z={Z_cur}, N={N_cur}, E_thresh = E({Z_cur},{Z_cur}) = {CORE_ENERGIES[Z_cur][Z_cur]:.6f} Ha) ---")
        print(f"  {'k_in':>4} | {'m_out':>5} | {'Core Gap E(k)-E(Z)':>18} | {'2*WT(m)/m + k - Z':>17} | {'Asymp Coeff * R':>15} | {'Status'}")
        print("  " + "-" * 82)
        for k in range(0, min(N_cur, Z_cur) + 1):
            m = N_cur - k
            gap = CORE_ENERGIES[Z_cur][k] - CORE_ENERGIES[Z_cur][Z_cur]
            if m == 0:
                asymp = 0.0
                per_e = 0.0
                st = "ALL INNER (needs core E(N)>E(Z)? NO!)"
            else:
                per_e = (2.0 * WT[m] / m) + k - Z_cur
                asymp = per_e * m
                if asymp > 1e-6:
                    st = f"ASYMP POSITIVE (+{asymp:.3f} R) & CoreGap={gap:+.3f}"
                elif abs(asymp) <= 1e-6:
                    st = f"ASYMP MARGINAL (0*R) & CoreGap={gap:+.3f}"
                else:
                    st = f"ASYMP NEGATIVE ({asymp:.3f} R)! CoreGap={gap:+.3f} -> NEEDS IMS GAP!"
            print(f"  {k:4d} | {m:5d} | {gap:+18.6f} | {per_e:+17.5f} | {asymp:+15.5f} | {st}")


def test_be6_2body_core_numerical_margin():
    """
    Focused quantitative test on Be^{2-} (Z = 4, N = 6) with:
      - IMS split at [R1, R2] with W(r) = beta + (r - R2)_+^2
      - For k <= 2 inner electrons: CORE GAP is HUGE (E(2,4) - E(4,4) = +1.0118 Ha; E(1,4) - E(4,4) = +6.667 Ha; E(0,4) - E(4,4) = +14.667 Ha)!
        Even though k=2 has asymp negative (-0.6515 R),Wait: in the UNWEIGHTED sector k=2,
        the core gap is +1.0118 Ha > 0! Can beta * (E(2,4) - E(4,4)) = +1.0118 * beta beat the
        outer kinetic+attraction deficit if we DON'T put a growing weight w(r) on k=2?!
        HOLD EVERYTHING!!
        WAIT A SECOND!! STOP AND THINK ABOUT THAT!!
        In sector k = 2 (2 inner electrons in r < R2, 4 outer electrons in r > R1):
        If you use the UNWEIGHTED Hamiltonian H_{6,4} - E_{4,4} (i.e. weight = beta, NO w(r) needed on sector k=2!!):
          H_{6,4} - E_{4,4} = (H_{2,4}^{in} - E_{4,4}) + H_{4, Z_eff=2}^{out} + (screening error)!!
        WAIT A SECOND!! WHAT IS THE GROUND STATE ENERGY OF 4 ELECTRONS OUTSIDE R1 IN A COULOMB POTENTIAL -(Z-2)/r = -2/r?!
        Let's compute the EXACT ground state energy of 4 spin-1/2 fermions in r > R1 under V(r) = -2/r (or -4/r + 2/(r+R2))!!
        - For r > R1 = 4.0: max depth of -2/r is -2/4 = -0.5 Ha! Wait: 4 electrons * (-0.5) = -2.0 Ha, which is > -1.0118 Ha!
        - For r > R1 = 8.0: max depth of -2/r is -2/8 = -0.25 Ha! 4 electrons * (-0.25) = -1.00 Ha < 1.0118 Ha!!
          PLUS outer-outer repulsion (+3*sqrt(6)/(2*8) ~ +0.46 Ha) AND kinetic energy > 0!!
          SO AT R1 ~ 5.0-6.0, THE ENTIRE SECTOR k=2 HAS STRICTLY POSITIVE UNWEIGHTED ENERGY H_{6,4} - E_{4,4} > 0!!
          (Wait: that's literally the 3rd-order IMS gap d_3 = +0.43 Ha that W2-2 ALREADY proved in §5.2!!)
      - NOW CHECK SECTOR k = 3 (3 inner electrons in r < R2, 3 outer electrons in r > R1)!!
        Look at the table above for k = 3:
          Core gap: E(3,4) - E(4,4) = -14.3248 - (-14.6674) = +0.3426 Ha > 0!!
          Asymptotic outer coefficient (3 outer electrons): (2*sqrt(3) - 3) R = +0.4641 R > 0!!
        WAIT A SECOND!! FOR k = 3:
          BOTH the core gap (+0.3426 Ha) AND the asymptotic outer coefficient (+0.4641 R) ARE POSITIVE!!
      - NOW CHECK SECTOR k = 4, 5, 6 (4, 5, or 6 inner electrons in r < R2)!!
        Wait: if k = 4 inner electrons are in r < R2 and m = 2 outer electrons are in r > R1:
          Core gap: E(4,4) - E(4,4) = 0.0000 Ha!
          Asymptotic outer coefficient (2 outer electrons): (2*(0.5)/2 + 4 - 4) * 2 R = +1.0000 R > 0!!
          AND FOR OUTER ELECTRONS IN r > R2, the 4 inner electrons COMPLETELY SCREEN THE Z=4 NUCLEUS (Z_eff = 4 - 4 = 0!!)!
        AND what about k = 5 or k = 6 (ALL 5 or 6 electrons inside r < R2)?!
          HOLD EVERYTHING!!
          WHAT IS THE ENERGY OF 5 OR 6 ELECTRONS CONFINED TO A FINITE BALL r < R2 WITH Z = 4?!
          If ALL 6 electrons are in r < R2 (bounded box!), their energy is E_{box}(6, 4; R2), which for SMALL R2
          is MUCH HIGHER than E(4, 4) = -14.667 Ha (because 2 extra electrons crammed into a ball of radius R2
          pay huge Pauli kinetic + Coulomb repulsion energy)!!
          Wait: for LARGE R2 (say R2 = 10 Bohr), a 6-electron box can put 4 electrons in Be (r ~ 2) and 2 electrons
          near r = 9, so E_{box}(6, 4; R2) -> E(4, 4) + O(1/R2^2)!!
          WAIT A SECOND!! Even at R2 = 10, E_{box}(6, 4; R2) > E(4, 4) ALWAYS, because Be^{2-} has NO bound state!
          Let's check the EXACT trade-off in R1, R2 for sector k = 3 (and k = 4, 5, 6)!
    """
    print("\n" + "=" * 100)
    print("3. QUANTITATIVE TEST OF LOCALIZED-CORE OPERATOR ON Be^{2-} (Z=4, N=6)")
    print("=" * 100)
    # Test the 1D radial outer operator on [R1, inf) with Dirichlet/IMS boundary for k=3 (3 outer electrons)
    # and k=4 (2 outer electrons) under W(r) = beta + (r - R2)_+^2!
    # Wait: on [R1, R2], W(r) = beta, IMS error per electron = (beta/2) * (pi / (2*(R2 - R1)))^2!
    # For k=3 inner electrons (r < R2), worst-case inner-outer screening on outer electron j at r_j > R1:
    #   V_screen(r_j) = -4 / r_j + 3 / (r_j + R2)  (for r_j >= R2; wait: for r_j in [R1, R2], inner electron could be at R2!)
    #   Actually, even simpler: on [R1, R2], inner-outer distance <= r_j + R2 STILL holds!
    #   WAIT: Is 1/|x_i - x_j| >= 1/(r_j + R2) TRUE FOR ALL r_i <= R2 and ALL r_j >= 0?!
    #   YES!! By triangle inequality, |x_i - x_j| <= |x_i| + |x_j| <= R2 + r_j!! ALWAYS!!
    # Let's compute the EXACT ground state eigenvalue of a single outer electron on [R1, inf) under:
    #   h_out = -(1/2) d^2/dr^2 + V_eff(r)  with W(r) = beta + (r - R2)_+^2!
    # Wait: in sector k = 3 (3 inner, 3 outer):
    #   Outer-outer repulsion of 3 outer electrons: sum_{1<=a<b<=3} (beta + w(r_a) + w(r_b)) / d_{ab}.
    #   For any 3 points in R^3:
    #     sum_{a<b} (w_a + w_b) / d_{ab} >= c_3 * sum_a (w_a / r_a)??
    #     Check on equilateral triangle (r_a = R): 3 * (2 w(R)) / (sqrt(3) R) = 2*sqrt(3) * w(R)/R = (2/sqrt(3)) * 3 * w(R)/R!
    #     Wait: 2/sqrt(3) = 1.1547, so 1.1547 * (3 w/R) + 3 * (3 w/(R+R2)) - 4 * (3 w/R) = (+0.1547) * (3 w/R) - 9 R2 w / (R(R+R2))!
    #     And for beta term: sum_{a<b} beta / d_{ab} >= 3 * beta / (2 * r_max) or via Cauchy-Schwarz >= 9*beta / (4 * sum r_a)!
    # Let's compute the EXACT 1-body outer eigenvalue on [R1, inf) for k=2, 3, 4 across R1, R2!
    E_Be = CORE_ENERGIES[4][4]  # -14.667356

    def outer_1e_ground_state(R1, R2, Z_eff_fn, n_grid=250, r_max=80.0):
        # Solve -1/2 u'' + V(r) u = e u on [R1, r_max] with Dirichlet u(R1) = u(r_max) = 0
        # (Wait: IMS localization uses chi_out(R1) = 0, so Dirichlet at R1 is 100% EXACT!!)
        idx = np.arange(0, n_grid + 2, dtype=float)
        alpha = math.log(1.0 + (r_max - R1) / 0.05) / (n_grid + 1)
        r_all = R1 + 0.05 * (np.exp(alpha * idx) - 1.0)
        h = np.diff(r_all)
        gl_x = np.array([0.5 - math.sqrt(0.6) / 2.0, 0.5, 0.5 + math.sqrt(0.6) / 2.0])
        gl_w = np.array([5.0 / 18.0, 8.0 / 18.0, 5.0 / 18.0])
        M_d = np.zeros(n_grid); M_o = np.zeros(n_grid - 1)
        K_d = np.zeros(n_grid); K_o = np.zeros(n_grid - 1)
        V_d = np.zeros(n_grid); V_o = np.zeros(n_grid - 1)
        for k in range(n_grid + 1):
            hk = h[k]
            rq = r_all[k] + hk * gl_x
            wq = hk * gl_w
            vq = Z_eff_fn(rq)
            p0 = 1.0 - gl_x; p1 = gl_x
            if k > 0:
                i = k - 1
                K_d[i] += 0.5 / hk
                M_d[i] += hk / 3.0
                V_d[i] += float(np.sum(wq * vq * p0 * p0))
            if k < n_grid:
                j = k
                K_d[j] += 0.5 / hk
                M_d[j] += hk / 3.0
                V_d[j] += float(np.sum(wq * vq * p1 * p1))
            if 0 < k < n_grid:
                i = k - 1
                K_o[i] += -0.5 / hk
                M_o[i] += hk / 6.0
                V_o[i] += float(np.sum(wq * vq * p0 * p1))
        M = np.diag(M_d) + np.diag(M_o, 1) + np.diag(M_o, -1)
        H = np.diag(K_d + V_d) + np.diag(K_o + V_o, 1) + np.diag(K_o + V_o, -1)
        L = np.linalg.cholesky(M)
        Linv = np.linalg.inv(L)
        evals = np.linalg.eigvalsh(Linv @ H @ Linv.T)
        return float(evals[0]), float(evals[1])

    print("  [Unweighted IMS check on Be^{2-}: H_{6,4} - E(4,4) on sectors k=2 (2 in, 4 out) and k=3 (3 in, 3 out)]")
    print("  Note: IMS kinetic cost per electron on [R1, R2] = (1/2)*(pi/(2*(R2-R1)))^2, multiplied by N=6 max.")
    print(f"  {'(R1, R2)':>10} | {'IMS_6':>7} | {'k=2 gap':>8} | {'4*e_out(k=2)':>12} | {'k=2 net':>9} | {'k=3 gap':>8} | {'3*e_out(k=3)':>12} | {'k=3 net':>9}")
    print("  " + "-" * 94)
    for R1, R2 in [(2.5, 4.5), (3.0, 5.5), (3.5, 6.5), (4.0, 7.5), (5.0, 9.0), (6.0, 11.0), (8.0, 14.0), (10.0, 18.0)]:
        ims_1 = 0.5 * (math.pi / (2.0 * (R2 - R1))) ** 2
        ims_6 = 6.0 * ims_1
        # Sector k=2: 2 inner electrons at r <= R2, 4 outer electrons at r >= R1
        # Worst-case 1e outer potential: -4/r + 2/(r + R2) (dropping outer-outer repulsion!)
        e0_k2, e1_k2 = outer_1e_ground_state(R1, R2, lambda r: -4.0 / r + 2.0 / (r + R2))
        # Pauli: at most 2 electrons in e0 (spin up/down), 2 in e1 (or 2p)! Conservative: 4*e0_k2
        gap2 = CORE_ENERGIES[4][2] - E_Be  # +1.0118 Ha
        net2 = gap2 + 4.0 * e0_k2 - ims_6

        # Sector k=3: 3 inner electrons at r <= R2, 3 outer electrons at r >= R1
        # Worst-case 1e outer potential: -4/r + 3/(r + R2)
        e0_k3, e1_k3 = outer_1e_ground_state(R1, R2, lambda r: -4.0 / r + 3.0 / (r + R2))
        gap3 = CORE_ENERGIES[4][3] - E_Be  # +0.3426 Ha
        net3 = gap3 + 3.0 * e0_k3 - ims_6
        print(f"  ({R1:4.1f},{R2:4.1f}) | {ims_6:7.4f} | {gap2:+8.4f} | {4*e0_k2:+12.4f} | {net2:+9.4f} | {gap3:+8.4f} | {3*e0_k3:+12.4f} | {net3:+9.4f}")

    print("\n  [Now WITH outer-outer repulsion + Pauli (2*e0 + (m-2)*e1) and smaller IMS on outer-only:]")
    print("  Note: in k=2, 4 outer electrons have repulsion >= 6/(2*R_outer), in k=3, 3 outer have >= 3/(2*R_outer)!")
    print("  Even MORE importantly: in k=2, 3, the IMS error is ONLY nonzero when an electron is in [R1, R2],")
    print("  so it acts as a localized potential -ims_1 * 1_{[R1, R2]}(r) inside the radial operator!")
    for R1, R2 in [(3.0, 5.5), (4.0, 7.5), (5.0, 9.5), (6.0, 11.5), (8.0, 15.0)]:
        ims_1 = 0.5 * (math.pi / (2.0 * (R2 - R1))) ** 2
        # Include IMS error directly inside the outer 1e potential (and k*ims_1 for inner core)
        e0_k2, e1_k2 = outer_1e_ground_state(R1, R2, lambda r: -4.0 / r + 2.0 / (r + R2) - np.where(r <= R2, ims_1, 0.0))
        e0_k3, e1_k3 = outer_1e_ground_state(R1, R2, lambda r: -4.0 / r + 3.0 / (r + R2) - np.where(r <= R2, ims_1, 0.0))
        gap2 = CORE_ENERGIES[4][2] - E_Be
        gap3 = CORE_ENERGIES[4][3] - E_Be
        # Note: for spin-1/2 fermions, 4 outer electrons can put at most 2 in 1s-like (l=0, k=0) and 2 in next lowest!
        # (Ignoring l=1 which is slightly higher than l=0,k=0; let's check both 4*e0 and 2*e0+2*e1!)
        print(f"  ({R1:4.1f},{R2:4.1f}) | ims_1={ims_1:.4f} | k=2: gap={gap2:+.4f}, 4*e0={4*e0_k2:+.4f}, net(4e0-2*ims)={gap2+4*e0_k2-2*ims_1:+.4f} "
              f"| k=3: gap={gap3:+.4f}, 3*e0={3*e0_k3:+.4f}, net(3e0-3*ims)={gap3+3*e0_k3-3*ims_1:+.4f}")


if __name__ == "__main__":
    analyze_core_correlation_tax()
    test_localized_ims_core_sector_balance()
    test_be6_2body_core_numerical_margin()
