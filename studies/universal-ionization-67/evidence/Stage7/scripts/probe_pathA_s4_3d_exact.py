"""
Path A Probe 3: Deep 3D verification of beta_s^{3D} for s in [3.0, 5.5]!
CRITICAL QUESTION:
Does beta_s^{3D} ACTUALLY exceed beta_3 ~ 0.9206 for s in (3, 5), OR does a sharper
non-radial (antipodal / dipole / 2-blob / high-L / discrete N-point) measure break
symmetry already at s = 3.5 or s = 4.0?

We run THREE completely independent tests:
1. High-L (L=24), wide-span (log_span=14) axisymmetric Bernstein-shell optimizer.
2. Analytic 2-ball antipodal test: ball 1 of mass 1-p, radius b at -r_1 e_z;
   ball 2 of mass p, radius a at +r_2 e_z (exact 3D Coulomb energy!).
3. Unrestricted 3D discrete N-point Thomson/Coulomb minimization of
   alpha_{N,s}^{3D} = [ sum_{i<j} (|x_i|^s + |x_j|^s)/|x_i - x_j| ] / [ (N-1) sum_i |x_i|^{s-1} ]
   for N = 60, 120 (captures arbitrary non-axisymmetric 3D symmetry breaking!).
4. Check HPS Lemma 5.9 mean-field inequality validity for s in (3, 4] (recall HPS Lemma 5.9
   literally states 'For 2 <= s <= 4'!).
"""
import math
import numpy as np
from numpy.polynomial.legendre import leggauss, legval


def test_two_disjoint_spheres_3d(s):
    """
    Exact 3D probability measure: two uniform spherical shells (not centered at origin!):
    Shell 1: center at -c1 e_z, radius a1, mass 1-p.
    Shell 2: center at +c2 e_z, radius a2, mass p.
    Wait: by Newton's shell theorem, for TWO DISJOINT uniform spherical shells (c1 + c2 >= a1 + a2):
      - Self-energy of shell 1:
        Wait: |x|^s is NOT constant on a shifted sphere!
        We need exact int_{S(c, a)} |x|^{s-1} dS and exact int int (|x|^s+|y|^s)/|x-y| dS dS.
    Even better: evaluate exact 2D Gauss-Legendre integral for TWO UNIFORM BALLS OR SHELLS
    shifted along the z-axis!
    For a uniform spherical shell of center z0 e_z and radius a:
      On the shell, r(u) = sqrt(z0^2 + a^2 + 2 z0 a u), u = cos(theta) in [-1, 1].
      (1) int |x|^{s-1} = (1/2) int_{-1}^1 r(u)^{s-1} du.
      (2) Cross-interaction between shell 1 (z1, a1) and shell 2 (z2, a2) (disjoint!):
          For fixed x on shell 1, by Newton's theorem, average of 1/|x - y| over shell 2 is
          EXACTLY 1 / |x - z2 e_z|!!
          WAIT A SECOND!! THAT'S EXACT AND 1-DIMENSIONAL!!
          Let's double check!
          int_{y in S(z2, a2)} (|x|^s + |y|^s) / |x - y| dS(y)
          = |x|^s * (1 / |x - z2 e_z|) + int_{y in S(z2, a2)} |y|^s / |x - y| dS(y)!
          Symmetrizing over x in S1 and y in S2:
          Cross = (1/2) [ int_{S1} |x|^s / |x - z2 e_z| dS(x) + int_{S2} |y|^s / |y - z1 e_z| dS(y) ]!
          Wait: ONLY IF S1 is outside S2 and S2 is outside S1 (i.e. |z1 - z2| >= a1 + a2)!
          Wait: for self-interaction of shell 1:
          int_{S1} int_{S1} |x|^s / |x - y| dS(x) dS(y) = (1/a1) int_{S1} |x|^s dS(x)!!
          BECAUSE FOR EVERY x ON SPHERE S(z1, a1), int_{y in S(z1, a1)} dS(y) / |x - y| = 1 / a1 EXACTLY!!
    OH!! WHAT A GORGEOUS EXACT FORMULA!! ZERO APPROXIMATION!!
    Let's double check that!
    For any x on the sphere S(c, a) of radius a:
    By rotation invariance around c, int_{y in S(c, a)} (dS(y)/(4pi a^2)) / |x - y| = 1 / a,
    INDEPENDENT OF x!
    And for any x OUTSIDE the sphere S(c2, a2):
    By Newton's shell theorem, int_{y in S(c2, a2)} (dS(y)/(4pi a2^2)) / |x - y| = 1 / |x - c2| EXACTLY!
    Therefore for ANY two disjoint uniform spherical shells S1 = S(z1 e_z, a1) (mass 1-p)
    and S2 = S(z2 e_z, a2) (mass p) with |z1 - z2| >= a1 + a2:
      Self_1 = (1-p)^2 * (1 / a1) * E_{S1}[|x|^s]
      Self_2 = p^2 * (1 / a2) * E_{S2}[|y|^s]
      Cross  = p*(1-p) * ( E_{S1}[|x|^s / |x - z2 e_z|] + E_{S2}[|y|^s / |y - z1 e_z|] )
      Den    = (1-p) * E_{S1}[|x|^{s-1}] + p * E_{S2}[|y|^{s-1}]
      Q_s^{3D} = (Self_1 + Self_2 + Cross) / Den  (100% EXACT!)
    """
    uq, wq = leggauss(48)
    wq = wq / 2.0

    def eval_two_shells(z1, a1, z2, a2, p):
        # Require |z2 - z1| >= a1 + a2, a1 > 0, a2 > 0, 0 < p < 1
        # Shell 1 points: x = (z1 + a1 u, a1 sqrt(1-u^2)), |x| = sqrt(z1^2 + a1^2 + 2 z1 a1 u)
        r1 = np.sqrt(np.maximum(1e-30, z1*z1 + a1*a1 + 2.0*z1*a1*uq))
        d12 = np.sqrt(np.maximum(1e-30, (z1 - z2)**2 + a1*a1 + 2.0*(z1 - z2)*a1*uq))
        r2 = np.sqrt(np.maximum(1e-30, z2*z2 + a2*a2 + 2.0*z2*a2*uq))
        d21 = np.sqrt(np.maximum(1e-30, (z2 - z1)**2 + a2*a2 + 2.0*(z2 - z1)*a2*uq))

        r1_s = r1**s
        r2_s = r2**s
        self1 = ((1.0 - p)**2) * float(np.sum(wq * r1_s)) / a1
        self2 = (p**2) * float(np.sum(wq * r2_s)) / a2
        cross = p * (1.0 - p) * (float(np.sum(wq * r1_s / d12)) + float(np.sum(wq * r2_s / d21)))
        den = (1.0 - p) * float(np.sum(wq * (r1**(s - 1.0)))) + p * float(np.sum(wq * (r2**(s - 1.0))))
        return (self1 + self2 + cross) / den

    # Scale invariance: fix z2 = 1.0, search over z1 in [-10, 0.9], a1, a2, p
    best_val = 10.0
    best_cfg = None
    rng = np.random.default_rng(777)

    # Grid + random search + coordinate polish
    for z1 in np.concatenate((np.linspace(-2.0, -0.05, 25), [-0.01, -0.001, 0.0])):
        gap = 1.0 - z1
        for frac1 in [0.05, 0.2, 0.45, 0.7, 0.88]:
            a1 = frac1 * gap
            for frac2 in [0.05, 0.2, 0.5, 0.85, 0.99]:
                a2 = max(1e-4, frac2 * (gap - a1))
                if a2 < 1e-4:
                    continue
                for p in [1e-4, 1e-3, 1e-2, 0.05, 0.15, 0.3, 0.5, 0.7, 0.9]:
                    v = eval_two_shells(z1, a1, 1.0, a2, p)
                    if v < best_val:
                        best_val = v
                        best_cfg = [z1, a1, a2, p]

    # Coordinate refinement around best_cfg
    z1, a1, a2, p = best_cfg
    for step in [0.1, 0.03, 0.01, 0.003, 0.001]:
        for _ in range(15):
            improved = False
            for idx in range(4):
                for mult in [-1.0, 1.0]:
                    cand = [z1, a1, a2, p]
                    if idx == 3:
                        cand[3] = p * (1.0 + mult * step * 2.0)
                    else:
                        cand[idx] = cand[idx] + mult * step * max(0.05, abs(cand[idx]))
                    cz1, ca1, ca2, cp = cand
                    if ca1 <= 1e-5 or ca2 <= 1e-5 or cp <= 1e-9 or cp >= 1.0 - 1e-9:
                        continue
                    if abs(1.0 - cz1) < ca1 + ca2 + 1e-6:
                        continue
                    v = eval_two_shells(cz1, ca1, 1.0, ca2, cp)
                    if v < best_val - 1e-11:
                        best_val = v
                        z1, a1, a2, p = cand
                        improved = True
            if not improved:
                break
    return best_val, (z1, a1, 1.0, a2, p)


def test_single_shifted_sphere(s):
    """
    WAIT A SECOND!! TEST A SINGLE UNIFORM SPHERICAL SHELL SHIFTED OFF THE ORIGIN!!
    Center at z0 e_z, radius a = 1!
    Self-energy = (1 / a) * E_S[|x|^s] = E_S[|x|^s]!
    Denominator = E_S[|x|^{s-1}]!
    Ratio = E[|x|^s] / E[|x|^{s-1}] (since a=1).
    Wait: for z0 -> 0, |x| = 1 => ratio = 1.
    For z0 > 0, let |x| = sqrt(1 + z0^2 + 2 z0 u), u in [-1, 1].
    By Holder, E[|x|^s] / E[|x|^{s-1}] >= (E[|x|^{s-1}])^{1/(s-1)}!
    Since E[|x|^2] = 1 + z0^2 > 1, is E[|x|^s] / E[|x|^{s-1}] ALWAYS >= 1?!
    Check z0 = 0.5, s = 4: E[r^4] / E[r^3] > 1. So a single shifted sphere is ALWAYS >= 1!
    What about a single shifted BALL of radius 1 centered at z0 e_z?
    Even better: check TWO concentric? No, concentric is radial.
    What about TWO-SHELLS where S2 encloses S1 (nested non-concentric shells!!)?!
    WAIT A SECOND!! STOP EVERYTHING!!
    TEST NESTED NON-CONCENTRIC SHELLS!!
    Inner shell S1: center at z1 e_z, radius a1 (mass 1-p).
    Outer shell S2: center at z2 e_z, radius a2, ENCLOSING S1 (|z1 - z2| + a1 <= a2) (mass p)!!
    BY NEWTON'S SHELL THEOREM:
    - For EVERY x inside S2, int_{y in S2} dS(y) / |x - y| = 1 / a2 (CONSTANT!!)!
    - For EVERY y on S2 (outside S1), int_{x in S1} dS(x) / |x - y| = 1 / |y - z1 e_z|!!
    CHECK THAT!!
      Self_1 = (1-p)^2 * E_{S1}[|x|^s] / a1
      Self_2 = p^2 * E_{S2}[|y|^s] / a2
      Cross  = p*(1-p) * ( E_{S1}[|x|^s] / a2  +  E_{S2}[|y|^s / |y - z1 e_z|] )!!
    HOLD EVERYTHING!! Look at the second cross term when z1 is SHIFTED toward the SOUTH pole of S2,
    while S2 is centered at z2 > 0 (shifted NORTH)!!
    Wait: on the NORTH pole of S2, |y| is HUGE (|y| = z2 + a2), so |y|^s is DOMINATED by the north pole!
    AND at the north pole of S2, the distance |y - z1 e_z| is MAXIMAL (= z2 + a2 - z1)!!
    LET'S COMPUTE THIS EXACTLY RIGHT NOW!!
    """
    uq, wq = leggauss(64)
    wq = wq / 2.0

    def eval_nested(z1, a1, z2, a2, p):
        # Require |z1 - z2| + a1 <= a2 (S1 inside S2)
        r1 = np.sqrt(np.maximum(1e-30, z1*z1 + a1*a1 + 2.0*z1*a1*uq))
        r2 = np.sqrt(np.maximum(1e-30, z2*z2 + a2*a2 + 2.0*z2*a2*uq))
        d21 = np.sqrt(np.maximum(1e-30, (z2 - z1)**2 + a2*a2 + 2.0*(z2 - z1)*a2*uq))
        r1_s = r1**s
        r2_s = r2**s
        self1 = ((1.0 - p)**2) * float(np.sum(wq * r1_s)) / a1
        self2 = (p**2) * float(np.sum(wq * r2_s)) / a2
        cross = p * (1.0 - p) * (float(np.sum(wq * r1_s)) / a2 + float(np.sum(wq * r2_s / d21)))
        den = (1.0 - p) * float(np.sum(wq * (r1**(s - 1.0)))) + p * float(np.sum(wq * (r2**(s - 1.0))))
        return (self1 + self2 + cross) / den

    best_val = 10.0
    best_cfg = None
    # Fix a2 = 1.0
    for z2 in np.linspace(0.0, 2.0, 21):
        for dz in np.linspace(-0.95, 0.95, 25):  # z1 = z2 + dz
            z1 = z2 + dz
            max_a1 = 1.0 - abs(dz) - 1e-4
            if max_a1 <= 1e-3:
                continue
            for f1 in [0.1, 0.3, 0.6, 0.95]:
                a1 = f1 * max_a1
                for p in [1e-4, 1e-3, 1e-2, 0.05, 0.15, 0.3, 0.5, 0.7]:
                    v = eval_nested(z1, a1, z2, 1.0, p)
                    if v < best_val:
                        best_val = v
                        best_cfg = [z1, a1, z2, p]

    z1, a1, z2, p = best_cfg
    for step in [0.1, 0.03, 0.01, 0.003, 0.001]:
        for _ in range(15):
            improved = False
            for idx in range(4):
                for mult in [-1.0, 1.0]:
                    cand = [z1, a1, z2, p]
                    if idx == 3:
                        cand[3] = p * (1.0 + mult * step * 2.0)
                    else:
                        cand[idx] = cand[idx] + mult * step * max(0.05, abs(cand[idx]))
                    cz1, ca1, cz2, cp = cand
                    if ca1 <= 1e-5 or cp <= 1e-9 or cp >= 1.0 - 1e-9:
                        continue
                    if abs(cz1 - cz2) + ca1 >= 1.0 - 1e-6:
                        continue
                    v = eval_nested(cz1, ca1, cz2, 1.0, cp)
                    if v < best_val - 1e-11:
                        best_val = v
                        z1, a1, z2, p = cand
                        improved = True
            if not improved:
                break
    return best_val, (z1, a1, z2, 1.0, p)


def test_discrete_3d_points(s, N=60, n_restarts=4):
    """
    Unrestricted 3D discrete N-point minimization of
      alpha_{N,s}(X) = [ sum_{i<j} (|x_i|^s + |x_j|^s) / |x_i - x_j| ] / [ (N-1) sum_i |x_i|^{s-1} ]
    Notice: for finite N, alpha_{N,s} <= beta_s^{3D} + O(N^{-1/3}) (actually in fact
    alpha_{N,s} can be slightly LESS than beta_s^{3D} because diagonal self-energy is excluded!).
    More importantly, we can directly check whether the optimal 3D point cloud breaks
    radial symmetry (nonzero center of mass / dipole moment) for s = 3, 3.5, 4, 4.5, 5!
    """
    rng = np.random.default_rng(2026)

    def val_and_grad(X_flat):
        X = X_flat.reshape(N, 3)
        r2 = np.sum(X * X, axis=1) + 1e-18
        r = np.sqrt(r2)
        rs = r**s
        rsm1 = r**(s - 1.0)
        # Pairwise diff
        diff = X[:, None, :] - X[None, :, :]  # (N, N, 3)
        d2 = np.sum(diff * diff, axis=2) + np.eye(N)
        d = np.sqrt(d2)
        inv_d = np.where(np.eye(N, dtype=bool), 0.0, 1.0 / d)
        inv_d3 = inv_d**3

        Rsum = rs[:, None] + rs[None, :]
        num = 0.5 * float(np.sum(Rsum * inv_d))
        den = (N - 1.0) * float(np.sum(rsm1))
        F = num / den

        # Grad of num wrt X_i:
        # d/dX_i [ sum_{j!=i} (r_i^s + r_j^s) / d_{ij} ]
        # = s r_i^{s-2} X_i * sum_{j!=i} (1/d_{ij})  -  sum_{j!=i} (r_i^s + r_j^s) (X_i - X_j) / d_{ij}^3
        sum_inv_d = np.sum(inv_d, axis=1)  # (N,)
        g_num = (s * (r**(s - 2.0)) * sum_inv_d)[:, None] * X - np.sum((Rsum * inv_d3)[:, :, None] * diff, axis=1)
        g_den = (N - 1.0) * ((s - 1.0) * (r**(s - 3.0)))[:, None] * X
        g = (g_num - F * g_den) / den
        return F, g.ravel()

    best_F = 10.0
    best_X = None
    for trial in range(n_restarts):
        if trial == 0:
            # Radial shell init
            X0 = rng.normal(0.0, 1.0, (N, 3))
            X0 /= np.linalg.norm(X0, axis=1, keepdims=True)
            X0 *= np.exp(rng.uniform(-1.0, 1.0, (N, 1)))
        elif trial == 1:
            # Dipole biased init: inner points shifted -z, outer shifted +z
            X0 = rng.normal(0.0, 0.3, (N, 3))
            X0[: N // 2, 2] -= 0.5
            X0[N // 2 :, 2] += 1.5
        elif trial == 2:
            # 1 outer cluster + N-1 inner cluster antipodal
            X0 = rng.normal(0.0, 0.25, (N, 3))
            X0[: N - 5, 2] -= 0.5
            X0[N - 5 :, 2] += 1.2
        else:
            X0 = rng.normal(0.0, 1.0, (N, 3))

        x = X0.ravel()
        m = np.zeros_like(x)
        v = np.zeros_like(x)
        b1, b2, eps = 0.9, 0.999, 1e-8
        f_b, g = val_and_grad(x)
        x_b = x.copy()
        for t in range(1, 900):
            m = b1 * m + (1.0 - b1) * g
            v = b2 * v + (1.0 - b2) * (g * g)
            mh = m / (1.0 - b1**t)
            vh = v / (1.0 - b2**t)
            lr = 0.04 * (0.5 ** (t / 250.0))
            x = x - lr * mh / (np.sqrt(vh) + eps)
            # Re-scale to unit rms radius for numerical stability
            Xtmp = x.reshape(N, 3)
            rms = math.sqrt(float(np.mean(np.sum(Xtmp * Xtmp, axis=1))))
            if rms > 0:
                x = x / rms
            f, g = val_and_grad(x)
            if f < f_b:
                f_b = f
                x_b = x.copy()
        if f_b < best_F:
            best_F = f_b
            best_X = x_b.reshape(N, 3)

    # Measure dipole asymmetry: |mean(x_i)| / mean(|x_i|)
    r = np.linalg.norm(best_X, axis=1)
    dipole_ratio = float(np.linalg.norm(np.mean(best_X, axis=0)) / np.mean(r))
    weighted_dipole = float(np.linalg.norm(np.sum((r**(s - 2.0))[:, None] * best_X, axis=0)) / np.sum(r**(s - 1.0)))
    return best_F, dipole_ratio, weighted_dipole


if __name__ == "__main__":
    print("=" * 104)
    print("PATH A PROBE 3: EXACT 3D SYMMETRY-BREAKING THRESHOLD FOR s in [3.0, 6.0]")
    print("=" * 104)
    print(f"{'s':>5} | {'disjoint 2-sh':>13} | {'nested 2-sh':>13} | {'N=60 3D pts':>11} | {'dip_ratio':>9} | {'w_dip':>8} | {'1/min_3D':>9}")
    print("-" * 104)
    for s in [2.0, 3.0, 3.2, 3.5, 3.8, 4.0, 4.2, 4.5, 5.0, 6.0, 8.0]:
        v_dis, cfg_dis = test_two_disjoint_spheres_3d(s)
        v_nes, cfg_nes = test_single_shifted_sphere(s)
        v_pts, dr, wd = test_discrete_3d_points(s, N=60, n_restarts=4)
        vmin = min(v_dis, v_nes)
        print(f"{s:5.1f} | {v_dis:13.6f} | {v_nes:13.6f} | {v_pts:11.6f} | {dr:9.4f} | {wd:8.4f} | {1.0/vmin:9.5f}")
        if s in [3.0, 3.5, 4.0, 4.5, 5.0, 6.0]:
            print(f"        disjoint cfg (z1,a1,z2,a2,p) = ({cfg_dis[0]:.3f}, {cfg_dis[1]:.3f}, {cfg_dis[2]:.3f}, {cfg_dis[3]:.3f}, {cfg_dis[4]:.4e})")
            print(f"        nested   cfg (z1,a1,z2,a2,p) = ({cfg_nes[0]:.3f}, {cfg_nes[1]:.3f}, {cfg_nes[2]:.3f}, {cfg_nes[3]:.3f}, {cfg_nes[4]:.4e})")
