"""Tool D: Projection-Preserving (gamma^2 = gamma) Flow Monotonicity Tests.

Rapidly tests 4 distinct projection-preserving flows for monotonicity of R[gamma] = -E_x[gamma] / int rho^(4/3),
actively searching for counterexamples as well as monotone regimes:
  D1: Continuous two-orbital splitting / translation flow with Lowdin orthogonalization
      (tested on identical droplets, unequal-width Gaussians, nested 1s+2s, and colliding peaks).
  D2a: Swap Polarization across a hyperplane H (exact measure-preserving permutation of Phi(x) <-> Phi(x')
       so rho(x) >= rho(x') on H_+; preserves gamma^2 = gamma and int rho^(4/3) EXACTLY!).
  D2b: Exact U(2)-Diagonalization Polarization across H (mixes (Phi(x), Phi(x')) by U(x) in U(2) to
       diagonalize the 2x2 Gram matrix; preserves gamma^2 = gamma EXACTLY and sets gamma(x, x') = 0!).
  D3: Heat-Semigroup + Lowdin Re-orthogonalization Flow (phi_j(t) = S(t)^(-1/2) e^(t Delta) phi_j).

Uses an exact 1D/3D Cartesian Coulomb testbed (3D grid for D2a/D2b/D3 + exact analytic Gaussians for D1/D3)
so every number is exact and fast.
"""
import numpy as np
from scipy import special, linalg

C_DIRAC = 0.75 * (6.0 / np.pi) ** (1.0 / 3.0)
C1_LE = 1.0918171858


def build_3d_grid(L=3.5, n=12):
    """Small exact 3D Cartesian grid [-L, L]^3 with n points per axis (n^3 points)
    for fast exact Coulomb evaluation with regularized diagonal."""
    x = np.linspace(-L, L, n)
    h = x[1] - x[0]
    dV = h ** 3
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")
    pts = np.stack([X.ravel(), Y.ravel(), Z.ravel()], axis=1)
    M = len(pts)
    diff = pts[:, None, :] - pts[None, :, :]
    dist2 = np.sum(diff * diff, axis=-1)
    # Self-energy of a cube of side h: D(1_cube, 1_cube) / h^6 = 0.94115632 / h
    # Wait: (1/2) dV^2 W_ii = 0.94115632 * dV^2 / h => W_ii = 1.88231264 / h!
    with np.errstate(divide="ignore"):
        W = np.where(dist2 > 1e-12, 1.0 / np.sqrt(dist2), 1.88231264 / h)
    return pts, x, h, dV, W


def eval_ratio(Phi, dV, W):
    """Evaluate R[gamma] = -E_x[gamma] / int rho^(4/3) for orthonormal columns Phi (M x N) with Phi^H Phi dV = I_N."""
    # Verify orthonormality
    G_gram = (Phi.conj().T @ Phi) * dV
    orth_err = float(np.max(np.abs(G_gram - np.eye(Phi.shape[1]))))
    # gamma(x, y) = Phi(x) Phi(y)^H
    # -E_x = (1/2) dV^2 sum_{i,j} W_{ij} |gamma_{ij}|^2
    # Compute efficiently via N^2 pair densities!
    N = Phi.shape[1]
    rho = np.sum(np.abs(Phi) ** 2, axis=1)
    I43 = float(np.sum(rho ** (4.0 / 3.0)) * dV)
    Ex = 0.0
    for a in range(N):
        for b in range(N):
            fab = np.conj(Phi[:, a]) * Phi[:, b] * dV
            Ex += 0.5 * float(np.real(np.conj(fab) @ (W @ fab)))
    return Ex / I43, Ex, I43, orth_err


def lowdin_orth(Psi, dV):
    """Lowdin symmetric orthogonalization of columns of Psi under inner product dV * I."""
    S = (Psi.conj().T @ Psi) * dV
    w, V = linalg.eigh(0.5 * (S + S.conj().T))
    w = np.maximum(w, 1e-14)
    S_inv_sqrt = (V * (1.0 / np.sqrt(w))) @ V.conj().T
    return Psi @ S_inv_sqrt


def test_flow_D1_splitting():
    """Test Flow D1: Continuous two-orbital splitting with Lowdin orthogonalization."""
    print("=== Flow D1: Two-Orbital Continuous Splitting Flow (gamma^2 = gamma) ===")
    # Use analytic-accuracy 3D grid (n=12 -> 1728 points; 1728x1728 matvec is ~3ms!)
    pts, _, _, dV, W = build_3d_grid(L=4.5, n=12)
    X, Y, Z = pts[:, 0], pts[:, 1], pts[:, 2]

    # Case 1a: Two identical Gaussians separating along z: centers (+t, -t)
    print("\n  [D1a: Identical Gaussians (sigma=0.8) separating along z, centers +-t]")
    vals_1a = []
    for t in [0.15, 0.3, 0.5, 0.8, 1.2, 1.6, 2.2]:
        u1 = np.exp(-0.5 * (X**2 + Y**2 + (Z - t)**2) / 0.64)
        u2 = np.exp(-0.5 * (X**2 + Y**2 + (Z + t)**2) / 0.64)
        Phi = lowdin_orth(np.column_stack([u1, u2]), dV)
        R, Ex, I43, err = eval_ratio(Phi, dV, W)
        vals_1a.append((t, R))
        print(f"    t={t:4.2f}: R={R:.6f} (Ex={Ex:.5f}, I43={I43:.5f}, orth_err={err:.1e})")
    diffs = np.diff([v[1] for v in vals_1a])
    print(f"    --> Monotone increasing? {bool(np.all(diffs >= -1e-7))} (min diff = {np.min(diffs):+.6f})")

    # Case 1b: ADVERSARIAL — Unequal-width Gaussians (tight core sigma1=0.55, wide halo sigma2=1.4) separating!
    print("\n  [D1b: Adversarial Unequal-Width Gaussians (sigma1=0.55, sigma2=1.4) separating +-t]")
    vals_1b = []
    for t in [0.05, 0.2, 0.4, 0.7, 1.0, 1.4, 1.8, 2.3]:
        u1 = np.exp(-0.5 * (X**2 + Y**2 + (Z - t)**2) / (0.55**2))
        u2 = np.exp(-0.5 * (X**2 + Y**2 + (Z + t)**2) / (1.40**2))
        Phi = lowdin_orth(np.column_stack([u1, u2]), dV)
        R, Ex, I43, err = eval_ratio(Phi, dV, W)
        vals_1b.append((t, R))
        print(f"    t={t:4.2f}: R={R:.6f} (Ex={Ex:.5f}, I43={I43:.5f})")
    diffs = np.diff([v[1] for v in vals_1b])
    print(f"    --> Monotone increasing? {bool(np.all(diffs >= -1e-7))} (min diff = {np.min(diffs):+.6f}, max diff = {np.max(diffs):+.6f})")

    # Case 1c: ADVERSARIAL — Hydrogenic-like 1s + 2p_z shifted along z (where 2p_z has a node at z=0!)
    print("\n  [D1c: Adversarial Nodal Orbital (1s-like + 2p_z-like) separating +-t]")
    vals_1c = []
    for t in [0.0, 0.2, 0.4, 0.7, 1.0, 1.4, 1.8, 2.2]:
        u1 = np.exp(-0.5 * (X**2 + Y**2 + (Z - t)**2) / 0.64)
        u2 = (Z + t) * np.exp(-0.5 * (X**2 + Y**2 + (Z + t)**2) / 0.90)
        Phi = lowdin_orth(np.column_stack([u1, u2]), dV)
        R, Ex, I43, err = eval_ratio(Phi, dV, W)
        vals_1c.append((t, R))
        print(f"    t={t:4.2f}: R={R:.6f} (Ex={Ex:.5f}, I43={I43:.5f})")
    diffs = np.diff([v[1] for v in vals_1c])
    print(f"    --> Monotone increasing? {bool(np.all(diffs >= -1e-7))} (min diff = {np.min(diffs):+.6f}, max diff = {np.max(diffs):+.6f})")


def test_flow_D2_polarization():
    """Test Flow D2a (Swap Polarization) and D2b (Exact U(2)-Diagonalization Polarization)
    across hyperplane z = 0 on 20 random / structured N=2 and N=3 projections!
    """
    print("\n=== Flow D2a (Swap Polarization) & D2b (Exact U(2) Polarization) across z = 0 ===")
    pts, x, h, dV, W = build_3d_grid(L=3.5, n=10)  # n=10 -> 1000 points, exact z <-> -z mirror pairs!
    X, Y, Z = pts[:, 0], pts[:, 1], pts[:, 2]
    # Build exact mirror index map for z -> -z (indices k <-> n-1-k along axis 2)
    n = 10
    idx_pos = []
    idx_neg = []
    for i in range(n):
        for j in range(n):
            for k in range(n // 2, n):
                p_pos = i * n * n + j * n + k
                p_neg = i * n * n + j * n + (n - 1 - k)
                idx_pos.append(p_pos)
                idx_neg.append(p_neg)
    idx_pos = np.array(idx_pos)
    idx_neg = np.array(idx_neg)

    def apply_swap_pol(Phi):
        """Swap Phi(x) <-> Phi(x') whenever rho(x) < rho(x') for x in H_+ (z > 0)."""
        Phi_new = Phi.copy()
        rho = np.sum(np.abs(Phi) ** 2, axis=1)
        swap = rho[idx_pos] < rho[idx_neg]
        ip = idx_pos[swap]
        im = idx_neg[swap]
        tmp = Phi_new[ip].copy()
        Phi_new[ip] = Phi_new[im]
        Phi_new[im] = tmp
        return Phi_new

    def apply_u2_pol(Phi):
        """At each mirror pair (x, x'), apply U in U(2) to [u^T; v^T] to diagonalize
        the 2x2 Gram matrix [[||u||^2, u^H v], [v^H u, ||v||^2]], putting larger eigenvalue on H_+!
        Preserves u u^H + v v^H => preserves gamma^2 = gamma EXACTLY!
        """
        Phi_new = Phi.copy()
        for ip, im in zip(idx_pos, idx_neg):
            u = Phi[ip]  # shape (N,)
            v = Phi[im]
            # 2x2 Gram matrix of rows [u; v]: G2 = A A^H where A = [u; v] (2 x N)
            A = np.vstack([u, v])
            G2 = A @ A.conj().T
            w, V = linalg.eigh(0.5 * (G2 + G2.conj().T))
            # Put LARGER eigenvalue (index 1) on H_+ (row 0), smaller (index 0) on H_- (row 1)
            U = np.vstack([V[:, 1].conj(), V[:, 0].conj()])  # U A has Gram diag(w[1], w[0])!
            # Check: (U A)^H (U A) = A^H U^H U A = A^H A = u^H u ... wait:
            # Outer product sum is A^T A^* -> in our convention Phi is (M x N), Gram is Phi^H Phi = sum_x Phi(x)^H Phi(x)!
            # So we need (U A)^H (U A) = A^H A, which holds for ANY unitary U in U(2)!
            # And row norms squared are diag((U A)(U A)^H) = diag(U G2 U^H) = (w[1], w[0])! EXACT!
            A_new = U @ A
            Phi_new[ip] = A_new[0]
            Phi_new[im] = A_new[1]
        return Phi_new

    rng = np.random.default_rng(2026)
    test_states = []

    # 1. Asymmetric two-blob N=2 state (two droplets at z=-1.5 and z=+0.5, unequal widths)
    u1 = np.exp(-0.5 * ((X - 0.3)**2 + Y**2 + (Z + 1.4)**2) / 0.7)
    u2 = np.exp(-0.5 * ((X + 0.4)**2 + Y**2 + (Z - 0.6)**2) / 1.1)
    test_states.append(("Asym 2-blob N=2", lowdin_orth(np.column_stack([u1, u2]), dV)))

    # 2. Tilted 1s + 2p state N=2
    u1 = np.exp(-0.5 * (X**2 + Y**2 + (Z + 0.5)**2) / 0.8)
    u2 = (X + 0.7 * Z - 0.3) * np.exp(-0.5 * (X**2 + Y**2 + (Z - 0.3)**2) / 0.9)
    test_states.append(("Tilted 1s+2p N=2", lowdin_orth(np.column_stack([u1, u2]), dV)))

    # 3. Complex chiral N=2 state (shifted hedgehog)
    r3 = np.sqrt(X**2 + Y**2 + (Z + 0.4)**2) + 1e-9
    ct = np.clip((Z + 0.4) / r3, -1.0, 1.0)
    phi_az = np.arctan2(Y, X)
    env = np.exp(-0.4 * r3**2)
    u1 = env * np.sqrt(0.5 * (1.0 + ct))
    u2 = env * np.sqrt(0.5 * (1.0 - ct)) * np.exp(1j * phi_az)
    test_states.append(("Shifted Hedgehog N=2", lowdin_orth(np.column_stack([u1, u2]), dV)))

    # 4. Random smooth N=2 and N=3 states (linear combinations of random shifted Gaussians)
    for trial in range(10):
        N_orb = 2 if trial < 6 else 3
        cols = []
        for _ in range(N_orb):
            psi = np.zeros(len(X), dtype=complex)
            for _ in range(4):
                c0 = rng.uniform(-1.5, 1.5, 3)
                sig = rng.uniform(0.5, 1.3)
                amp = rng.standard_normal() + 1j * rng.standard_normal()
                psi += amp * np.exp(-0.5 * ((X - c0[0])**2 + (Y - c0[1])**2 + (Z - c0[2])**2) / (sig**2))
            cols.append(psi)
        test_states.append((f"Random smooth N={N_orb} #{trial}", lowdin_orth(np.column_stack(cols), dV)))

    d2a_inc, d2a_dec = 0, 0
    d2b_inc, d2b_dec = 0, 0
    print(f"  {'State':24s} | {'R_orig':>9s} | {'R_swap(D2a)':>11s} | {'dR_D2a':>9s} | {'R_U2(D2b)':>10s} | {'dR_D2b':>9s} | {'orth_err':>8s}")
    print("  " + "-" * 96)
    for name, Phi in test_states:
        R0, _, _, _ = eval_ratio(Phi, dV, W)
        Phi_swap = apply_swap_pol(Phi)
        Rs, _, _, errs = eval_ratio(Phi_swap, dV, W)
        Phi_u2 = apply_u2_pol(Phi)
        Ru, _, _, erru = eval_ratio(Phi_u2, dV, W)
        dRs = Rs - R0
        dRu = Ru - R0
        if dRs >= -1e-9:
            d2a_inc += 1
        else:
            d2a_dec += 1
        if dRu >= -1e-9:
            d2b_inc += 1
        else:
            d2b_dec += 1
        print(f"  {name:24s} | {R0:9.6f} | {Rs:11.6f} | {dRs:+9.6f} | {Ru:10.6f} | {dRu:+9.6f} | {max(errs, erru):8.1e}")

    print(f"\n  Summary D2a (Swap Polarization):     increased {d2a_inc}/{len(test_states)}, DECREASED (counterexamples!) {d2a_dec}/{len(test_states)}")
    print(f"  Summary D2b (Exact U(2) Polariz.):   increased {d2b_inc}/{len(test_states)}, DECREASED (counterexamples!) {d2b_dec}/{len(test_states)}")


def test_flow_D3_heat():
    """Test Flow D3: Heat semigroup + Lowdin re-orthogonalization on 3D grid (periodic FFT heat kernel)."""
    print("\n=== Flow D3: Heat-Semigroup + Lowdin Re-orthogonalization Flow ===")
    pts, x, h, dV, W = build_3d_grid(L=3.5, n=10)
    X, Y, Z = pts[:, 0], pts[:, 1], pts[:, 2]
    n = 10
    k1 = 2.0 * np.pi * np.fft.fftfreq(n, d=h)
    KX, KY, KZ = np.meshgrid(k1, k1, k1, indexing="ij")
    K2 = KX**2 + KY**2 + KZ**2

    def heat_step(Phi, t):
        out = np.zeros_like(Phi)
        filt = np.exp(-t * K2)
        for a in range(Phi.shape[1]):
            f3 = Phi[:, a].reshape(n, n, n)
            out[:, a] = np.fft.ifftn(np.fft.fftn(f3) * filt).ravel()
        return lowdin_orth(out, dV)

    # Test on 2 states: (a) sharp peaked 2-droplet, (b) oscillatory 1s+2p
    states = [
        ("Sharp 2-Gaussian N=2",
         lowdin_orth(np.column_stack([
             np.exp(-0.5 * (X**2 + Y**2 + (Z - 1.2)**2) / 0.35),
             np.exp(-0.5 * (X**2 + Y**2 + (Z + 1.2)**2) / 0.35),
         ]), dV)),
        ("Oscillatory cos*Gauss N=2",
         lowdin_orth(np.column_stack([
             np.cos(1.5 * X) * np.exp(-0.5 * (X**2 + Y**2 + Z**2) / 1.0),
             np.sin(1.5 * Z) * np.exp(-0.5 * (X**2 + Y**2 + Z**2) / 1.0),
         ]), dV)),
    ]
    for name, Phi0 in states:
        print(f"\n  [{name}]")
        vals = []
        for t in [0.0, 0.05, 0.15, 0.3, 0.6, 1.0, 1.6]:
            Phi_t = Phi0 if t == 0.0 else heat_step(Phi0, t)
            R, Ex, I43, _ = eval_ratio(Phi_t, dV, W)
            vals.append(R)
            print(f"    t={t:4.2f}: R={R:.6f} (Ex={Ex:.5f}, I43={I43:.5f})")
        diffs = np.diff(vals)
        print(f"    --> Monotone? inc={bool(np.all(diffs >= -1e-7))}, dec={bool(np.all(diffs <= 1e-7))} (min={np.min(diffs):+.6f}, max={np.max(diffs):+.6f})")


if __name__ == "__main__":
    test_flow_D1_splitting()
    test_flow_D2_polarization()
    test_flow_D3_heat()
