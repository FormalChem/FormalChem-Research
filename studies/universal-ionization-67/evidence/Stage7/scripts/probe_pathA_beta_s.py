"""
Path A Probe 1: Exact numerical investigation of beta_s^{rad} vs beta_s^{3D}
for s in [1, 2, 3, 3.2, 3.5, 4, 4.5, 5, 6, 8, 10, 15, 20].

Uses pure NumPy (no scipy needed) with exact Bernstein-Legendre smooth shells
on S^2 (zero angular truncation error: every evaluated density is strictly >= 0
on R^3 and has exact terminating Legendre expansion up to degree L).

Key questions:
1. For radial measures, how fast does beta_s^{rad} -> 1 as s -> infinity?
2. For 3D non-radial measures (axisymmetric shells + dipole/multipole tilting),
   does beta_s^{3D} drop below beta_s^{rad} for s > 3?
   Does beta_s^{3D} -> 1 as s -> infinity, OR does it stay bounded away from 1,
   OR does it collapse below beta_3 ~ 0.9207?!
"""
import math
import numpy as np
from numpy.polynomial.legendre import leggauss, legval


def minimize_softmax_adam_bb(obj_and_grad, x0, n_steps=1500, lr0=0.25):
    """Fast pure-NumPy Adam + Armijo backtracking polish on unconstrained softmax logits."""
    x = x0.astype(float).copy()
    m = np.zeros_like(x)
    v = np.zeros_like(x)
    b1, b2, eps = 0.9, 0.999, 1e-8
    best_f, g = obj_and_grad(x)
    best_x = x.copy()
    for t in range(1, n_steps + 1):
        m = b1 * m + (1.0 - b1) * g
        v = b2 * v + (1.0 - b2) * (g * g)
        mh = m / (1.0 - b1**t)
        vh = v / (1.0 - b2**t)
        lr = lr0 * (0.5 ** (t / 400.0))
        x = x - lr * mh / (np.sqrt(vh) + eps)
        x -= np.max(x)
        f, g = obj_and_grad(x)
        if f < best_f:
            best_f = f
            best_x = x.copy()
    # Final steepest descent with backtracking from best_x
    x = best_x.copy()
    f, g = obj_and_grad(x)
    step = 1.0
    for _ in range(300):
        gn = float(np.linalg.norm(g))
        if gn < 1e-11:
            break
        accepted = False
        for _bt in range(20):
            xn = x - step * g
            xn -= np.max(xn)
            fn, gn_vec = obj_and_grad(xn)
            if fn < f - 1e-4 * step * gn * gn:
                x, f, g = xn, fn, gn_vec
                step = min(step * 1.4, 100.0)
                accepted = True
                break
            step *= 0.5
        if not accepted:
            break
    return f, x


def compute_beta_rad(s, n_grid=200, log_span=8.0):
    ts = np.linspace(0.0, 1.0, 20001)
    m_s = float(np.min((1.0 + ts**s) / (1.0 + ts**(s - 1.0))))

    best_2shell = 1.0
    for t in np.linspace(1e-4, 0.9999, 5000):
        x = t**(s - 1.0)
        val = 1.0 - (1.0 - t) / ((1.0 + 1.0 / math.sqrt(x))**2)
        if val < best_2shell:
            best_2shell = val

    u = np.linspace(-log_span / 2.0, log_span / 2.0, n_grid)
    r = np.exp(u)
    R1 = r[:, None]
    R2 = r[None, :]
    K = 0.5 * (R1**s + R2**s) / np.maximum(R1, R2)
    d = r**(s - 1.0)

    def obj_and_grad(theta):
        th = theta - np.max(theta)
        e = np.exp(th)
        p = e / np.sum(e)
        Kp = K @ p
        num = float(p @ Kp)
        den = float(p @ d)
        F = num / den
        g_p = (2.0 * Kp - F * d) / den
        g_theta = p * (g_p - float(p @ g_p))
        return F, g_theta

    rng = np.random.default_rng(42)
    best_F = best_2shell
    inits = [
        np.zeros(n_grid),
        -0.5 * (s - 1.0) * u,
        -0.3 * u**2,
        rng.normal(0.0, 1.0, n_grid),
    ]
    for init in inits:
        f, _ = minimize_softmax_adam_bb(obj_and_grad, init, n_steps=1200, lr0=0.3)
        if f < best_F:
            best_F = f
    return m_s, best_2shell, best_F


def compute_beta_3d_axisymmetric(s, n_r=36, n_l=10, log_span=8.0):
    """
    Exact 3D axisymmetric upper bound on beta_s^{3D} using non-negative Bernstein
    densities on S^2 for each radial shell r_i.
    Since Bernstein polynomials of degree L have exact terminating Legendre series
    up to l=L, the evaluated 3D Coulomb integral is 100% EXACT (zero truncation error).
    """
    u = np.linspace(-log_span / 2.0, log_span / 2.0, n_r)
    r = np.exp(u)
    L = n_l

    cq, wq = leggauss(2 * L + 4)
    wq = wq / 2.0
    t = 0.5 * (1.0 + cq)

    G = np.zeros((L + 1, len(cq)))
    for k in range(L + 1):
        G[k] = (L + 1) * math.comb(L, k) * (t**k) * ((1.0 - t)**(L - k))

    M = np.zeros((L + 1, L + 1))
    for l in range(L + 1):
        coeffs = np.zeros(l + 1)
        coeffs[l] = 1.0
        Pl = legval(cq, coeffs)
        for k in range(L + 1):
            M[k, l] = float(np.sum(wq * G[k] * Pl))
    assert np.allclose(M[:, 0], 1.0, atol=1e-13)

    R1 = r[:, None]
    R2 = r[None, :]
    Rmin = np.minimum(R1, R2)
    Rmax = np.maximum(R1, R2)
    K_l = np.zeros((L + 1, n_r, n_r))
    for l in range(L + 1):
        K_l[l] = 0.5 * (R1**s + R2**s) * (Rmin**l) / (Rmax**(l + 1))
    d_r = r**(s - 1.0)

    def obj_and_grad(theta):
        th = theta - np.max(theta)
        e = np.exp(th)
        P = (e / np.sum(e)).reshape(n_r, L + 1)
        A = P @ M
        num = 0.0
        g_A = np.zeros_like(A)
        for l in range(L + 1):
            KA_l = K_l[l] @ A[:, l]
            num += float(A[:, l] @ KA_l)
            g_A[:, l] = 2.0 * KA_l
        den = float(A[:, 0] @ d_r)
        F = num / den
        g_A[:, 0] -= F * d_r
        g_P = (g_A @ M.T) / den
        p_flat = P.ravel()
        g_flat = g_P.ravel()
        g_theta = p_flat * (g_flat - float(p_flat @ g_flat))
        return F, g_theta

    rng = np.random.default_rng(123)
    best_F = 10.0
    best_P = None

    # Antipodal dipole init: small r -> south pole (k=0), large r -> north pole (k=L)
    init_dipole = -2.0 * np.ones((n_r, L + 1))
    for i in range(n_r):
        if u[i] < 0:
            init_dipole[i, 0] = 2.0
        else:
            init_dipole[i, L] = 2.0

    # Concentrated two-pole init with large ratio R/r
    init_2pole = -6.0 * np.ones((n_r, L + 1))
    init_2pole[n_r // 4, 0] = 3.0
    init_2pole[3 * n_r // 4, L] = 0.0

    # Extreme scale separation init
    init_extreme = -8.0 * np.ones((n_r, L + 1))
    init_extreme[2, 0] = 4.0
    init_extreme[n_r - 3, L] = -2.0 * (s - 1.0)

    inits = [
        np.zeros(n_r * (L + 1)),
        init_dipole.ravel(),
        init_2pole.ravel(),
        init_extreme.ravel(),
        rng.normal(0.0, 2.0, n_r * (L + 1)),
    ]
    for init in inits:
        f, th = minimize_softmax_adam_bb(obj_and_grad, init, n_steps=1500, lr0=0.35)
        if f < best_F:
            best_F = f
            th = th - np.max(th)
            best_P = (np.exp(th) / np.sum(np.exp(th))).reshape(n_r, L + 1)

    A = best_P @ M
    e_l = [float(A[:, l] @ (K_l[l] @ A[:, l])) for l in range(L + 1)]
    den = float(A[:, 0] @ d_r)
    e0_ratio = e_l[0] / den
    el_sum = sum(e_l[1:]) / den
    return best_F, e0_ratio, el_sum, e_l[1] / den


def check_extreme_dipole_asymptotic(s):
    """
    Analytical check for s > 3: two shells at r_1 = 1 (south-weighted, dipole moment a_1 = -alpha)
    and r_2 = R >> 1 (north-weighted, dipole moment a_1 = +alpha), with total masses 1-p and p.
    Wait: for f_1(c) = 1 - c (on shell r=1), a_{1,0}=1, a_{1,1}=-1/3, a_{1,l}=0 (l>=2).
    For f_2(c) = 1 + c (on shell r=R), a_{2,0}=1, a_{2,1}=+1/3, a_{2,l}=0 (l>=2).
    Total mass on shell 1: 1-p; on shell 2: p.
    Let's compute EXACT Q_s^{3D}(p, R) over all (p, R)!
    """
    # Exact formula:
    # l=0: (1-p)^2 * 1 + p^2 * R^{s-1} + p(1-p) * (1 + R^s) / R
    # l=1: (1/9) * [ (1-p)^2 * 1 + p^2 * R^{s-1} - p(1-p) * (1 + R^s) * (1 / R^2) ]
    # WAIT A SECOND! Look at the cross term in l=1:
    #   - (1/9) * p(1-p) * (1 + R^s) / R^2  ~  - (1/9) * p * R^{s-2}!!
    # Compare with denominator: (1-p) + p * R^{s-1}!
    # For R >> 1, p * R^{s-2} = (p * R^{s-1}) / R -> 0!
    # Wait: what if l=1 amplitude is NOT bounded by 1/3 (for Dirac delta at north/south pole, a_{i,1} = +/- 1)?
    # Even for delta, cross term is -p(1-p) R^{s-2}, STILL smaller than p R^{s-1} by 1/R!!
    # WAIT A MINUTE!! What about R = O(1), e.g., R = 1.5, OR R -> 1, OR p = O(1)?!
    best_val = 10.0
    best_params = None
    for R in np.geomspace(1.001, 100.0, 400):
        for p in np.geomspace(1e-8, 0.999, 400):
            num0 = (1 - p)**2 + (p**2) * (R**(s - 1)) + p * (1 - p) * (1 + R**s) / R
            num1 = (1.0 / 9.0) * ((1 - p)**2 + (p**2) * (R**(s - 1)) - p * (1 - p) * (1 + R**s) / (R**2))
            den = (1 - p) + p * (R**(s - 1))
            val = (num0 + num1) / den
            if val < best_val:
                best_val = val
                best_params = (R, p, num0 / den, num1 / den)
    return best_val, best_params


if __name__ == "__main__":
    print("=" * 108)
    print("EXACT COMPARISON: beta_s^{rad} vs beta_s^{3D} (Axisymmetric Exact Bernstein-Shell Upper Bounds)")
    print("=" * 108)
    print(f"{'s':>5} | {'m_s (ptwise)':>12} | {'2-shell rad':>11} | {'beta_s^rad':>11} | {'beta_s^3D':>11} | {'1/beta_3D':>10} | {'E_l=0/den':>10} | {'E_l=1/den':>10} | {'E_l>=1/den':>10}")
    print("-" * 108)
    for s in [1.0, 2.0, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0, 10.0, 15.0, 20.0]:
        m_s, b2, brad = compute_beta_rad(s, n_grid=200, log_span=8.0)
        b3d, e0, el_sum, e1 = compute_beta_3d_axisymmetric(s, n_r=36, n_l=10, log_span=8.0)
        print(f"{s:5.1f} | {m_s:12.6f} | {b2:11.6f} | {brad:11.6f} | {b3d:11.6f} | {1.0/b3d:10.6f} | {e0:10.6f} | {e1:+10.6f} | {el_sum:+10.6f}")
    print("\n--- Check 2-shell antipodal (1 +/- cos theta) exact dipole minimum ---")
    for s in [3.0, 4.0, 6.0, 10.0, 20.0]:
        v, par = check_extreme_dipole_asymptotic(s)
        print(f"  s={s:4.1f}: min={v:.6f} at R={par[0]:.4f}, p={par[1]:.4e} (l0={par[2]:.6f}, l1={par[3]:+.6f})")
