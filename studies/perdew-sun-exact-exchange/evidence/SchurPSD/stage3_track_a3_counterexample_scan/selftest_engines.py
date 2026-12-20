"""Engine validation: every numeric route is checked against an exact value.

  1. s-Gaussian exchange for one normalised 1s function: X = sqrt(a/pi).
  2. closed-form primitive Coulomb integral against a brute-force 6D
     Gauss--Legendre quadrature.
  3. couple_L against the exact uniform-ball self integral 2 R^5 rho^2/15 and
     against the Emden droplet 1D formula.
  4. density moment: three quadrature schemes reproduce the Gaussian value.
  5. band-limited real-spherical-harmonic transform round trip.
"""
import math

import numpy as np

import a3core as core
import a3engines as eng

PI = math.pi


def exact_gauss(a):
    """rho = |phi|^2 for phi = (2a/pi)^{3/4} exp(-a r^2)."""
    X = math.sqrt(a / PI)
    I = (2 * a / PI) ** 2 * (3 * PI / (8 * a)) ** 1.5
    return X, I


def quad_coulomb_primitive(p, A, q, B):
    """Brute-force 6D quadrature of int int e^{-p|x-A|^2} e^{-q|y-B|^2}/|x-y|."""
    n_r, n_t, n_p = 18, 12, 24
    r1, w1 = core.radial_rule(n_r, 5.0, power=1.0)
    r2, w2 = core.radial_rule(n_r, 5.0, power=1.0)
    x, wx = np.polynomial.legendre.leggauss(n_t)
    phi = 2 * PI * (np.arange(n_p) + 0.5) / n_p
    sx = np.sqrt(1 - x**2)

    def build(centre, rr):
        P = np.empty((len(rr), n_t, n_p, 3))
        P[..., 0] = centre[0] + rr[:, None, None] * sx[None, :, None] * np.cos(phi)[None, None, :]
        P[..., 1] = centre[1] + rr[:, None, None] * sx[None, :, None] * np.sin(phi)[None, None, :]
        P[..., 2] = centre[2] + rr[:, None, None] * x[None, :, None]
        return P

    P1 = build(np.asarray(A, float), r1)
    P2 = build(np.asarray(B, float), r2)
    wgt1 = (w1 * r1**2)[:, None, None] * wx[None, :, None] * (2 * PI / n_p)
    wgt2 = (w2 * r2**2)[:, None, None] * wx[None, :, None] * (2 * PI / n_p)
    d1 = np.exp(-p * np.sum((P1 - np.asarray(A, float)) ** 2, -1)) * wgt1
    d2 = np.exp(-q * np.sum((P2 - np.asarray(B, float)) ** 2, -1)) * wgt2
    x1 = P1.reshape(-1, 3)
    y2 = P2.reshape(-1, 3)
    wx1 = d1.ravel()
    wx2 = d2.ravel()
    total = 0.0
    block = 128
    for a0 in range(0, len(x1), block):
        sl = slice(a0, a0 + block)
        dist = np.linalg.norm(x1[sl, None, :] - y2[None, :, :], axis=-1)
        total += float(wx1[sl] @ (1.0 / dist) @ wx2)
    return total


def main():
    print("=== 1. single Gaussian: s-Gaussian engine vs analytic ===")
    for a in (0.5, 1.0, 2.5):
        g = eng.SGauss([[0.0, 0.0, 0.0]], [a])
        nrm = (2 * a / PI) ** 0.75
        P = np.array([[nrm**2]])
        X = g.exchange(P)
        Xe, Ie = exact_gauss(a)
        print(f"  a={a:4.2f}  X_engine={X:.15f}  X_exact={Xe:.15f}  diff={X-Xe:+.2e}")

    print("=== 2. primitive Coulomb integral: closed form vs 6D quadrature ===")
    rng = np.random.default_rng(7)
    for trial in range(3):
        A = rng.normal(size=3)
        B = A + rng.normal(size=3) * 1.2
        p, q = rng.uniform(0.6, 2.0), rng.uniform(0.6, 2.0)
        cf = eng.coulomb_primitive_pair(p, A, q, B)
        ref = quad_coulomb_primitive(p, A, q, B)
        print(f"  trial {trial}: closed={cf:.12e} quad={ref:.12e} rel={cf/ref-1:+.2e}")
    # the same object as reported by the pair tensor of SGauss
    g = eng.SGauss([A, B], [p, q])
    Q = g._pair_map()
    t4 = g.pair_eri()
    print(f"  pair-tensor (00|11)={t4[Q[0,0],Q[1,1]]:.12e}  "
          f"same-centre-pair form={eng.coulomb_primitive_pair(2*p, A, 2*q, B):.12e}")

    print("=== 3. couple_L: uniform ball and Emden droplet ===")
    for R in (1.0, 2.0):
        r, w, pid, edges = eng.panel_grid(R, 24, 18, power=1.0)
        f = np.ones_like(r)
        got = eng.couple_L(r, w, pid, f, f, 0, edges_r=edges)
        exact = 2.0 * R**5 / 15.0
        print(f"  ball R={R}: couple_L={got:.15e} exact={exact:.15e} rel={got/exact-1:+.2e}")
    d = core.EmdenDroplet(beta=1.0)
    R = d.R
    for npan, ngl in ((24, 16), (40, 24)):
        r, w, pid, edges = eng.panel_grid(R, npan, ngl, power=1.0)
        f = d.rho(r)
        got = eng.couple_L(r, w, pid, f, f, 0, edges_r=edges)
        exact = 2.0 * d.coulomb_self(n=800)
        print(f"  emden ({npan},{ngl}): couple_L={got:.15e} 2D={exact:.15e} rel={got/exact-1:+.2e}")

    print("=== 4. moment quadratures for a Gaussian ===")
    a = 1.0
    nrm = (2 * a / PI) ** 0.75
    g = eng.SGauss([[0, 0, 0]], [a])
    P = np.array([[nrm**2]])
    Xe, Ie = exact_gauss(a)

    def rho_fun(rr, u, ph):
        sx = np.sqrt(np.clip(1 - u**2, 0, None))
        pts = np.stack(np.broadcast_arrays(rr * sx[:, None] * np.cos(ph)[None, :],
                                           rr * sx[:, None] * np.sin(ph)[None, :],
                                           rr * u[:, None]), axis=-1)
        return g.rho_xyz(pts.reshape(-1, 3), P).reshape(len(u), len(ph))

    for (nr, nt, np_, power) in [(160, 60, 120, 1.0), (240, 90, 180, 1.0), (200, 80, 160, 2.0)]:
        val = eng.moment_spherical(rho_fun, 6.0, n_r=nr, n_theta=nt, n_phi=np_, power=power)
        print(f"  spherical ({nr},{nt},{np_},p={power}): I={val:.14e} exact={Ie:.14e} rel={val/Ie-1:+.2e}")
    rho_xyz = lambda pts: g.rho_xyz(pts, P)
    for h in (0.25, 0.15):
        val = eng.moment_cartesian(rho_xyz, -6.0, 6.0, h)
        print(f"  cartesian h={h}: I={val:.14e} exact={Ie:.14e} rel={val/Ie-1:+.2e}")
    rho_cyl = lambda rr, z, ph: g.rho_xyz(
        np.stack([rr * np.cos(ph), rr * np.sin(ph), np.full_like(ph, z)], axis=-1), P)
    val = eng.moment_cylindrical(rho_cyl, 6.0, 6.0, n_r=140, n_z=160, n_phi=48)
    print(f"  cylindrical: I={val:.14e} exact={Ie:.14e} rel={val/Ie-1:+.2e}")

    print("=== 5. real spherical harmonic transform round trip ===")
    n_theta, n_phi = 12, 24
    Y, idx = eng.real_sh_basis(6, n_theta, n_phi)
    xg, wx = np.polynomial.legendre.leggauss(n_theta)
    rng = np.random.default_rng(3)
    c = rng.normal(size=len(idx))
    vals = c @ Y
    back = eng.real_sh_transform(vals, Y, n_theta, n_phi, wx)
    print(f"  max |c - back| = {np.max(np.abs(c - back)):.2e}")


if __name__ == "__main__":
    main()
