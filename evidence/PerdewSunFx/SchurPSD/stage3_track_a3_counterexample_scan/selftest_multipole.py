"""Validate the multipole exchange engines against the exact s-Gaussian engine."""
import math

import numpy as np

import a3core as core
import a3engines as eng

PI = math.pi


def main():
    # two normalised s Gaussians separated along z, occupations (1,1)
    a = 1.0
    nrm = (2 * a / PI) ** 0.75
    for c in (0.0, 0.8, 1.6, 3.0):
        seeds_xyz = [(lambda pts, cc=c: np.exp(-a * np.sum((pts - np.array([0, 0, cc]))**2, -1))),
                     (lambda pts, cc=c: np.exp(-a * np.sum((pts - np.array([0, 0, -cc]))**2, -1)))]
        Pseed = np.array([[nrm**2, 0.0], [0.0, nrm**2]])
        g = eng.SGauss([[0, 0, c], [0, 0, -c]], [a, a])
        X_exact = g.exchange(Pseed)
        # axisymmetric engine
        seeds_ax = [(lambda r, u, cc=c: np.exp(-a * (r**2 + cc**2 - 2 * r * u * cc))),
                    (lambda r, u, cc=c: np.exp(-a * (r**2 + cc**2 + 2 * r * u * cc)))]
        r, w, pid, edges = eng.panel_grid(6.0, 60, 16)
        X_ax = eng.axisym_exchange(seeds_ax, Pseed, r, w, pid, edges, Lmax=60, n_gl=12)
        print(f"  c={c:4.2f}  X_eri={X_exact:.14e}  X_axisym={X_ax:.14e}  rel={X_ax/X_exact-1:+.2e}")

    # general engine on the same state
    Ymat, idx = eng.real_sh_basis(8, 14, 28)
    xg, wx = np.polynomial.legendre.leggauss(14)
    c = 1.0
    seeds_xyz = [(lambda pts: np.exp(-a * np.sum((pts - np.array([0, 0, c]))**2, -1))),
                 (lambda pts: np.exp(-a * np.sum((pts - np.array([0, 0, -c]))**2, -1)))]
    g = eng.SGauss([[0, 0, c], [0, 0, -c]], [a, a])
    Pseed = np.array([[nrm**2, 0.0], [0.0, nrm**2]])
    X_exact = g.exchange(Pseed)
    r, w, pid, edges = eng.panel_grid(6.0, 40, 14)
    X_gen = eng.general_exchange(seeds_xyz, Pseed, r, w, pid, edges, Lmax=8, Ymat=Ymat,
                                 idx=idx, n_theta=14, n_phi=28, theta_w=wx)
    print(f"  general (L=8): X_eri={X_exact:.14e} X_gen={X_gen:.14e} rel={X_gen/X_exact-1:+.2e}")

    # density moment cross-check for the two-Gaussian state
    g = eng.SGauss([[0, 0, 1.0], [0, 0, -1.0]], [a, a])
    S = g.S
    Pfull = np.array([[nrm**2, 0], [0, nrm**2]])
    rho_fun = lambda rr, u, ph: g.rho_xyz(
        np.stack([rr * np.sqrt(np.clip(1 - u[:, None]**2, 0, None)) * np.cos(ph)[None, :],
                  rr * np.sqrt(np.clip(1 - u[:, None]**2, 0, None)) * np.sin(ph)[None, :],
                  rr * u[:, None] * np.ones_like(ph)[None, :]], -1).reshape(-1, 3), Pfull
    ).reshape(len(u), len(ph))
    I1 = eng.moment_spherical(rho_fun, 8.0, n_r=200, n_theta=80, n_phi=160)
    rho_cyl = lambda rr, z, ph: g.rho_xyz(
        np.stack([rr * np.cos(ph), rr * np.sin(ph), np.full_like(ph, z)], -1), Pfull)
    I2 = eng.moment_cylindrical(rho_cyl, 8.0, 8.0, n_r=140, n_z=160, n_phi=48)
    rho_xyz = lambda pts: g.rho_xyz(pts, Pfull)
    I3 = eng.moment_cartesian(rho_xyz, -6, 6, 0.12)
    print(f"  I: spherical={I1:.12e} cylindrical={I2:.12e} cartesian={I3:.12e} "
          f"spread={max(I1,I2,I3)/min(I1,I2,I3)-1:.1e}")


if __name__ == "__main__":
    main()
