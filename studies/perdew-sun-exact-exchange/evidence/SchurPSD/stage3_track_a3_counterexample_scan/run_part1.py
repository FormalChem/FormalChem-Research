"""WP-A3 Part 1: post-contact Lane--Emden overlap and non-smooth perturbations.

The Lane--Emden droplet is the N = 1 optimizer of D(rho)/I[rho] with
D(rho) = (1/2) int int rho rho/|x-y|,  I[rho] = int rho^{4/3}, attaining
C_1 = 1.091817185786...  It is compactly supported (radius R_LE), so N
translated copies at centre distance L >= 2 R_LE are exactly orthogonal and
give X/I = C_1 identically.  This script studies

  (a) post-contact overlap L < 2 R_LE for N = 2,3,4,6,8 droplets with
      Loewdin-orthonormalised orbitals and both real and complex relative
      phases;
  (b) fractional-occupation / orbital-rotation paths lambda_i(t) that add
      small weights of orthogonal p, d, f and radial-node orbitals, tracking
      the non-smooth lambda^{4/3} behaviour of X and I near lambda = 0;
  (c) whether any perturbation gives an ascent above C_1.

States are evaluated with the axisymmetric multipole engine
(a3engines.AxisymGrid / axisym_exchange); its accuracy against the exact
s-Gaussian engine is established in selftest_multipole.py.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np

import a3core as core
import a3engines as eng

OUT = Path(__file__).resolve().parent
PI = math.pi


# --------------------------------------------------------------------------
# droplet and orbital helpers
# --------------------------------------------------------------------------
class Droplet:
    def __init__(self, beta: float = core.S1):
        self.d = core.EmdenDroplet(beta=beta)
        self.R = self.d.R

    def seed(self, z):
        d = self.d
        return lambda r, u: d.sqrt_rho(np.sqrt(np.clip(r * r + z * z - 2 * r * u * z, 0.0, None)))

    def kinks(self, zs):
        R = self.R

        def f(r):
            out = []
            for z in zs:
                if r > 1e-9 and abs(z) > 1e-9:
                    out.append((r * r + z * z - R * R) / (2 * r * z))
            return out
        return f


def gaussian_yl0(l: int, alpha: float):
    """Normalised orbital r^l exp(-alpha r^2) Y_{l0}(theta)."""
    from scipy.integrate import quad
    rad = quad(lambda x: x ** (2 * l + 2) * math.exp(-2 * alpha * x * x), 0, np.inf,
               epsabs=1e-15, epsrel=1e-15, limit=200)[0]
    nrm = 1.0 / math.sqrt(rad)
    ang = math.sqrt((2 * l + 1) / (4 * PI))

    def fun(r, u):
        P = np.polynomial.legendre.Legendre.basis(l)(u)
        return nrm * (r ** l) * math.exp(-alpha * r * r) * ang * P
    return fun


def radial_node_orbital(alpha: float, c: float = 1.0):
    """Normalised (r^2 - c^2) exp(-alpha r^2) / sqrt(4 pi) (radial-node s state)."""
    from scipy.integrate import quad
    rad = quad(lambda x: (x * x - c * c) ** 2 * x ** 2 * math.exp(-2 * alpha * x * x), 0,
               np.inf, epsabs=1e-16, epsrel=1e-15, limit=300)[0]
    nrm = 1.0 / math.sqrt(rad)
    ang = 1.0 / math.sqrt(4 * PI)

    def fun(r, u):
        return nrm * (r * r - c * c) * math.exp(-alpha * r * r) * ang
    return fun


# --------------------------------------------------------------------------
# integrals and state assembly
# --------------------------------------------------------------------------
def axisym_overlap(f, g, r_nodes, w, n_gl=10, n_panels=1, kinks=None):
    tot = 0.0
    for rk, wk in zip(r_nodes, w):
        kk = [k for k in (list(kinks(rk)) if kinks is not None else []) if -1 < k < 1]
        edges = [-1.0] + sorted(kk) + [1.0]
        u, wt = eng._graded_panels(edges, sorted(kk), n_panels, n_gl)
        tot += wk * rk**2 * (wt @ (np.asarray(f(rk, u), float) * np.asarray(g(rk, u), float)))
    return 2 * PI * tot


def orthonormalise(seeds, r, w, kinks=None, n_gl=10, n_panels=1):
    n = len(seeds)
    S = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            S[i, j] = S[j, i] = axisym_overlap(seeds[i], seeds[j], r, w, n_gl, n_panels, kinks)
    evals, evecs = np.linalg.eigh(S)
    if np.min(evals) <= 1e-13:
        raise np.linalg.LinAlgError(f"seed Gram matrix singular: min eig {evals.min():.3e}")
    Sinv = (evecs / np.sqrt(evals)) @ evecs.T
    orbitals = []
    for j in range(n):
        cols = [Sinv[k, j] for k in range(n)]
        orbitals.append(lambda rr, u, cols=cols: sum(cols[k] * np.asarray(seeds[k](rr, u))
                                                     for k in range(n)))
    return orbitals, S


def density_of(orbitals, occupations):
    def rho(r, u):
        tot = np.zeros_like(np.asarray(u, dtype=float))
        for orb, lam in zip(orbitals, occupations):
            if lam == 0.0:
                continue
            v = np.asarray(orb(r, u), dtype=complex)
            tot = tot + lam * np.abs(v) ** 2
        return tot
    return rho


def evaluate_state(orbitals, occ, r, w, pid, edges, Lmax, n_gl_ang, n_panels_ang,
                   kinks, grid=None, n_tri=12):
    g = grid if grid is not None else eng.AxisymGrid(r, Lmax, kink_fun=kinks,
                                                     n_gl=n_gl_ang, n_panels=n_panels_ang)
    X = eng.axisym_exchange(orbitals, occ, g, w, pid, edges, n_tri=n_tri)
    I = eng.moment_axisym(density_of(orbitals, occ), r, w, kink_fun=kinks,
                          n_gl=n_gl_ang, n_panels=n_panels_ang)
    return X, I


# --------------------------------------------------------------------------
# (a) post-contact overlap
# --------------------------------------------------------------------------
def part1a_overlap_scan(log, Lmax=32, n_gl_ang=26):
    drop = Droplet()
    R = drop.R
    C1 = 3 * PI / drop.d.J3 ** (2 / 3)
    rows = []
    plan = {2: (2.0, 1.9, 1.7, 1.5, 1.2, 1.0, 0.7, 0.4),
            3: (2.0, 1.9, 1.7, 1.5, 1.2, 1.0, 0.7, 0.4),
            4: (2.0, 1.7, 1.5, 1.2, 1.0, 0.7, 0.4),
            6: (2.0, 1.7, 1.2, 1.0, 0.6),
            8: (2.0, 1.7, 1.2, 0.8)}
    for N in (2, 3, 4, 6, 8):
        for Lfrac in plan[N]:
            L = Lfrac * R
            zs = [(i - (N - 1) / 2) * L for i in range(N)]
            seeds = [drop.seed(z) for z in zs]
            rmax = max(abs(z) for z in zs) + R + 0.4
            splits = tuple(abs(z) - R for z in zs if abs(z) - R > 0)
            r, w, pid, edges = eng.panel_grid(rmax, 30, 12, splits=splits)
            kinks = drop.kinks(zs)
            t0 = time.monotonic()
            orbitals, S = orthonormalise(seeds, r, w, kinks, n_gl=20, n_panels=4)
            grid = eng.AxisymGrid(r, Lmax, kink_fun=kinks, n_gl=n_gl_ang, n_panels=4)
            X, I = evaluate_state(orbitals, [1.0] * N, r, w, pid, edges, Lmax,
                                  n_gl_ang, 2, kinks, grid=grid)
            ratio = X / I
            rows.append(dict(N=N, L_over_R=Lfrac, ratio=ratio, X=X, I=I,
                             dev_from_C1=ratio - C1, secs=time.monotonic() - t0))
            log(f"  overlap N={N} L/R={Lfrac:4.2f}: X/I={ratio:.12f} dev={ratio-C1:+.4e}"
                f"  ({time.monotonic()-t0:.1f}s)")
    return rows, C1


# --------------------------------------------------------------------------
# (b) complex relative phases
# --------------------------------------------------------------------------
def part1b_phases(log, Lmax=32, n_gl_ang=26):
    drop = Droplet()
    R = drop.R
    C1 = 3 * PI / drop.d.J3 ** (2 / 3)
    rows = []
    cases = [
        (2, 1.2, [(0.0, 0.0), (0.0, PI / 4), (0.0, PI / 2), (0.0, 3 * PI / 4), (0.0, PI)]),
        (3, 1.0, [(0.0, 0.0, 0.0), (0.0, 2 * PI / 3, 4 * PI / 3), (0.0, PI / 2, PI)]),
        (4, 1.0, [(0.0, 0.0, 0.0, 0.0), (0.0, PI / 2, PI, 3 * PI / 2)]),
        (6, 0.8, [(0.0,) * 6, tuple(2 * PI * j / 6 for j in range(6))]),
    ]
    for N, Lfrac, phase_sets in cases:
        L = Lfrac * R
        zs = [(i - (N - 1) / 2) * L for i in range(N)]
        seeds = [drop.seed(z) for z in zs]
        rmax = max(abs(z) for z in zs) + R + 0.4
        splits = tuple(abs(z) - R for z in zs if abs(z) - R > 0)
        r, w, pid, edges = eng.panel_grid(rmax, 30, 12, splits=splits)
        kinks = drop.kinks(zs)
        base, S = orthonormalise(seeds, r, w, kinks, n_gl=20, n_panels=4)
        grid = eng.AxisymGrid(r, Lmax, kink_fun=kinks, n_gl=n_gl_ang, n_panels=4)
        for ph in phase_sets:
            orbitals = [lambda rr, u, o=base[j], p=ph[j]: (math.cos(p) + 1j * math.sin(p))
                        * np.asarray(o(rr, u), float) for j in range(N)]
            X, I = evaluate_state(orbitals, [1.0] * N, r, w, pid, edges, Lmax,
                                  n_gl_ang, 2, kinks, grid=grid)
            ratio = X / I
            rows.append(dict(N=N, L_over_R=Lfrac, phases=list(ph), ratio=ratio,
                             dev_from_C1=ratio - C1))
            log(f"  phases N={N} L/R={Lfrac} theta={np.round(ph, 4).tolist()}: "
                f"X/I={ratio:.12f} dev={ratio-C1:+.4e}")
    return rows, C1


# --------------------------------------------------------------------------
# (c) fractional occupations / orbital rotation
# --------------------------------------------------------------------------
def part1c_fractional(log, Lmax=32, n_gl_ang=26):
    drop = Droplet()
    R = drop.R
    C1 = 3 * PI / drop.d.J3 ** (2 / 3)
    rows = []
    extras = {
        "p_z": gaussian_yl0(1, 2.0),
        "d_z2": gaussian_yl0(2, 2.5),
        "f_z3": gaussian_yl0(3, 3.0),
        "s_node": radial_node_orbital(1.5, c=1.0),
        "s_wide": gaussian_yl0(0, 0.35),
    }
    for base_name, base_zs in (("one_droplet", [0.0]),
                               ("two_droplets", [-0.5 * R, 0.5 * R]),
                               ("two_droplets_sep", [-1.05 * R, 1.05 * R])):
        seeds = [drop.seed(z) for z in base_zs]
        rmax = max(abs(z) for z in base_zs) + R + 8.0
        splits = tuple(abs(z) - R for z in base_zs if abs(z) - R > 0) + (R,)
        r, w, pid, edges = eng.panel_grid(rmax, 48, 12, splits=splits)
        kinks = drop.kinks(base_zs)
        base, S = orthonormalise(seeds, r, w, kinks, n_gl=20, n_panels=4)
        grid = eng.AxisymGrid(r, Lmax, kink_fun=kinks, n_gl=n_gl_ang, n_panels=4)
        occ0 = [1.0] * len(base)
        X0, I0 = evaluate_state(base, occ0, r, w, pid, edges, Lmax, n_gl_ang, 2,
                                kinks, grid=grid)
        log(f"  base {base_name}: X/I={X0/I0:.12f} dev={X0/I0-C1:+.4e}")
        for name, extra in extras.items():
            # project the extra orbital on the orthonormal base and renormalise
            coef = [axisym_overlap(b, extra, r, w, 20, 4, kinks) for b in base]

            def extra_orth(rr, u, coef=coef, base=base, extra=extra):
                v = np.asarray(extra(rr, u), dtype=float)
                for c, b in zip(coef, base):
                    v = v - c * np.asarray(b(rr, u), dtype=float)
                return v
            nrm2 = axisym_overlap(extra_orth, extra_orth, r, w, 20, 4, kinks)
            scale = 1.0 / math.sqrt(nrm2)
            orbitals = list(base) + [lambda rr, u, e=extra_orth, s=scale: s * e(rr, u)]
            for lam in (1e-3, 3e-3, 1e-2, 3e-2, 0.1, 0.2, 0.4, 0.7, 1.0):
                occ = occ0 + [lam]
                X, I = evaluate_state(orbitals, occ, r, w, pid, edges, Lmax,
                                      n_gl_ang, 2, kinks, grid=grid)
                ratio = X / I
                rows.append(dict(base=base_name, extra=name, lam=lam, ratio=ratio,
                                 dev_from_C1=ratio - C1, X=X, I=I,
                                 dev_X=X - X0, dev_I=I - I0))
                log(f"  frac {base_name}+{name} lam={lam:8.3e}: X/I={ratio:.12f} "
                    f"dev={ratio-C1:+.4e}")
    return rows, C1


def main():
    t0 = time.monotonic()
    lines = []

    def log(msg):
        print(msg, flush=True)
        lines.append(msg)

    log("=== WP-A3 Part 1: post-contact Lane--Emden overlap ===")
    drop = Droplet()
    C1 = 3 * PI / drop.d.J3 ** (2 / 3)
    D1 = drop.d.coulomb_self()
    I1 = drop.d.density_moment()
    log(f"droplet R_LE={drop.R:.15f} mass={drop.d.mass():.15f} D={D1:.15f} I={I1:.15f} "
        f"D/I={D1/I1:.15f} C_1(3pi/J3^(2/3))={C1:.15f}")

    rows_a, C1 = part1a_overlap_scan(log)
    rows_b, _ = part1b_phases(log)
    rows_c, _ = part1c_fractional(log)

    best = max(rows_a + rows_b, key=lambda x: x["ratio"])
    best_frac = max(rows_c, key=lambda x: x["ratio"])
    summary = dict(
        part="1", C1=C1, C_PS=core.C_PS, C_Dirac=core.C_DIRAC,
        droplet=dict(R=drop.R, mass=drop.d.mass(), D=D1, I=I1),
        overlap=rows_a, phases=rows_b, fractional=rows_c,
        max_overlap=best, max_fractional=best_frac,
        max_ratio_all=max(best["ratio"], best_frac["ratio"]),
        exceeds_C1=bool(max(best["ratio"], best_frac["ratio"]) > C1),
        exceeds_CPS=bool(core.exceeds_ps(max(best["ratio"], best_frac["ratio"]))),
        seconds=time.monotonic() - t0,
    )
    (OUT / "part1_results.json").write_text(json.dumps(summary, indent=2, default=float) + "\n")
    (OUT / "part1_log.txt").write_text("\n".join(lines) + "\n")
    print(f"\nmax ratio (overlap+phases) = {best['ratio']:.12f} "
          f"(N={best.get('N')}, L/R={best.get('L_over_R')})")
    print(f"max ratio (fractional)     = {best_frac['ratio']:.12f} "
          f"({best_frac['base']}+{best_frac['extra']}, lam={best_frac['lam']})")
    print(f"C_1 = {C1:.12f}   C_PS = {core.C_PS:.12f}")
    print(f"elapsed {time.monotonic()-t0:.1f} s")


if __name__ == "__main__":
    main()
