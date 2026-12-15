"""WP-A3 Part 2: large-N variational scan for the Perdew--Sun threshold.

States: finite-rank Gaussian 1-RDMs

    gamma = sum_i lambda_i |phi_i><phi_i|,   0 <= lambda_i <= 1,

built from s-type (and, for the single-centre angular tests, l = 0,1,2,3)
Gaussian primitives on the geometries required by STAGE3_PLAN.md Sec 3.3:
single-centre shells, toroidal rings (N = 5,6,8,10,12), regular polyhedra
(tetrahedron N = 4, octahedron N = 6, cube N = 8, icosahedron N = 12),
core+shell (N = 5,8,10,16), prolate/oblate cylinders, and fractional
occupations.

X is evaluated with the closed-form (ss|ss) Coulomb integrals
(a3engines.SGauss), which is exact to machine precision for the basis
(validated in selftest_engines.py tests 1-2).  I[rho] = int rho^{4/3} is
evaluated on a spherical grid; the verification gate re-evaluates the best
candidate at each N with an independent quadrature and an independent
exchange route.
"""
from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path

import numpy as np

import a3core as core
import a3engines as eng

OUT = Path(__file__).resolve().parent
PI = math.pi

# geometric exponent sets (multi-Gaussian radial contractions)
ALPHAS = (0.12, 0.20, 0.33, 0.55, 0.90, 1.50, 2.50, 4.20, 7.00)


# --------------------------------------------------------------------------
# geometries
# --------------------------------------------------------------------------
def ring(n, radius, phase=0.0):
    return [(radius * math.cos(2 * PI * i / n + phase),
             radius * math.sin(2 * PI * i / n + phase), 0.0) for i in range(n)]


def polyhedron(kind, scale):
    if kind == "tetra":
        v = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    elif kind == "octa":
        v = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    elif kind == "cube":
        v = list(itertools.product([-1, 1], repeat=3))
    elif kind == "icosa":
        phi = (1 + math.sqrt(5)) / 2
        v = [(0, 1, phi), (0, -1, phi), (0, 1, -phi), (0, -1, -phi),
             (1, phi, 0), (-1, phi, 0), (1, -phi, 0), (-1, -phi, 0),
             (phi, 0, 1), (-phi, 0, 1), (phi, 0, -1), (-phi, 0, -1)]
    else:
        raise ValueError(kind)
    v = np.array(v, dtype=float)
    return [tuple(x) for x in scale * v]


def core_shell(n, scale, ratio=0.6):
    """one centre plus (n-1) sites on a sphere of radius scale*ratio."""
    pts = [(0.0, 0.0, 0.0)]
    if n > 1:
        m = n - 1
        # Fibonacci sphere
        ga = PI * (3 - math.sqrt(5))
        for i in range(m):
            z = 1 - 2 * (i + 0.5) / m
            r = math.sqrt(max(0.0, 1 - z * z))
            pts.append((scale * ratio * r * math.cos(ga * i),
                        scale * ratio * r * math.sin(ga * i), scale * ratio * z))
    return pts


def cylinder(n, radius, height, nz=2):
    pts = []
    per_layer = max(1, n // nz)
    k = 0
    for layer in range(nz):
        z = -height / 2 + height * layer / max(1, nz - 1) if nz > 1 else 0.0
        for i in range(per_layer):
            if k >= n:
                break
            pts.append((radius * math.cos(2 * PI * i / per_layer),
                        radius * math.sin(2 * PI * i / per_layer), z))
            k += 1
    while len(pts) < n:
        pts.append((0.0, 0.0, 0.0))
    return pts[:n]


def chain(n, spacing):
    return [(0.0, 0.0, (i - (n - 1) / 2) * spacing) for i in range(n)]


# --------------------------------------------------------------------------
# state evaluation
# --------------------------------------------------------------------------
class State:
    def __init__(self, centres, alphas, occupations=None, phases=None):
        self.centres = np.asarray(centres, dtype=float)
        self.alphas = np.asarray(alphas, dtype=float)
        if len(self.centres) == 1 and len(self.alphas) > 1:
            self.centres = np.repeat(self.centres, len(self.alphas), axis=0)
        self.g = eng.SGauss(self.centres, self.alphas)
        n = self.g.n
        S = self.g.S
        evals, evecs = np.linalg.eigh(S)
        if evals.min() <= 1e-12:
            raise np.linalg.LinAlgError("singular Gram matrix")
        self.Sinv = (evecs / np.sqrt(evals)) @ evecs.T
        self.orb_coeff = self.Sinv                      # primitives x orbitals (Löwdin)
        self.occ = np.ones(n) if occupations is None else np.asarray(occupations, float)
        self.phases = np.zeros(n) if phases is None else np.asarray(phases, float)

    def density_matrix(self):
        """1-RDM in the primitive basis: P = S^{-1/2} D_theta Lambda D_theta^T S^{-1/2}."""
        ph = np.exp(1j * self.phases)
        U = self.orb_coeff * ph[None, :]
        return U @ np.diag(self.occ) @ U.conj().T

    def exchange(self):
        return self.g.exchange(self.density_matrix())

    def orbital_values(self, pts):
        """Values of the orthonormal orbitals at Cartesian points."""
        prim = np.exp(-self.alphas[None, :] *
                      np.sum((pts[:, None, :] - self.centres[None, :, :]) ** 2, axis=-1))
        return prim @ self.orb_coeff

    def moment(self, r_max=None, n_r=170, n_theta=80, n_phi=160, order=(56, 14, 24)):
        """int rho^{4/3} with a per-centre partition rule (smooth Voronoi weights).

        A single-origin spherical rule cannot resolve several compact blobs
        spread over a large box; each centre therefore carries its own
        rational-map radial grid and the centres are combined with the smooth
        partition weight (min-dist/dist)^8, normalised per point.
        """
        nr, nt, npp = order
        xr, wr = np.polynomial.legendre.leggauss(nr)
        xr = (1 + xr) / (1 - xr)
        wr = wr * (1 + xr) ** 2 / 2
        xt, wt = np.polynomial.legendre.leggauss(nt)
        phi = 2 * PI * (np.arange(npp) + 0.31) / npp
        ring = np.sqrt(1 - xt * xt)
        sphere = np.stack(np.broadcast_arrays(ring[:, None] * np.cos(phi),
                                             ring[:, None] * np.sin(phi),
                                             xt[:, None]), -1)
        offsets = (xr[:, None, None, None] * sphere).reshape(-1, 3)
        weight = (wr[:, None, None] * xr[:, None, None] ** 2 * wt[None, :, None]
                  * np.ones(npp) * 2 * PI / npp).ravel()
        sites = self.centres
        total = 0.0
        for i, c in enumerate(sites):
            pts = c + offsets
            dist = np.linalg.norm(pts[:, None, :] - sites[None, :, :], axis=-1)
            scaled = (dist.min(axis=1)[:, None] / np.maximum(dist, 1e-300)) ** 8
            wts = weight * scaled[:, i] / scaled.sum(axis=1)
            V = self.orbital_values(pts)
            rho = np.sum(self.occ[None, :] * np.abs(V) ** 2, axis=1)
            total += float(wts @ np.clip(rho, 0.0, None) ** (4.0 / 3.0))
        return total

    def ratio(self, **kw):
        X = self.exchange()
        I = self.moment(**kw)
        return X / I, X, I

    def checks(self):
        """Occupation bounds from the generalized spectrum of (S P S, S).

        The primitive-basis matrix P is not orthonormal-normalised, so its
        occupations are the eigenvalues of the generalized problem
        S P S x = lambda S x, i.e. of S^(1/2) P S^(1/2); tr(P S) = tr(gamma).
        """
        S = self.g.S
        P = self.density_matrix()
        herm = float(np.max(np.abs(P - P.conj().T)))
        evS, vecS = np.linalg.eigh(S)
        Sh = (vecS * np.sqrt(evS)) @ vecS.T
        M = Sh @ P @ Sh
        ev = np.linalg.eigvalsh(0.5 * (M + M.conj().T))
        orth = float(np.max(np.abs(self.orb_coeff.T @ S @ self.orb_coeff - np.eye(len(self.occ)))))
        return dict(hermiticity=herm, min_eig=float(ev.min()), max_eig=float(ev.max()),
                    trace_P=float(np.real(np.trace(P))), trace_PS=float(np.real(np.trace(P @ S))),
                    orthonormality=orth)


# --------------------------------------------------------------------------
# scan
# --------------------------------------------------------------------------
def scan(log, quick=False):
    rows = []
    t0 = time.monotonic()

    def add(N_target, family, params, centres, alphas, occ=None, phases=None, n_sites=None):
        try:
            st = State(centres, alphas, occ, phases)
            r, X, I = st.ratio()
            chk = st.checks()
            N_phys = float(chk["trace_PS"])
            is_int = abs(N_phys - round(N_phys)) < 1e-6
            N_int = int(round(N_phys)) if is_int else None
            sites_count = int(n_sites) if n_sites is not None else int(len(centres))
            rows.append(dict(N=N_int, N_phys=N_phys, N_target=int(N_target),
                             n_sites=sites_count, n_orbitals=int(len(st.occ)),
                             is_integer_N=bool(is_int),
                             family=family, params=params, ratio=r, X=X, I=I,
                             n_basis=int(st.g.n), checks=chk))
            n_lbl = f"{N_int:2d}" if N_int is not None else f"{N_phys:5.2f}"
            log(f"  N_phys={n_lbl} (target={N_target:2d}) {family:22s} {params}: X/I={r:.10f}  "
                f"(C1 {core.C_1_PLAN:.6f}, margin {core.ratio_margin(r):+.4e})")
        except Exception as exc:  # singular basis etc.
            log(f"  target={N_target:2d} {family:22s} {params}: skipped ({exc})")

    def run_N(N):
        # --- single centre, multi-Gaussian radial shells -------------------
        if N == 1:
            for a in ALPHAS:
                add(N, "single_centre_1g", f"a={a}", [(0, 0, 0)], [a], n_sites=1)
        # N s-Gaussians at the origin (only when ALPHAS has at least N exponents so N_phys == N)
        if N <= len(ALPHAS):
            sub = ALPHAS[:N]
            add(N, "single_centre_Ng", f"{len(sub)} alphas", [(0, 0, 0)] * len(sub), list(sub), n_sites=1)
        # --- rings --------------------------------------------------------
        for rad in ((0.6, 1.0, 1.6, 2.4) if not quick else (1.0, 1.8)):
            add(N, "ring", f"R={rad}", ring(N, rad), [1.0 / rad**2] * N, n_sites=N)
        for rad in ((1.0, 1.6) if not quick else (1.2,)):
            add(N, "ring_vortex", f"R={rad}", ring(N, rad), [1.0 / rad**2] * N,
                phases=[2 * PI * i / N for i in range(N)], n_sites=N)
        # --- polyhedra ----------------------------------------------------
        kind = {4: "tetra", 6: "octa", 8: "cube", 12: "icosa"}.get(N)
        if kind:
            for s in ((0.7, 1.0, 1.5) if not quick else (1.0,)):
                add(N, f"poly_{kind}", f"s={s}", polyhedron(kind, s), [1.0] * N, n_sites=N)
        # --- core + shell --------------------------------------------------
        for s in ((0.8, 1.2) if not quick else (1.0,)):
            add(N, "core_shell", f"s={s}", core_shell(N, s), [1.0] * N, n_sites=N)
        # --- cylinders (prolate / oblate) ---------------------------------
        for rad, hgt in (((0.8, 1.6), (0.6, 2.4)) if not quick else ((1.0, 1.4),)):
            add(N, "cylinder", f"R={rad},H={hgt}", cylinder(N, rad, hgt), [1.0] * N, n_sites=N)
        # --- chain ---------------------------------------------------------
        for sp in ((0.7, 1.1, 1.8) if not quick else (1.0,)):
            add(N, "chain", f"d={sp}", chain(N, sp), [1.0] * N, n_sites=N)
        # --- fractional occupations on a ring (N_phys = N - 1 + lam, non-integer) --
        rad = 1.2
        base = ring(N, rad)
        occ = [1.0] * N
        if N >= 2:
            occ2 = list(occ)
            occ2[-1] = 0.5
            add(N, "ring_frac", f"sites={N}, R={rad}, last lam=0.5", base, [1.0 / rad**2] * N,
                occ=occ2, n_sites=N)
            occ3 = [1.0] * (N - 1) + [0.25]
            add(N, "ring_frac", f"sites={N}, R={rad}, last lam=0.25", base, [1.0 / rad**2] * N,
                occ=occ3, n_sites=N)
        # --- mixed exponents on a ring (2*N occupied orbitals => N_phys = 2*N) ----
        if N <= 8:
            cs, al = [], []
            for i, c in enumerate(ring(N, 1.2)):
                for a in (0.45, 1.6):
                    cs.append(c)
                    al.append(a)
            add(2 * N, "ring_2exp", f"sites={N}, R=1.2, 2 exps", cs, al,
                occ=[1.0] * (2 * N), n_sites=N)

    for N in (2, 3, 4, 5, 6, 8, 10, 12, 16):
        run_N(N)
    log(f"  scan finished in {time.monotonic()-t0:.1f} s")
    return rows


def local_refine(log, rows, n_start=40):
    """Local refinement of the best few integer-N configurations (scale + exponent)."""
    best = sorted([r for r in rows if r.get("N") is not None], key=lambda r: -r["ratio"])[:6]
    out = []
    for b in best:
        N = b["N"]
        fam = b["family"]
        if fam not in ("ring", "poly_tetra", "poly_octa", "poly_cube", "poly_icosa",
                       "core_shell", "chain", "cylinder"):
            continue
        for scale in np.linspace(0.6, 2.0, 15):
            s_best = b["ratio"]
            got = None
            for a_mul in (0.6, 0.85, 1.0, 1.2, 1.5, 2.0):
                alpha = a_mul / scale**2
                if fam == "ring":
                    centres = ring(N, scale)
                elif fam.startswith("poly_"):
                    kind = fam.split("_", 1)[1]
                    centres = polyhedron(kind, scale)
                elif fam == "core_shell":
                    centres = core_shell(N, scale)
                elif fam == "chain":
                    centres = chain(N, scale)
                elif fam == "cylinder":
                    centres = cylinder(N, scale, 2.0 * scale)
                else:
                    continue
                st = State(centres, [alpha] * N)
                r, X, I = st.ratio()
                if r > s_best:
                    s_best = r
                    chk = st.checks()
                    N_phys = float(chk["trace_PS"])
                    got = dict(N=int(N), N_phys=N_phys, N_target=int(N),
                               n_sites=int(N), n_orbitals=int(len(st.occ)),
                               is_integer_N=bool(abs(N_phys - N) < 1e-6),
                               family=fam + "_refined", params=f"scale={scale:.2f},a={alpha:.3f}",
                               ratio=r, X=X, I=I, n_basis=int(st.g.n), checks=chk)
            if got:
                out.append(got)
                log(f"  refine N={N} {got['params']}: X/I={got['ratio']:.10f}")
    return out


def main():
    t0 = time.monotonic()
    lines = []

    def log(msg):
        print(msg, flush=True)
        lines.append(msg)

    log("=== WP-A3 Part 2 (standalone helper): N-scan, N in {2,3,4,5,6,8,10,12,16} ===")
    log(f"C_1 = {core.C_1_PLAN:.15f}   C_PS = {core.C_PS:.15f}   C_Dirac = {core.C_DIRAC:.15f}")
    rows = scan(log)
    refined = local_refine(log, rows)
    allrows = rows + refined
    best_by_N = {}
    for r in allrows:
        if r.get("N") is None:
            continue
        if r["N"] not in best_by_N or r["ratio"] > best_by_N[r["N"]]["ratio"]:
            best_by_N[r["N"]] = r
    frac_rows = [r for r in allrows if not r.get("is_integer_N", True)]
    best_frac = max(frac_rows, key=lambda r: r["ratio"]) if frac_rows else None
    best_overall = max(allrows, key=lambda r: r["ratio"])
    log("--- best per integer N ---")
    for N in sorted(best_by_N):
        b = best_by_N[N]
        log(f"  N={N:2d}: X/I={b['ratio']:.12f} ({b['family']}, {b['params']}) "
            f"margin to C1 {b['ratio']-core.C_1_PLAN:+.4e}")
    summary = dict(part="2_standalone", C_PS=core.C_PS, C_1=core.C_1_PLAN,
                   particle_count_convention=(
                       "N_phys = tr(P S) is the physical particle number; N is int(round(N_phys)) "
                       "for integer-trace states and null for fractional-trace states (ring_frac); "
                       "n_sites and n_basis record geometry/basis sizes separately."),
                   rows=allrows,
                   best_by_N={str(k): v for k, v in sorted(best_by_N.items())},
                   best_fractional=best_frac,
                   best_overall=best_overall,
                   max_ratio=best_overall["ratio"],
                   exceeds_C1=bool(best_overall["ratio"] > core.C_1_PLAN),
                   exceeds_CPS=bool(core.exceeds_ps(best_overall["ratio"])),
                   seconds=time.monotonic() - t0)
    # Write to standalone filenames so run_part2_final.py's production part2_results.json is never overwritten.
    (OUT / "part2_standalone_results.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")
    (OUT / "part2_standalone_log.txt").write_text("\n".join(lines) + "\n")
    print(f"\nmax X/I = {best_overall['ratio']:.12f} at N_phys={best_overall['N_phys']:.6f} "
          f"({best_overall['family']}, {best_overall['params']})")
    print(f"elapsed {time.monotonic()-t0:.1f} s")


if __name__ == "__main__":
    main()
