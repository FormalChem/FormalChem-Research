"""State construction and physical checks for the WP-4B-3 counterexample scan.

A ``State`` bundles a Cartesian-Gaussian basis with a Hermitian 1-RDM ``P`` in
the primitive basis (``gamma(x,y) = sum_pq P_pq g_p(x) g_q(y)``) that satisfies
the fermionic constraint ``0 <= gamma <= 1``.  States are built from orbital
coefficients and occupations, Loewdin-orthonormalised where needed, and every
state records the parameters that rebuild it exactly (used by the gate).

Two families of occupation structure:
  * projections ``gamma^2 = gamma``  (integer occupations 0/1), and
  * general contractions ``0 <= n_i <= 1``.

The exchange uses the validated analytic ERI (``b3core.CGBasis.exchange``); the
denominator uses the Becke multi-centre partition (``b3core.beck_moment``).
"""
from __future__ import annotations

import math

import numpy as np

import b3core as core


def lowdin(S):
    ev, U = np.linalg.eigh(S)
    if ev.min() <= 1e-12:
        raise np.linalg.LinAlgError(f"near-singular overlap (min eig {ev.min():.3e})")
    return (U / np.sqrt(ev)) @ U.T, ev


class State:
    """A finite-rank Gaussian 1-RDM with ``0 <= gamma <= 1`` and ``tr(gamma) = N``.

    Parameters
    ----------
    centres, exponents, powers : primitive Cartesian Gaussian data.
    orb_coeff : (n_prim, n_orb) complex orbital coefficients in the primitive
        basis, OR None to use the Loewdin-orthonormalised primitives directly.
    occ : (n_orb,) occupations in [0, 1].
    orthonormal : if True, assert the orbitals are S-orthonormal.
    """

    def __init__(self, centres, exponents, powers, orb_coeff=None, occ=None,
                 label="", params=None, geometry=None):
        self.basis = core.CGBasis(centres, exponents, powers)
        self.S = self.basis.S
        n = self.basis.n
        self.n_prim = n
        if orb_coeff is None:
            Sinv, _ = lowdin(self.S)
            orb_coeff = Sinv
            if occ is None:
                occ = np.ones(n)
        self.orb_coeff = np.asarray(orb_coeff, dtype=complex)
        self.occ = np.ones(self.orb_coeff.shape[1]) if occ is None else np.asarray(occ, dtype=float)
        self.label = label
        self.params = params or label
        self.geometry = geometry
        self._P = None

    # ---- 1-RDM ----------------------------------------------------------
    def P(self):
        if self._P is None:
            U = self.orb_coeff
            self._P = U @ np.diag(self.occ.astype(complex)) @ U.conj().T
        return self._P

    def exchange(self):
        return self.basis.exchange(self.P())

    # ---- physical checks (generalized spectrum of (S P S, S)) -----------
    def checks(self):
        S = self.S
        P = self.P()
        herm = float(np.max(np.abs(P - P.conj().T)))
        evS, vecS = np.linalg.eigh(S)
        if evS.min() <= 0:
            raise np.linalg.LinAlgError("overlap not positive definite")
        Sh = (vecS * np.sqrt(evS)) @ vecS.conj().T
        M = Sh @ P @ Sh
        ev = np.linalg.eigvalsh(0.5 * (M + M.conj().T))
        k = self.orb_coeff.shape[1]
        orth = float(np.max(np.abs(self.orb_coeff.conj().T @ S @ self.orb_coeff - np.eye(k))))
        return dict(hermiticity=herm, min_occ=float(ev.min()), max_occ=float(ev.max()),
                    trace_PS=float(np.real(np.trace(P @ S))),
                    min_overlap_eig=float(evS.min()),
                    orthonormality=orth)

    # ---- basis-matrix ring product (DIAGNOSTIC only, NOT gauge invariant) ---
    # Depends on the primitive labelling; superseded by max_realspace_ring for
    # classifying genuine (broken-time-reversal) complexity.  Kept for reference.
    def ring_invariant(self, triple):
        P = self.P()
        i, j, k = triple
        prod = P[i, j] * P[j, k] * P[k, i]
        den = abs(prod)
        if den < 1e-300:
            return 0.0, complex(prod)
        return float(abs(prod.imag) / den), complex(prod)

    def max_ring_invariant(self, max_triples=200):
        """Largest normalised ring invariant over a sample of primitive triples."""
        P = self.P()
        n = self.n_prim
        best = 0.0
        best_triple = None
        best_prod = 0j
        # magnitude-ordered off-diagonal entries to find the strongest ring
        mags = np.abs(P).copy()
        np.fill_diagonal(mags, 0.0)
        order = np.argsort(mags.ravel())[::-1]
        seen = 0
        tried = set()
        for flat in order:
            a, b = divmod(int(flat), n)
            if a == b:
                continue
            for c in range(n):
                if c == a or c == b:
                    continue
                tr = tuple(sorted((a, b, c)))
                if tr in tried:
                    continue
                tried.add(tr)
                val, prod = self.ring_invariant((a, b, c))
                if val > best:
                    best, best_triple, best_prod = val, (a, b, c), prod
                seen += 1
                if seen >= max_triples:
                    return best, best_triple, best_prod
        return best, best_triple, best_prod

    # ---- gauge-invariant REAL-SPACE ring (Bargmann) invariant ----------
    def max_realspace_ring(self, pts=None):
        """Largest normalised REAL-SPACE ring invariant over probe triples.

        Uses the reconstructed real-space 1-RDM kernel
        ``gamma(x,y) = sum_i phi_i(x) n_i phi_i(y)^* = sum_pq P_pq g_p(x) g_q(y)``
        (``g_p`` real Cartesian Gaussians), and searches spatial triples
        ``(x, y, z)`` for the maximum of
        ``|Im(gamma(x,y) gamma(y,z) gamma(z,x))| / |gamma(x,y) gamma(y,z) gamma(z,x)|``.
        This is a genuinely gauge-invariant physical quantity, unlike the
        basis-matrix product ``P_ij P_jk P_ki`` (which depends on the primitive
        labelling).  Returns ``(value, (x, y, z), ring_product)``.
        """
        pts = ring_probe_points(self.basis) if pts is None else np.asarray(pts, dtype=float)
        return realspace_ring(self.basis, self.orb_coeff, self.occ, pts)

    # ---- parameters that rebuild this state exactly ---------------------
    def record(self):
        return dict(
            label=self.label,
            params=self.params,
            geometry=self.geometry,
            centres=self.basis.A.tolist(),
            exponents=self.basis.a.tolist(),
            powers=self.basis.pw.tolist(),
            orb_coeff_re=self.orb_coeff.real.tolist(),
            orb_coeff_im=self.orb_coeff.imag.tolist(),
            occ=self.occ.tolist(),
        )

    @staticmethod
    def from_record(rec):
        oc = np.asarray(rec["orb_coeff_re"], dtype=float) + 1j * np.asarray(rec["orb_coeff_im"], dtype=float)
        return State(rec["centres"], rec["exponents"], rec["powers"],
                     orb_coeff=oc, occ=np.asarray(rec["occ"], dtype=float),
                     label=rec.get("label", ""), params=rec.get("params", ""),
                     geometry=rec.get("geometry"))


# ---------------------------------------------------------------------------
# real-space ring (Bargmann) invariant on actual states
# ---------------------------------------------------------------------------
# Fixed unit probe directions.  For a single-centre state the real exponential
# factors in gamma(x,y) gamma(y,z) gamma(z,x) are positive and cancel in the
# normalised invariant, so these unit points probe the orbital phase pattern
# directly and the invariant is scale-independent (e.g. the vortex shell gives
# exactly 0.6 at (1,0,0),(0,1,0),(1,1,0) for every exponent).
_UNIT_PROBES = np.array([
    (1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0),
    (1.0, 1.0, 0.0), (1.0, 0.0, 1.0), (0.0, 1.0, 1.0),
    (-1.0, 0.0, 0.0), (0.0, -1.0, 0.0), (0.0, 0.0, -1.0),
    (1.0, -1.0, 0.0), (1.0, 1.0, 1.0), (0.5, 0.5, 0.5),
], dtype=float)


def _unique_sites(A):
    uniq = []
    for row in np.atleast_2d(np.asarray(A, dtype=float)):
        if not any(np.allclose(row, u) for u in uniq):
            uniq.append(row)
    return np.array(uniq)


def ring_probe_points(basis, cap: int = 22):
    """Spatial probe points for the real-space ring search.

    Includes the origin, the unique basis centres, the fixed unit probe
    directions, and (for multi-centre states) half-step points off each centre.
    Capped to ``cap`` points to keep the triple search cheap.
    """
    uniq = _unique_sites(basis.A)
    pts = [np.zeros(3)]
    pts += [u for u in uniq]
    pts += [e for e in _UNIT_PROBES]
    if uniq.shape[0] > 1:
        for u in uniq:
            for e in _UNIT_PROBES[:6]:
                pts.append(u + 0.5 * e)
    out = []
    for p in pts:
        if not any(np.allclose(p, o) for o in out):
            out.append(p)
        if len(out) >= cap:
            break
    return np.array(out)


_RING_MAG_FLOOR = 1e-9


def realspace_ring(basis, orb_coeff, occ, pts):
    """Max normalised real-space ring invariant over distinct spatial triples.

    The kernel is built in the well-conditioned orbital form
    ``gamma(x,y) = sum_i occ_i phi_i(x) phi_i(y)^*`` with ``phi_i = sum_p C_pi g_p``
    (``g_p`` real).  This avoids the catastrophic cancellation of the
    ``sum_pq P_pq g_p g_q`` double sum near orbital nodes, where a rank-1 (real-
    ring) state would otherwise show a spurious imaginary part.  Triples whose
    smallest ``|gamma|`` factor is below ``_RING_MAG_FLOOR`` times the largest
    off-diagonal ``|gamma|`` are rejected (the invariant there is pure roundoff).

    Returns ``(value, (x, y, z), ring_product)`` for the maximising triple.
    """
    pts = np.atleast_2d(np.asarray(pts, dtype=float))
    m = pts.shape[0]
    G = basis.values(pts)                                    # (m, n) real
    V = G @ np.asarray(orb_coeff, dtype=complex)             # (m, nocc) orbitals
    Gam = (V * np.asarray(occ, dtype=float)) @ V.conj().T    # (m, m) kernel
    aGam = np.abs(Gam)
    idx = np.arange(m)
    off = aGam[~np.eye(m, dtype=bool)]
    floor = _RING_MAG_FLOOR * (float(off.max()) if off.size else 0.0)
    R = np.einsum("ij,jk,ki->ijk", Gam, Gam, Gam)            # ring product per triple
    aR = np.abs(R)
    with np.errstate(divide="ignore", invalid="ignore"):
        inv = np.where(aR > 1e-300, np.abs(R.imag) / np.where(aR > 1e-300, aR, 1.0), 0.0)
    # minimum |gamma| factor of each triple (|g_ij|, |g_jk|, |g_ki|), to reject
    # near-node roundoff triples.  Indexing [i,j,k]:
    #   aGam[:, :, None]   -> |gamma_ij|
    #   aGam[None, :, :]   -> |gamma_jk|
    #   aGam.T[:, None, :] -> |gamma_ki|  (aGam.T[i, k] = aGam[k, i])
    gmin = np.minimum(np.minimum(aGam[:, :, None], aGam[None, :, :]), aGam.T[:, None, :])
    trustworthy = gmin > floor
    distinct = ((idx[:, None, None] != idx[None, :, None])
                & (idx[None, :, None] != idx[None, None, :])
                & (idx[:, None, None] != idx[None, None, :]))
    inv = np.where(distinct & trustworthy, inv, -1.0)
    flat = int(np.argmax(inv))
    i, j, k = np.unravel_index(flat, (m, m, m))
    if inv[i, j, k] < 0:
        return 0.0, None, 0j
    return float(inv[i, j, k]), (pts[i], pts[j], pts[k]), complex(R[i, j, k])


# ---------------------------------------------------------------------------
# geometry helpers
# ---------------------------------------------------------------------------
def ring_sites(n, radius, z=0.0):
    return [(radius * math.cos(2 * math.pi * i / n),
             radius * math.sin(2 * math.pi * i / n), z) for i in range(n)]


def polyhedron(kind, scale):
    if kind == "tetra":
        v = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    elif kind == "octa":
        v = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    elif kind == "cube":
        v = [(sx, sy, sz) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)]
    elif kind == "icosa":
        phi = (1 + math.sqrt(5)) / 2
        v = [(0, 1, phi), (0, -1, phi), (0, 1, -phi), (0, -1, -phi),
             (1, phi, 0), (-1, phi, 0), (1, -phi, 0), (-1, -phi, 0),
             (phi, 0, 1), (-phi, 0, 1), (phi, 0, -1), (-phi, 0, -1)]
    else:
        raise ValueError(kind)
    v = np.asarray(v, dtype=float)
    return [tuple(x) for x in scale * v]


def fibonacci_sphere(n, radius):
    pts = []
    ga = math.pi * (3 - math.sqrt(5))
    for i in range(n):
        z = 1 - 2 * (i + 0.5) / n
        r = math.sqrt(max(0.0, 1 - z * z))
        pts.append((radius * r * math.cos(ga * i), radius * r * math.sin(ga * i), radius * z))
    return pts


def chain_sites(n, spacing):
    return [(0.0, 0.0, (i - (n - 1) / 2) * spacing) for i in range(n)]
