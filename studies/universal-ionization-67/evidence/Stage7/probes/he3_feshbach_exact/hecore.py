"""Helium (Z=2) Dirichlet-ball atomic structure, numpy only (no scipy).

Radial Slater basis u(r)=r*R(r) with a hard (1-(r/Rbox)^4) Dirichlet cutoff, partial
waves s (ell=0) and p_z (ell=1, m=0).  One-body h = -1/2 d^2/dr^2 + ell(ell+1)/(2r^2) - Z/r
on the cutoff space; two-body = Coulomb multipole (monopole/dipole/quadrupole) radial
Slater integrals times the m=0 reduced angular factors.  Dense full-CI for N electrons.

Ported from the project's newtool_feshbach_be2m/orbitals.py machinery (scipy -> numpy):
  roots_legendre -> numpy.polynomial.legendre.leggauss
  scipy.linalg.eigh / scipy.sparse -> numpy.linalg.eigh / dense arrays
Nuclear charge Z=2; exponents retuned for He.
"""
from itertools import combinations
from math import sqrt
import numpy as np

Z = 2.0


def leggauss01(order):
    q, w = np.polynomial.legendre.leggauss(order)
    return (q + 1) / 2, w / 2


def basis(radius, order=200, extended=True):
    """Return (atomic h, coulomb eri full-ball, coulomb eri core r<=1, ell vector)."""
    # (angular momentum, radial power of u, exponential decay). He 1s has zeta~1.69-2.
    specs = [(0, 1, 2.0), (0, 1, 1.0), (0, 2, 0.5), (0, 2, 2.5 / radius), (1, 2, 1.6), (1, 2, 3.0 / radius)]
    if extended:
        specs += [(0, 2, 3.2), (0, 2, 1.4 / radius), (1, 2, 0.8)]
    ell = np.array([l for l, _, _ in specs])

    def raw(r, derivative=False):
        x = r[..., None]
        n = np.array([power for _, power, _ in specs])
        zt = np.array([zeta for _, _, zeta in specs])
        t = x**n * np.exp(-zt * x)
        cutoff = 1 - (x / radius) ** 4
        if derivative:
            return t * ((n / x - zt) * cutoff - 4 * x**3 / radius**4)
        return t * cutoff

    q, w = leggauss01(order)
    r, wr = radius * q, radius * w
    overlap = raw(r).T @ (wr[:, None] * raw(r))
    transform = np.zeros_like(overlap)
    for l in set(ell.tolist()):
        ids = np.flatnonzero(ell == l)
        chol = np.linalg.cholesky(overlap[np.ix_(ids, ids)])
        transform[np.ix_(ids, ids)] = np.linalg.inv(chol.T)

    def values(r, derivative=False):
        return raw(r, derivative) @ transform

    u, du = values(r), values(r, True)

    def one(potential):
        matrix = du.T @ ((0.5 * wr)[:, None] * du)                       # kinetic 1/2 |u'|^2
        matrix += u.T @ ((wr * potential)[:, None] * u)                  # -Z/r
        matrix += (u.T @ ((wr / (2 * r * r))[:, None] * u)) * (ell * (ell + 1))  # centrifugal
        return np.where(ell[:, None] == ell, (matrix + matrix.T) / 2, 0)

    atomic = one(-Z / r)

    def coulomb(limit):
        s = limit * q
        outer, inner = values(s), values(s[:, None] * q)
        n = len(ell)
        mat = np.zeros((n * n, n * n))
        for rank in range(3):
            if rank == 0:
                mono = (ell[:, None] == ell).astype(float)
            elif rank == 1:
                mono = (ell[:, None] != ell) / sqrt(3)
            else:
                mono = (ell[:, None] * ell) * (2 / 5)
            left = (outer[:, :, None] * outer[:, None, :] * mono).reshape(order, -1)
            right = (inner[:, :, :, None] * inner[:, :, None, :] * mono).reshape(order, order, -1)
            tri = left.T @ ((limit * w)[:, None] * np.einsum('j,ijk->ik', w * q ** rank, right))
            mat += tri + tri.T
        return mat.reshape((n,) * 4)

    return atomic, coulomb(radius), coulomb(min(1.0, radius)), ell, (values, r, wr)


# ---- determinant full-CI (dense) --------------------------------------------

def spin_integrals(h, eri):
    m = 2 * len(h)
    pairs = list(combinations(range(m), 2))
    hs = np.kron(h, np.eye(2))
    p, qd = np.array(pairs).T

    def direct(a, b, c, d):
        return eri[a // 2, c // 2, b // 2, d // 2] * (a % 2 == c % 2) * (b % 2 == d % 2)

    v = direct(p[:, None], qd[:, None], p, qd) - direct(p[:, None], qd[:, None], qd, p)
    return hs, v, pairs


def remove(mask, orbital):
    sign = (-1) ** ((mask & ((1 << orbital) - 1)).bit_count())
    return mask ^ (1 << orbital), sign


def ci_matrix(h, eri, n, ml_list=None, ml=0, twice_ms=None):
    hs, v, pairs = spin_integrals(h, eri)
    m = len(hs)
    ndown = (n - (n % 2 if twice_ms is None else twice_ms)) // 2
    dets = [sum(1 << p for p in d) for d in combinations(range(m), n)
            if sum(p % 2 for p in d) == ndown and
            (ml_list is None or sum(ml_list[p // 2] for p in d) == ml)]
    index = {mask: i for i, mask in enumerate(dets)}
    D = len(dets)
    mat = np.zeros((D, D))
    one_targets = [np.flatnonzero(hs[:, qd]) for qd in range(m)]
    pair_targets = [np.flatnonzero(v[:, k]) for k in range(len(pairs))]
    for col, mask in enumerate(dets):
        for qd in range(m):
            if mask & (1 << qd):
                mid, s1 = remove(mask, qd)
                for p0 in one_targets[qd]:
                    p = int(p0)
                    if not mid & (1 << p):
                        end, s2 = remove(mid, p)
                        mat[index[end], col] += s1 * s2 * hs[p, qd]
        for k, (rr, ss) in enumerate(pairs):
            if not (mask & (1 << rr) and mask & (1 << ss)):
                continue
            mid, s1 = remove(mask, rr)
            mid, s2 = remove(mid, ss)
            for j in pair_targets[k]:
                p, qd = pairs[j]
                if mid & ((1 << p) | (1 << qd)):
                    continue
                temp, s3 = remove(mid, qd)
                end, s4 = remove(temp, p)
                mat[index[end], col] += s1 * s2 * s3 * s4 * v[j, k]
    return mat, dets


def fci(h, eri, n, **kw):
    mat, dets = ci_matrix(h, eri, n, **kw)
    w = np.linalg.eigvalsh(mat)
    return float(w[0]), len(dets)
