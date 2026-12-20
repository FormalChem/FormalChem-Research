"""
z411_lib.py -- exact (integer / rational) linear-algebra kernel for the Stage 10A
nine-orbit analysis of  GL_7(C)  acting on  Lambda^3 C^7  and on  P(Lambda^3 C^7).

Conventions (matched to the Lean development in
`CCGlobalCIAndExcess.lean`, defs `wedgeMatrix` / `z411Orbit1..9` /
`z411OrbitRankLower` / `z411OrbitProjectiveDim`):

  * `Lambda^3 C^7` is the 35-dimensional space with basis `e_{ijk}`, i<j<k,
    ordered lexicographically in `combinations(range(7), 3)`.
  * `Lambda^2 C^7` is the 21-dimensional space with basis `e_{ij}`, i<j.
  * `Lambda^5 C^7` is the 21-dimensional space with basis `e_{ijklm}`, i<...<m.
  * The dual-cokernel map of an element `alpha in Lambda^3 C^7` is
        psi_alpha : Lambda^2 C^7 -> Lambda^5 C^7,   U |-> alpha ^ U.
    Under the Poincare duality isomorphism `Lambda^5 C^7 ~= (Lambda^2 C^7)^*`
    the matrix of `psi_alpha` is exactly `wedgeMatrix 7 3 2 alpha` of the Lean
    file; we build it in the Lambda^5 basis (21 x 21, integer entries).
  * `gl_7` is the 49-dimensional space with basis `E_{pq}`, (p,q) in 7 x 7 in
    lexicographic order; `E_{pq}` acts on `Lambda^3 C^7` by derivation:
        (X . alpha)_{ijk} = sum_r  X_{i r} alpha_{r j k}
                                 - X_{j r} alpha_{i r k}
                                 + X_{k r} alpha_{i j r} .
    The `r = q` term of that sum is the only nonzero one for `X = E_{pq}`.

Everything is exact: ranks are computed over Q by fraction-free elimination on
integer matrices (`flint.fmpz_mat.rank`, which is exact rational rank).
"""

from __future__ import annotations

from itertools import combinations, product

import flint


# ---------------------------------------------------------------------------
# index sets
# ---------------------------------------------------------------------------

TRIPLES = list(combinations(range(7), 3))          # 35
PAIRS = list(combinations(range(7), 2))            # 21
QUINTS = list(combinations(range(7), 5))           # 21
IDX_TRIPLE = {t: i for i, t in enumerate(TRIPLES)}
IDX_PAIR = {p: i for i, p in enumerate(PAIRS)}
IDX_QUINT = {q: i for i, q in enumerate(QUINTS)}

GL7_BASIS = [(p, q) for p in range(7) for q in range(7)]   # 49


def perm_sign(seq) -> int:
    """Sign of the permutation that sorts `seq` into increasing order."""
    n = len(seq)
    s = 1
    for i in range(n):
        for j in range(i + 1, n):
            if seq[i] > seq[j]:
                s = -s
    return s


# ---------------------------------------------------------------------------
# elements of Lambda^3 C^7
# ---------------------------------------------------------------------------

def vec(terms):
    """Dense 35-vector from an iterable of (i, j, k) triples, coefficient +1."""
    v = [0] * 35
    for t in terms:
        v[IDX_TRIPLE[tuple(sorted(t))]] += 1
    return v


def vec_from_dict(d):
    v = [0] * 35
    for t, c in d.items():
        v[IDX_TRIPLE[tuple(sorted(t))]] += int(c)
    return v


def support(vec35):
    """Sorted index of the coordinate subspace spanned by the support."""
    idx = set()
    for c, t in zip(vec35, TRIPLES):
        if c:
            idx.update(t)
    return sorted(idx)


def support_dim(vec35):
    return len(support(vec35))


# ---------------------------------------------------------------------------
# the dual-cokernel map  psi_alpha : Lambda^2 -> Lambda^5
# ---------------------------------------------------------------------------

def psi_matrix(vec35):
    """21 x 21 integer matrix of  U |-> alpha ^ U : Lambda^2 C^7 -> Lambda^5 C^7."""
    M = flint.fmpz_mat(21, 21)
    for col, J in enumerate(PAIRS):
        sJ = set(J)
        for t, c in zip(TRIPLES, vec35):
            if not c:
                continue
            if sJ & set(t):
                continue
            merged = t + J
            M[IDX_QUINT[tuple(sorted(merged))], col] += c * perm_sign(merged)
    return M


def psi_rank(vec35):
    return int(psi_matrix(vec35).rank())


# ---------------------------------------------------------------------------
# the infinitesimal action  gl_7 -> Lambda^3 C^7,  X |-> X . alpha
# ---------------------------------------------------------------------------

def act(X, vec35):
    """X . alpha  for X a 7x7 integer matrix, alpha in Lambda^3 C^7.

    Directly from the definition  X.(u^v^w) = Xu^v^w + u^Xv^w + u^v^Xw  with
    X e_j = sum_i X_{ij} e_i.  For a source basis vector e_S with coefficient c,
    replacing slot j by i contributes  c * X_{i,S[j]} * sign(S with slot j -> i)
    to the target sorted triple.  No extra signs: the antisymmetric extension of
    alpha already carries them.
    """
    out = [0] * 35
    for sidx, S in enumerate(TRIPLES):
        c = vec35[sidx]
        if not c:
            continue
        for slot in range(3):
            for i in range(7):
                x = X[i, S[slot]]
                if not x:
                    continue
                new = list(S)
                new[slot] = i
                if len(set(new)) < 3:
                    continue
                out[IDX_TRIPLE[tuple(sorted(new))]] += c * x * perm_sign(tuple(new))
    return out


def orbit_matrix(vec35):
    """35 x 49 integer matrix of  gl_7 -> Lambda^3 C^7,  X |-> X . alpha.

    Column (p,q) is the image of the elementary matrix E_{pq}
    (X_{ij} = 1 iff i = p and j = q).  Its rank is the affine dimension of the
    GL_7(C)-orbit of alpha; the nullity is the dimension of the stabilizer Lie
    algebra.
    """
    M = flint.fmpz_mat(35, 49)
    for col, (p, q) in enumerate(GL7_BASIS):
        for sidx, S in enumerate(TRIPLES):
            c = vec35[sidx]
            if not c:
                continue
            for slot in range(3):
                if S[slot] != q:               # X_{i,S[slot]} = 1 only for i = p
                    continue
                new = list(S)
                new[slot] = p
                if len(set(new)) < 3:          # repeated index -> zero term
                    continue
                M[IDX_TRIPLE[tuple(sorted(new))], col] += c * perm_sign(tuple(new))
    return M


def orbit_dim(vec35):
    """dim of GL_7(C) . alpha  (affine cone dimension)."""
    return int(orbit_matrix(vec35).rank())


def stabilizer_dim(vec35):
    return 49 - orbit_dim(vec35)


# ---------------------------------------------------------------------------
# secondary invariants
# ---------------------------------------------------------------------------

def sigma_matrix(vec35):
    """7 x 21 matrix of  v |-> iota_v alpha : V -> Lambda^2 V."""
    M = flint.fmpz_mat(7, 21)
    for row in range(7):
        for col, J in enumerate(PAIRS):
            if row in J:
                continue
            merged = (row,) + J
            M[row, col] = vec35[IDX_TRIPLE[tuple(sorted(merged))]] * perm_sign(merged)
    return M


def sigma_rank(vec35):
    return int(sigma_matrix(vec35).rank())


def contraction_alpha(vec35, v):
    """iota_v alpha as a 21-vector in the Lambda^2 basis (for v a basis vector)."""
    out = [0] * 21
    for col, J in enumerate(PAIRS):
        if v in J:
            continue
        merged = (v,) + J
        out[col] = vec35[IDX_TRIPLE[tuple(sorted(merged))]] * perm_sign(merged)
    return out


def q_form(vec35):
    """
    The classical Schouten quadratic form on V:
        Q_alpha(u, v) = < alpha ^ (iota_u alpha) ^ (iota_v alpha) >  in Lambda^7 C^7,
    a symmetric 7 x 7 integer matrix, cubic in alpha.
    """
    iotas = [contraction_alpha(vec35, v) for v in range(7)]
    # expand the three-form alpha ^ beta ^ gamma on the Lambda^7 basis (a scalar)
    def top(a2, a2b):
        """coefficient of the volume form in alpha ^ a2 ^ a2b."""
        total = 0
        for t, c in zip(TRIPLES, vec35):
            if not c:
                continue
            st = set(t)
            for j1, b1 in enumerate(PAIRS):
                cb1 = a2[j1]
                if not cb1 or (st & set(b1)):
                    continue
                for j2, b2 in enumerate(PAIRS):
                    cb2 = a2b[j2]
                    if not cb2 or (st & set(b2)) or (set(b1) & set(b2)):
                        continue
                    seq = t + b1 + b2
                    total += c * cb1 * cb2 * perm_sign(seq)
        return total

    M = flint.fmpz_mat(7, 7)
    for u in range(7):
        for v in range(7):
            M[u, v] = top(iotas[u], iotas[v])
    return M


def q_rank(vec35):
    return int(q_form(vec35).rank())


def alpha_wedge_alpha(vec35):
    """alpha ^ alpha in Lambda^6 C^7, as a 7-vector (the dual coordinates)."""
    out = [0] * 7
    for i, t1 in enumerate(TRIPLES):
        c1 = vec35[i]
        if not c1:
            continue
        st1 = set(t1)
        for j, t2 in enumerate(TRIPLES):
            c2 = vec35[j]
            if not c2 or (st1 & set(t2)):
                continue
            comp = [r for r in range(7) if r not in st1 and r not in set(t2)]
            if len(comp) != 1:
                continue
            out[comp[0]] += c1 * c2 * perm_sign(t1 + t2)
    return out


# ---------------------------------------------------------------------------
# auxiliary: the bilinear "hyperbolic" form of the (d,v) = (4,7) quadrics
# ---------------------------------------------------------------------------

def pair_matrix(vec35, vol_pair):
    """The 21 x 21 symmetric matrix B_alpha(U,U') = <alpha ^ U ^ U'>.

    Only used as a cross-check against `psi_matrix` (they are the same map
    after Poincare duality); we verify that they have equal rank.
    """
    M = flint.fmpz_mat(21, 21)
    for a, J1 in enumerate(PAIRS):
        for b, J2 in enumerate(PAIRS):
            if set(J1) & set(J2):
                continue
            # alpha ^ e_{J1} ^ e_{J2}: a 7-form; contract down to a scalar
            total = 0
            for t, c in zip(TRIPLES, vec35):
                if not c:
                    continue
                if (set(t) & set(J1)) or (set(t) & set(J2)):
                    continue
                total += c * perm_sign(t + J1 + J2)
            M[a, b] = total
    return M


def rank(M):
    return int(M.rank())
