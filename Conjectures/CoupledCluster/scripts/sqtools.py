"""
sqtools.py  --  minimal exact fermionic second-quantization engine for
coupled-cluster (CC) amplitude equations on small model systems.

Pure CPU, no external quantum-chemistry package. Used for:
  (A) independent recomputation of the "CC degree" (number of complex
      solutions of the CC projection equations for a generic Hamiltonian),
      to validate against Faulstich-Sturmfels-Sverrisdottir tables.
  (B) root structure / fold bifurcation of strong-correlation model
      Hamiltonians (Hubbard rings = minimal H2/H4 analogues).

Conventions:
  * n spin-orbitals, labelled 0..n-1.
  * A Slater determinant is a sorted tuple of occupied orbitals.
  * d-electron sector basis = all sorted d-subsets, in lexicographic order.
  * Fermion signs use the standard Slater-Condon convention: operators act
    right-to-left on an ordered occupation list.
"""
from __future__ import annotations
import itertools
from bisect import bisect_left, insort
import sympy as sp


def dets(n, d):
    """All d-electron determinants (sorted tuples), lexicographic."""
    return list(itertools.combinations(range(n), d))


def det_index(n, d):
    return {det: k for k, det in enumerate(dets(n, d))}


def _annihilate(orb, occ):
    """a_orb |occ>. occ is a sorted list. Returns (sign, new_occ) or None."""
    p = bisect_left(occ, orb)
    if p >= len(occ) or occ[p] != orb:
        return None
    sign = -1 if (p & 1) else 1
    return sign, occ[:p] + occ[p + 1:]


def _create(orb, occ):
    """a^dagger_orb |occ>. Returns (sign, new_occ) or None (already occupied)."""
    p = bisect_left(occ, orb)
    if p < len(occ) and occ[p] == orb:
        return None
    sign = -1 if (p & 1) else 1
    return sign, occ[:p] + [orb] + occ[p:]


def apply_string(ops, det):
    """
    Apply a product of creation/annihilation operators to a determinant.
    ops: list of ('c', orb) or ('a', orb), applied right-to-left (last first).
    det: sorted tuple. Returns (sign, new_det_tuple) or None.
    """
    occ = list(det)
    sign = 1
    for kind, orb in reversed(ops):
        res = _create(orb, occ) if kind == 'c' else _annihilate(orb, occ)
        if res is None:
            return None
        s, occ = res
        sign *= s
    return sign, tuple(occ)


class State:
    """Sparse vector over determinants: {det_tuple: sympy_coeff}."""
    __slots__ = ('c',)

    def __init__(self, c=None):
        self.c = {} if c is None else dict(c)

    @staticmethod
    def basis(det):
        return State({det: sp.Integer(1)})

    def add(self, det, coeff):
        if coeff == 0:
            return
        v = self.c.get(det, 0) + coeff
        if v == 0:
            self.c.pop(det, None)
        else:
            self.c[det] = v

    def scaled(self, k):
        return State({det: k * v for det, v in self.c.items()})

    def __add__(self, other):
        out = State(self.c)
        for det, v in other.c.items():
            out.add(det, v)
        return out


def apply_excitation(amp, creations, annihilations, state):
    """
    Add amp * (prod a^dagger_creations)(prod a_annihilations) |state> .
    Returns a new State. Operator string = creations then annihilations,
    i.e. ops = [('c',a) for a in creations] + [('a',i) for i in annihilations].
    """
    ops = [('c', a) for a in creations] + [('a', i) for i in annihilations]
    out = State()
    for det, coeff in state.c.items():
        res = apply_string(ops, det)
        if res is None:
            continue
        sign, newdet = res
        out.add(newdet, amp * coeff * sign)
    return out


def apply_operator(terms, state):
    """
    Apply a general operator given as a list of
        (coeff, creations_tuple, annihilations_tuple)
    to a State. Returns a new State.
    """
    out = State()
    for coeff, cre, ann in terms:
        out = out + apply_excitation(coeff, cre, ann, state)
    return out


def operator_matrix(terms, n, d):
    """Dense-ish matrix (dict of dict) of an operator on the d-electron sector."""
    idx = det_index(n, d)
    basis = dets(n, d)
    M = {}
    for j, det in enumerate(basis):
        col = apply_operator(terms, State.basis(det))
        for ddet, v in col.c.items():
            i = idx[ddet]
            M[(i, j)] = M.get((i, j), 0) + v
    return M, basis, idx


def apply_matrix(M, vec_by_index, dim):
    """M: dict{(i,j):val}. vec_by_index: dict{j: coeff}. Returns dict{i:coeff}."""
    out = {}
    for (i, j), val in M.items():
        if j in vec_by_index:
            out[i] = out.get(i, 0) + val * vec_by_index[j]
    return {i: v for i, v in out.items() if v != 0}
