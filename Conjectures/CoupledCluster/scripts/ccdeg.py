"""
ccdeg.py -- build CC projection equations for (d, n, sigma) and count the
number of complex solutions for a generic Hamiltonian (= the "CC degree").

Counting is done with a Groebner basis over a large prime field GF(p): for a
generic integer Hamiltonian the number of standard monomials of the grevlex
leading-term ideal equals the number of isolated complex solutions (with
multiplicity) of the square polynomial system, i.e. the CC degree.

sigma is a set of excitation levels: {1}=CCS, {2}=CCD, {1,2}=CCSD, ...
"""
from __future__ import annotations
import itertools
import random
import sympy as sp
from sqtools import dets, det_index, State, apply_excitation


def excitations(n, d, levels):
    """
    Return list of (var, creations, annihilations, target_det) for each
    excitation whose level (number of e-/h- pairs) is in `levels`.
    Reference determinant = (0,...,d-1); occupied=0..d-1, virtual=d..n-1.
    """
    occ = list(range(d))
    vir = list(range(d, n))
    ref = tuple(occ)
    out = []
    k = 0
    for lv in sorted(levels):
        for hole in itertools.combinations(occ, lv):
            for part in itertools.combinations(vir, lv):
                # a^dag_part ... a_hole ; target determinant:
                newdet = tuple(sorted(set(ref) - set(hole) | set(part)))
                var = sp.Symbol(f"z{k}")
                # creations = particles (descending so string is a^dag_a a^dag_b),
                # annihilations = holes. Order fixed & consistent; sign handled.
                out.append((var, tuple(part), tuple(hole), newdet))
                k += 1
    return out, ref


def cluster_state(exc, ref, d):
    """psi = exp(T) |ref>, T = sum var * excitation. Returns State (sympy coeffs)."""
    psi = State.basis(ref)
    term = State.basis(ref)
    for k in range(1, d + 1):          # T^k vanishes for k>d (only d electrons)
        new = State()
        for (var, cre, ann, _) in exc:
            new = new + apply_excitation(var, cre, ann, term)
        if not new.c:
            break
        term = new.scaled(sp.Rational(1, k))
        psi = psi + term
    return psi


def random_sym_H(dim, p, rng):
    H = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i, dim):
            v = rng.randrange(1, p)
            H[i][j] = v
            H[j][i] = v
    return H


def cc_equations(n, d, levels, p, seed=0):
    """Return (polys, gens, info) for a random symmetric H over GF(p)."""
    rng = random.Random(seed)
    exc, ref = excitations(n, d, levels)
    gens = [e[0] for e in exc]
    idx = det_index(n, d)
    dim = len(idx)
    ridx = idx[ref]

    psi = cluster_state(exc, ref, d)            # dict det->poly
    psi_vec = {idx[det]: coeff for det, coeff in psi.c.items()}

    H = random_sym_H(dim, p, rng)
    # Hpsi[i] = sum_j H[i][j] psi[j]
    Hpsi = {}
    for i in range(dim):
        s = 0
        row = H[i]
        for jdet, c in psi.c.items():
            j = idx[jdet]
            if row[j]:
                s += row[j] * c
        if s != 0:
            Hpsi[i] = sp.expand(s)

    E = Hpsi.get(ridx, sp.Integer(0))           # psi_ref = 1
    polys = []
    for (var, cre, ann, target) in exc:
        ti = idx[target]
        hp = Hpsi.get(ti, sp.Integer(0))
        pm = psi_vec.get(ti, sp.Integer(0))
        res = sp.expand(hp - E * pm)
        polys.append(res)
    return polys, gens, {'n': n, 'd': d, 'levels': sorted(levels),
                         'nvars': len(gens), 'dim': dim, 'p': p}


def count_solutions(polys, gens, p, box_cap=5_000_000):
    """Number of complex solutions via grevlex Groebner standard monomials."""
    G = sp.groebner(polys, *gens, order='grevlex', modulus=p)
    if not G.is_zero_dimensional:
        return None, 'positive-dimensional'
    lms = [g.monoms(order='grevlex')[0] for g in G.polys]
    nv = len(gens)
    # smallest pure power in each variable direction
    bound = [None] * nv
    for m in lms:
        nz = [k for k in range(nv) if m[k] != 0]
        if len(nz) == 1:
            k = nz[0]
            if bound[k] is None or m[k] < bound[k]:
                bound[k] = m[k]
    if any(b is None for b in bound):
        return None, 'no-pure-power (not zero-dim staircase)'
    boxsize = 1
    for b in bound:
        boxsize *= b
    if boxsize > box_cap:
        return None, f'box too large ({boxsize})'
    count = 0
    for exps in itertools.product(*[range(b) for b in bound]):
        divisible = False
        for m in lms:
            if all(m[k] <= exps[k] for k in range(nv)):
                divisible = True
                break
        if not divisible:
            count += 1
    return count, 'ok'


if __name__ == '__main__':
    import sys
    P = 2147483647  # 2^31 - 1, prime
    cases = [
        (4, 2, {1}),   # CCS Gr(2,4)  expect 9
        (5, 2, {1}),   # CCS Gr(2,5)  expect 27
        (6, 2, {1}),   # CCS Gr(2,6)  expect 83
        (6, 3, {2}),   # CCD (3,6)    expect 10
        (6, 3, {1, 2}),# CCSD (3,6)   expect 55
    ]
    if len(sys.argv) > 1:
        # parse "n,d,levels" e.g. 6,3,1-2
        n, d, lv = sys.argv[1].split(',')
        levels = set(int(x) for x in lv.split('-'))
        cases = [(int(n), int(d), levels)]
    for (n, d, levels) in cases:
        polys, gens, info = cc_equations(n, d, levels, P, seed=1)
        cnt, status = count_solutions(polys, gens, P)
        print(f"(d={d},n={n}) sigma={sorted(levels)}  nvars={info['nvars']}  "
              f"dim={info['dim']}  ->  CCdeg={cnt}   [{status}]")
