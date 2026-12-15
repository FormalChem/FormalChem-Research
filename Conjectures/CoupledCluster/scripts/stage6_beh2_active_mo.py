"""Reconstruct BeH2 CAS(4,4) at four points. CPU only, no Lean writes.

The AO integral engine and mixed basis belong to w46_real_molecules_benchmark.
SCF and basis perturbations use floating point. After MO quantization, all
BCH coefficients, Frobenius comparisons and uniform bounds use integers or
fractions. The Stage 5 input is the archived polynomial, not a refit.
"""
import itertools as it
import json
import math
import os
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
from scipy.linalg import eigh
import w46_real_molecules_benchmark as bm
from sqtools import apply_string

BASE = Path(__file__).resolve().parents[1]
D, S = 10**12, 10**8
IR = (0, 3, 0, 2)
EXC = [((0,), (4,)), ((1,), (5,)), ((0, 1), (4, 5)), ((0, 1), (6, 7)),
       ((2, 3), (4, 5)), ((2, 3), (6, 7))]
REPO = {a: deepcopy(bm.STO3G_TABLES[a]) for a in ('H', 'Be')}
# MolSSI-BSE/basis_set_exchange, basis_set_exchange/data/sto/STO-3G.1.json
# H and all the contraction coefficients already coincide with v1.
V1 = deepcopy(REPO)
SINGLE = deepcopy(REPO)
for shell in ('1s', '2s', '2p'):
    exps = ((30.16787069, 5.495115306, 1.487192653) if shell == '1s'
            else (1.314833110, .3055389383, .09937074560))
    V1['Be'][shell] = list(zip(exps, (x[1] for x in REPO['Be'][shell])))
    if shell != '1s':
        SINGLE['Be'][shell][-1] = (exps[-1], REPO['Be'][shell][-1][1])


def mo(z, basis):
    y = 2.54 - .46*z
    atoms = [('Be', (0., 0., 0.)), ('H', (0., y, z)), ('H', (0., -y, z))]
    saved = bm.STO3G_TABLES
    try:
        bm.STO3G_TABLES = basis
        s, h, eri, _ = bm.compute_sto3g_integrals(atoms)
    finally:
        bm.STO3G_TABLES = saved
    # Fixed occupations (A1)^4 (B2)^2. All AO blocks are real.
    e = np.eye(7)
    a1 = np.stack([e[0], e[1], e[4], e[5]+e[6]]).T
    b2 = np.stack([e[3], e[5]-e[6]]).T
    b1 = e[:, 2:3]

    def orbitals(fock):
        def block(b):
            return b @ eigh(b.T @ fock @ b, b.T @ s @ b)[1]
        a, b = block(a1), block(b2)
        return np.column_stack([a[:, 0], a[:, 1], b[:, 0], a[:, 2], block(b1)])

    density = np.zeros_like(h)
    for _ in range(600):
        fock = h + np.einsum('pqrs,rs->pq', eri, density) - .5*np.einsum('prqs,rs->pq', eri, density)
        c = orbitals(fock)
        new = 2*c[:, :3] @ c[:, :3].T
        if np.linalg.norm(new-density) < 1e-14:
            break
        density = .5*(new+density)
    else:
        raise ArithmeticError(f'RHF at {z}')
    for j, row in enumerate([1, 3, 1, 2], 1):
        assert abs(c[row, j]) > .2
        c[:, j] *= np.sign(c[row, j])
    g = np.einsum('pi,qj,pqrs,rk,sl->ijkl', c, c, eri, c, c, optimize=True)
    effective = c.T @ h @ c + 2*g[:, :, 0, 0] - g[:, 0, 0, :]
    return effective[1:, 1:], g[1:, 1:, 1:, 1:]


def quantize(h, g):
    hi, gi = (np.rint(x*D).astype(np.int64) for x in (h, g))
    for p, q, r, s in it.product(range(4), repeat=4):
        assert hi[p, q] == hi[q, p]
        assert IR[p] == IR[q] or not hi[p, q]
        v = gi[p, q, r, s]
        assert v == gi[q, p, r, s] == gi[p, q, s, r] == gi[r, s, p, q]
        assert not (IR[p] ^ IR[q] ^ IR[r] ^ IR[s]) or not v
    return hi, gi


def raw(h, g):
    """Signed determinants and ordered nested commutators, no factorials."""
    ref = (0, 1, 2, 3)
    dets = [d for d in it.combinations(range(8), 4) if sum(v % 2 for v in d) == 2]
    idx = {d: i for i, d in enumerate(dets)}
    t = np.zeros((6, 36, 36), dtype=h.dtype)
    for i, (holes, parts) in enumerate(EXC):
        word = [('c', p) for p in parts] + [('a', p) for p in reversed(holes)]
        for j, d in enumerate(dets):
            v = apply_string(word, d)
            if v:
                t[i, idx[v[1]], j] = v[0]
    ham = np.zeros((36, 36), dtype=h.dtype)

    def direct(p, q, r, s):
        return g[p//2, r//2, q//2, s//2] if p % 2 == r % 2 and q % 2 == s % 2 else 0

    def anti(p, q, r, s):
        return direct(p, q, r, s) - direct(p, q, s, r)

    for i, a in enumerate(dets):
        for j, b in enumerate(dets):
            l = sorted(set(a)-set(b))
            r = sorted(set(b)-set(a))
            if len(l) > 2:
                continue
            phase = (-1)**(sum(a.index(p) for p in l) + sum(b.index(q) for q in r))
            if not l:
                value = sum(h[p//2, p//2] for p in a) + sum(anti(p, q, p, q) for p, q in it.combinations(a, 2))
            elif len(l) == 1:
                p, q = l[0], r[0]
                value = (h[p//2, q//2] if p % 2 == q % 2 else 0) + sum(anti(p, k, q, k) for k in a if k in b)
            else:
                value = anti(*l, *r)
            ham[i, j] = phase*value
    out = [np.zeros((6,)*(k+1), dtype=h.dtype) for k in range(5)]
    proj = t[:, :, idx[ref]]

    def bch(m, ids, weight):
        column = proj @ m[:, idx[ref]]
        for order in set(it.permutations(ids)):
            out[len(ids)][(slice(None), *order)] = column
        for i in range(ids[-1] if ids else 0, 6):
            w = weight + 1 + (i >= 2)
            if w <= 4:
                bch(m @ t[i] - t[i] @ m, ids+(i,), w)
    bch(ham, (), 0)
    return out


def archived(d):
    result = [np.zeros((6,)*(k+1), dtype=np.int64) for k in range(5)]
    for j, row in enumerate(d['raw_terms_times_24S']):
        for ids, multiple in row:
            orders = set(it.permutations(ids))
            value = F(multiple*math.factorial(len(ids)), 24*len(orders))
            assert value.denominator == 1
            for order in orders:
                result[len(ids)][(j, *order)] = value.numerator
    return result


def up(x):
    return F(math.ceil(x*D), D)


def norm(a, den):
    sq = sum(int(v)**2 for v in a.flat)
    return F(math.isqrt(sq*D**2//den**2)+1, D)


def coordinate_bounds(t, p, rho):
    """Separate monomial triangle bounds used by the Lean proof."""
    powers = [[(), (0,), (1,), (0,0), (0,1), (1,1), (0,0,1), (0,1,1), (0,0,1,1)],
              [(), (0,), (1,), (0,1)], [()]]
    caps, sums = [], []
    for j, indices in enumerate(powers):
        block, total = [], F(0)
        for ids in indices:
            a = t[len(ids)+j][(slice(2, None),)*(j+1)+ids]
            w = np.tensordot(p, a, axes=1)
            if (j, ids) == (1, ()):
                w -= D*S*np.eye(4, dtype=object)
            factorials = math.prod(math.factorial(ids.count(i)) for i in range(2))
            cap = math.ceil(10**7*norm(w, S*D*factorials))
            total += F(cap,10**7)*rho**len(ids)
            block.append(cap)
        caps.append(block)
        sums.append(total)
    b, defect, m2 = sums
    assert defect < 1
    return dict(monomials=powers, bound_num=caps, bound_den=10**7,
                defect_upper=str(up(defect)), beta_upper=str(up(b/(1-defect))),
                M2_upper=str(up(m2/(1-defect))))


def gate(t, rounded, d):
    rho, beta, mu = map(F, (d['open_radius'], d['eta'], d['M2']))
    p = np.array(d['preconditioner_num'], dtype=object)
    errors = [norm(x-y*(D//S), D) for x, y in zip(t, rounded)]
    blocks = {}
    for k, c in enumerate(t):
        for j in range(k+1):
            v = c[(slice(2, None),) + (slice(2, None),)*j + (slice(2),)*(k-j)]
            if k+j > 4:
                assert not np.any(v)
                continue
            w = np.tensordot(p, v, axes=1)
            if (k, j) == (1, 1):
                w -= D*S*np.eye(4, dtype=object)
            blocks[k-j, j] = norm(w, D*S)
    b, defect, m2 = [sum(v*rho**i/math.factorial(i) for (i, j), v in blocks.items() if j == n)
                     for n in range(3)]
    assert defect < 1
    bounds = [up(v/(1-defect)) for v in (b, m2)]
    coord = coordinate_bounds(t, p, rho)
    passed = (max(bounds[0], F(coord['beta_upper'])) <= beta and
              max(bounds[1], F(coord['M2_upper'])) <= mu and max(errors) <= F(1, 10**7))
    return dict(status='PASS' if passed else 'FAIL', lean_monomial_bounds=coord, rho=str(rho), beta_cap=str(beta), M2_cap=str(mu),
                preconditioner_num=p.tolist(), preconditioner_den=S,
                raw_F_upper=[str(v) for v in errors], raw_F_cap='1/10000000',
                preconditioned_F_upper_dx_dy={f'{i},{j}': str(v) for (i,j),v in blocks.items()},
                defect_upper=str(up(defect)), beta_upper=str(bounds[0]), M2_upper=str(bounds[1]))


def compare(z, repo, rounded):
    def differences(x, y):
        return [float(np.linalg.norm(a-b)) for a,b in zip(x,y)]
    r = [a/S for a in rounded]
    single, full = [raw(*mo(z, tab)) for tab in (SINGLE, V1)]
    result = dict(repo_rounding=differences(repo, r), single_vs_repo=differences(single, repo),
                  full_v1_vs_repo_rounded=differences(full, r))
    observed = [format(values[1], fmt) for values, fmt in zip(result.values(), ('.2e', '.2e', '.6e'))]
    reference = {2.70: ['1.70e-08', '1.03e-07', '1.265355e-07'],
                 2.74: ['1.80e-08', '1.05e-07', '1.334495e-07']}[z]
    result.update(linear_display=observed, linear_reference=reference,
                  matches_display_precision=(observed == reference))
    return result


REQUIRED_NESTED = (2.70, 2.74)


def main(stage5_path=None, out_path=None):
    stage5_file = Path(stage5_path) if stage5_path is not None else BASE/'data/stage5_molecular_certs.json'
    stage5 = json.loads(stage5_file.read_text())
    nested = {d['z']: d for d in stage5.get('nested', [])}
    missing = [z for z in REQUIRED_NESTED if z not in nested]
    if missing:
        raise SystemExit(f"FAIL: missing required nested checkpoint(s): {missing}")
    data = dict(denominator=D, basis=REPO, basis_source='w46_real_molecules_benchmark.STO3G_TABLES',
                basis_provenance='Mixed: Be exponents from sto/bse_v0/STO-3G.0.json, '
                                 'H and contraction coefficients from sto/STO-3G.1.json',
                basis_variants={'single': SINGLE, 'sto/STO-3G.1.json': V1},
                irreps=['A1', 'B2', 'A1', 'B1'], core='1a1', g_order='(pq|rs)',
                excitations=EXC, comparison_order='raw Frobenius norms D^k, k=0..4',
                gate_method='Triangle over ||x|| <= rho. Precondition D_x^i D_y^j by P, subtract I at (0,1), '
                            'weight by rho^i/i!, divide the j=0,2 sums by 1 minus the j=1 sum.',
                points=[])
    failed = []
    for z in (2.62, 2.65, 2.70, 2.74):
        floats = mo(z, REPO)
        h, g = quantize(*floats)
        t = raw(h, g)
        point = dict(z=z, h_num=h.tolist(), g_num=g.tolist())
        if z in REQUIRED_NESTED:
            r = archived(nested[z])
            point['inner'] = gate(t, r, nested[z])
            c = point['comparison'] = compare(z, raw(*floats), r)
            gate_data = point['inner']
            print(f"{z:.2f}", gate_data['status'], 'beta <=', gate_data['beta_upper'],
                  'M2 <=', gate_data['M2_upper'], 'linear:', *c['linear_display'],
                  'match:', c['matches_display_precision'])
            if gate_data.get('status') != 'PASS':
                failed.append((z, gate_data.get('status')))
        data['points'].append(point)
    target = Path(out_path) if out_path is not None else BASE/'data/stage6_beh2_active_mo.json'
    target.write_text(json.dumps(data, indent=2)+'\n')
    print(target.name)
    if failed:
        raise SystemExit(f"FAIL: nested inner gate did not pass: {failed}")


if __name__ == '__main__':
    main()
