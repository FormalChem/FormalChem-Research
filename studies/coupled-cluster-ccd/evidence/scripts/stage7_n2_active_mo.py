"""N2, R=2.068 bohr. Rebuild the frozen-core CAS(6,6) CCD certificate.

Run with python3 -B. Only the RHF calculation and the printed norms use
floating point. The integer checks use the original packed Lean matrices.
Pass --lean-tables to print the reproducible packed witnesses to stdout.
"""
import argparse
import itertools as it
import json
import math
import os
from pathlib import Path
import re

for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
from scipy.linalg import eigh
from w46_real_molecules_benchmark import compute_sto3g_integrals
from sqtools import apply_string

BASE = Path(__file__).resolve().parents[1]
R = 2.068
D, S = 10**12, 10**8
IR = [6, 7, 0, 2, 3, 5]
REF = tuple(range(6))


def rhf():
    s, h, eri, enuc = compute_sto3g_integrals(
        [('N', (0., 0., -R/2)), ('N', (0., 0., R/2))])
    e = np.eye(10)
    gerade = np.stack([e[0]+e[5], e[1]+e[6], e[4]-e[9]]).T
    ungerade = np.stack([e[0]-e[5], e[1]-e[6], e[4]+e[9]]).T

    def normalized(x):
        return x / math.sqrt(x @ s @ x)

    px, py, dy, dx = map(normalized, (e[2]+e[7], e[3]+e[8], e[3]-e[8], e[2]-e[7]))
    density = np.zeros_like(h)
    for _ in range(600):
        f = h + np.einsum('pqrs,rs->pq', eri, density) - .5*np.einsum('prqs,rs->pq', eri, density)
        ag, bu = (x @ eigh(x.T @ f @ x, x.T @ s @ x)[1] for x in (gerade, ungerade))
        c = np.column_stack([ag[:, 0], bu[:, 0], ag[:, 1], bu[:, 1],
                             px, py, ag[:, 2], dy, dx, bu[:, 2]])
        new = 2*c[:, :7] @ c[:, :7].T
        if np.linalg.norm(new - density) < 2e-14:
            break
        density = (density + new)/2
    else:
        raise ArithmeticError('D2h RHF did not converge')
    # Negative-z atom, 2s. Preserve relative phase across the sigma blocks.
    for j, sign in ((6, 1), (9, -1)):
        c[:, j] *= sign*np.sign(c[1, j])
        assert sign*c[1, j] > 0
    g = np.einsum('pi,qj,pqrs,rk,sl->ijkl', c, c, eri, c, c, optimize=True)
    eff = c.T @ h @ c + sum(2*g[:, :, i, i] - g[:, i, i, :] for i in range(4))
    energy = .5*np.sum(new*(h+f)) + enuc
    return eff[4:, 4:], g[4:, 4:, 4:, 4:], float(energy)


def quantize(h, g):
    hi, gi = (np.rint(x*D).astype(np.int64).astype(object) for x in (h, g))
    unique = []
    for p, q, r, s in it.product(range(6), repeat=4):
        assert p == q or hi[p, q] == 0
        v = gi[p, q, r, s]
        assert v == gi[q, p, r, s] == gi[p, q, s, r] == gi[r, s, p, q]
        assert not (IR[p] ^ IR[q] ^ IR[r] ^ IR[s]) or v == 0
        if p <= q and r <= s and (p, q) <= (r, s) and v:
            unique.append([p, q, r, s, v])
    assert len(unique) == 45
    return hi.diagonal().tolist(), gi, unique


def excitations():
    return [[list(h), list(p)] for h in it.combinations(REF, 2)
            for p in it.combinations(range(6, 12), 2)
            if sum(i % 2 for i in h) == sum(i % 2 for i in p)
            and (IR[h[0]//2] ^ IR[h[1]//2] ^ IR[p[0]//2] ^ IR[p[1]//2]) < 2]


def excite(exc, d):
    holes, particles = exc
    return apply_string([('c', p) for p in particles] + [('a', p) for p in reversed(holes)], d)


def ccd(h, g, exc):
    def direct(p, q, r, s):
        return g[p//2, r//2, q//2, s//2] if p % 2 == r % 2 and q % 2 == s % 2 else 0

    def anti(p, q, r, s):
        return direct(p, q, r, s) - direct(p, q, s, r)

    def entry(a, b):
        l, r = sorted(set(a)-set(b)), sorted(set(b)-set(a))
        phase = (-1)**(sum(a.index(p) for p in l) + sum(b.index(q) for q in r))
        if not l:
            return sum(h[p//2] for p in a) + sum(anti(p, q, p, q) for p, q in it.combinations(a, 2))
        if len(l) == 1:
            return phase*sum(anti(l[0], k, r[0], k) for k in a if k in b)
        return phase*anti(*l, *r) if len(l) == 2 else 0

    doubles = [excite(x, REF) for x in exc]
    m = len(doubles)
    b = np.array([s*entry(d, REF) for s, d in doubles], dtype=object)
    a = np.array([[s*t*entry(d, e) for t, e in doubles] for s, d in doubles], dtype=object)
    a -= entry(REF, REF)*np.eye(m, dtype=object)
    d2 = np.zeros((m, m, m), dtype=object)
    # Quadruples use sorted determinant orientation and complement order.
    quads = [tuple(p for p in range(12) if p not in d) for _, d in doubles]
    jump = np.zeros((m, m), dtype=object)
    for j, x in enumerate(exc):
        for k, (sk, dk) in enumerate(doubles):
            step = excite(x, dk)
            if step:
                sj, q = step
                jump[j, k] = sj*sk*(1 + quads.index(q))
                d2[:, j, k] = [s*sj*sk*entry(d, q) for s, d in doubles]
            d2[j, j, k] -= b[k]
            d2[k, j, k] -= b[j]
    assert np.array_equal(d2, d2.swapaxes(1, 2))
    assert set(map(abs, jump.flat)) == set(range(m+1))
    basis = [REF] + [d for _, d in doubles] + quads
    assert len(basis) == len(set(basis)) == 103 and m == 51
    return a, b[:, None], d2.reshape((m, m*m), order='F'), basis, jump


def original(name, n=51):
    text = (BASE/'CCN2TensorCert.lean').read_text()
    match = re.search(rf'def {name} : ZMat 51 {n} := unpack (\d+) !\[(.*?)\]', text, re.S)
    width = int(match[1])
    rows = [int(x, 16) for x in match[2].split(',')]
    assert len(rows) == 51

    def unpack(x):
        y = x % (1 << width)
        return (y//2)*(-1 if y % 2 else 1)

    return np.array([[unpack(x >> (j*width)) for j in range(n)] for x in rows], dtype=object)


def certificate(matrix, den, bound_num, bound_den):
    squares = sum(x*x for x in matrix.flat)
    assert squares*bound_den**2 <= (den*bound_num)**2
    return dict(sum_squares=squares, denominator=den, bound_num=bound_num, bound_den=bound_den)


def lean_tables(jump, raw, pa, pg, pre):
    for name, z in [('jump', jump), ('raw', raw), ('pa', pa), ('pg', pg), ('preGram', pre)]:
        width = max(abs(v).bit_length() for v in z.flat) + 1
        rows = [sum((2*abs(v) + (v < 0)) << (j*width) for j, v in enumerate(row)) for row in z]
        print(f'private def {name} : ZMat 51 51 := unpack {width} ![')
        print(',\n'.join('  '+hex(row) for row in rows)+']')
    pairs = [next((j, k) for (j, k), v in np.ndenumerate(jump) if abs(v) == q)
             for q in range(1, 52)]
    print('private def witness : Ix → Ix × Ix := ![')
    print(',\n'.join('  '+', '.join(map(str, pairs[j:j+6])) for j in range(0, 51, 6))+']')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-tables', action='store_true')
    args = parser.parse_args()
    stage5 = json.loads((BASE/'data/stage5_molecular_certs.json').read_text())['points'][3]
    exc = excitations()
    assert R == stage5['geometry_bohr'] and exc == stage5['excitations']
    h, g, energy = rhf()
    hi, gi, unique = quantize(h, g)
    a, b, d2, basis, jump = ccd(hi, gi, exc)
    p = original('P')
    sparse = [[int(i), int(j), d2[i, j]] for i, j in zip(*np.nonzero(d2))]
    assert len(sparse) == 4251
    raw = d2 @ d2.T
    pa, pg = p @ a, p @ raw
    pre = pg @ p.T
    cert = dict(A=certificate(a - original('A')*(D//S), D, 1, 10**6),
                b=certificate(b - original('b', 1)*(D//S), D, 1, 10**7),
                defect=certificate(S*D*np.eye(51, dtype=object) - pa, S*D, 1, 10**6),
                preconditioned=certificate(pre, (S*D)**2, 6, 1),
                gram_gap=certificate(pre - D**2*original('G2'), (S*D)**2, 2, 10**6))
    if args.lean_tables:
        lean_tables(jump, raw, pa, pg, pre)
        return
    for name, c in cert.items():
        print(name, math.sqrt(c['sum_squares'])/c['denominator'])
    data = dict(geometry_bohr=R, rhf_energy=energy, core=['1Ag', '1B1u', '2Ag', '2B1u'],
                irreps=['B2u', 'B3u', 'Ag', 'B2g', 'B3g', 'B1u'], characters=IR,
                phases=['px+px', 'py+py', '2s(-z)>0', 'py-py', 'px-px', '2s(-z)<0'],
                excitations=exc, basis=basis, denominator=D, h_diagonal_num=hi,
                g_order='p,q,r,s,(pq|rs) with p<=q, r<=s, (p,q)<=(r,s)', g_num=unique,
                d2_order='i,j+51*k,numerator', d2_sparse=sparse, raw_gram_den=D**2,
                stage5_den=S, stage5_gram_den=S**2, certificates=cert)
    target = BASE/'data/stage7_n2_active_mo.json'
    target.write_text(json.dumps(data, indent=2)+'\n')
    print(target.name, 'RHF', energy, 'basis', len(basis), 'd2 nonzero', len(sparse))


if __name__ == '__main__':
    main()
