"""BeH2 RHF in unnormalized SAOs, with the Stage 5 frozen-core convention.

The numerical comparisons use libcint only on the comparison side. The
integer bounds take WP-3 polynomial rows and their individual error budgets
as inputs. All norms in the integer checks are Euclidean or Frobenius.
"""
from __future__ import annotations

import itertools as it
import json
import math
import os
import sys
from fractions import Fraction as F
from functools import cache
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
from pyscf import scf, symm, lib
import stage5_beh2_n2_certs as stage5
import stage6_beh2_active_mo as stage6
import stage8_beh2_first_principles as wp3
from stage8_beh2_first_principles import D, Model, digits

lib.num_threads(1)
ROOT = Path(__file__).resolve().parents[1]
POINTS = (2.50, 2.62, 2.65, 2.70, 2.74, 2.825, 3., 3.15)
BLOCKS = (range(4), range(4, 6), range(6, 7))
PAIRS = [pair for b in BLOCKS for pair in it.combinations(b, 2)]
OCC, ACTIVE = [0, 1, 4], [1, 4, 2, 6]
PHASE = ((0, 0), (1, 1), (4, 4), (1, 2), (6, 6), (3, 3), (5, 5))
ONE, ZERO = Model.from_row([D]), Model.from_row([0])
R, INNER, RATE = F(1, 2500), F(105, 10**9), F(1, 4)


def coord(z):
    return (z-2.825)/.327


def expand(table, shape, values, zero):
    a = np.full(shape, None, dtype=object)
    a.fill(zero)
    for row in table:
        i, j, *rest = row['indices']
        v = values(row)
        if not rest:
            a[i, j] = a[j, i] = v
        else:
            k, l = rest
            for p, q in ((i, j), (j, i)):
                for r, s in ((k, l), (l, k)):
                    a[p, q, r, s] = a[r, s, p, q] = v
    return a


def fock(c, h, g):
    d = c[:, OCC]@c[:, OCC].T
    f = h + 2*np.einsum('pqrs,rs->pq', g, d) - np.einsum('prsq,rs->pq', g, d)
    return c.T@f@c


def orbitals(s, h, g):
    """Fixed occupations even when a virtual level crosses another irrep."""
    x = np.linalg.inv(np.linalg.cholesky(s).T)
    d = np.zeros_like(h)
    for _ in range(500):
        f = h + 2*np.einsum('pqrs,rs->pq', g, d) - np.einsum('prsq,rs->pq', g, d)
        q = np.zeros_like(h)
        for b in BLOCKS:
            xb = x[:, b]
            q[np.ix_(b, b)] = np.linalg.eigh(xb.T@f@xb)[1]
        c = x@q
        new = c[:, OCC]@c[:, OCC].T
        if np.linalg.norm(new-d) < 3e-15:
            break
        d = .5*(new+d)
    else:
        raise ArithmeticError("SCF iteration")
    for i, j in PHASE:
        assert abs(c[i, j]) > .05
        q[:, j] *= np.sign(c[i, j])
    f = fock(x@q, h, g)
    assert max(abs(f[i, j]) for i, j in PAIRS) < 2e-14
    assert np.all(np.diff(f.diagonal()[[0]+ACTIVE]) > .05)
    return x, q


def active(c, h, g):
    u = c[:, [0]+ACTIVE]
    v = np.einsum('ia,jb,kc,ld,ijkl->abcd', u, u, u, u, g, optimize=True)
    return (u.T@h@u+2*v[:, :, 0, 0]-v[:, 0, 0, :])[1:, 1:], v[1:, 1:, 1:, 1:]


@cache
def integrals(z):
    @cache
    def aux(m, t):
        return math.exp(-t) if m == -1 else float(wp3.hyp1f1(m+.5, m+1.5, -t)/(2*m+1))
    _, _, sao = wp3.engine(z, float, math.sqrt, math.pi, aux)
    one = [dict(indices=k, v=sao(k)) for k in wp3.CORE]
    s = expand(one, (7, 7), lambda r: r['v'][0], 0.)
    h = expand(one, (7, 7), lambda r: sum(r['v'][1:]), 0.)
    g = expand([dict(indices=k) for k in wp3.ERI], (7,)*4,
               lambda r: sao(r['indices'])[0], 0.)
    return tuple(a.astype(float) for a in (s, h, g))


def pyscf_check(z):
    y = 2.54-.46*z
    basis = {el: [[int(sh.endswith('p')), *rows] for sh, rows in shells.items()]
             for el, shells in stage5.STO3G_TABLES.items()}
    mol = stage5.gto.M(atom=[('Be', (0, 0, 0)), ('H', (0, y, z)), ('H', (0, -y, z))],
                       unit='Bohr', basis=basis, symmetry='C2v', verbose=0)
    mf = scf.RHF(mol)
    mf.chkfile = None
    mf.irrep_nelec = {'A1': 4, 'B2': 2}
    mf.conv_tol, mf.conv_tol_grad = 1e-14, 1e-13
    mf.max_cycle = 300
    mf.kernel()
    assert mf.converged
    c = mf.mo_coeff.copy()
    names = list(symm.label_orb_symm(mol, mol.irrep_name, mol.symm_orb, c))
    assert names[0:5] == ['A1', 'A1', 'B2', 'A1', 'B1']
    for j, i in enumerate((1, 3, 1, 2), 1):
        assert abs(c[i, j]) > .2
        c[:, j] *= np.sign(c[i, j])
    ht, gt, _ = stage5.build_active_space_spinorb(
        mf.get_hcore(), mol.intor('int2e'), c, [0], [1, 2, 3, 4])
    # Opposite spins remove the exchange term in the spin tensor.
    refh = ht[::2, ::2]
    refg = gt[::2, 1::2, ::2, 1::2].transpose(0, 2, 1, 3)
    s, h, g = integrals(z)
    x, q = orbitals(s, h, g)
    a, b = active(x@q, h, g)
    errh, errg = float(abs(a-refh).max()), float(abs(b-refg).max())
    print('PySCF', z, errh, errg, flush=True)
    assert max(errh, errg) < 1.e-11
    return dict(z=z, h_max=errh, g_max=errg, gradient=float(
        np.linalg.norm(mf.get_grad(mf.mo_coeff, mf.mo_occ))))


def fit_reference():
    nodes = np.polynomial.chebyshev.chebpts1(8)
    values = np.array([orbitals(*integrals(2.825+.327*t))[1] for t in nodes])
    coeff = np.linalg.solve(np.polynomial.polynomial.polyvander(nodes, 7),
                            values.reshape(8, -1)).reshape(8, 7, 7)
    return np.array([[[round(float(x)*D) for x in coeff[:, i, j]]
                      for j in range(7)] for i in range(7)], dtype=object)


def tm_array(shape, f):
    result = np.empty(shape, dtype=object)
    for idx in np.ndindex(shape):
        result[idx] = f(*idx)
    return result


def product(a, b):
    return ZERO if a == ZERO or b == ZERO else a*b


def dot(a, b):
    return sum((product(u, v) for u, v in zip(a, b, strict=True)), ZERO).fit(32)


def matmul(a, b):
    return tm_array((len(a), b.shape[1]), lambda i, j: dot(a[i], b[:, j]))


def rotate(g, c):
    for axis in range(g.ndim):
        t = g.swapaxes(0, axis)
        g = matmul(c.T, t.reshape(7, -1)).reshape(t.shape).swapaxes(0, axis)
    return g


def gs(poly):
    q = np.empty((7, 7), dtype=object)
    lower, roots = [], []
    for j in range(7):
        v = [Model.from_row(list(poly[i, j])) for i in range(7)]
        for k in range(j):
            a = dot(v, q[:, k])
            v = [(x-product(a, y)).fit(32) for x, y in zip(v, q[:, k])]
        norm2 = dot(v, v)
        lower.append(D-(ONE-norm2).radius())
        assert lower[-1]*100 > 81*D
        root = ONE
        for _ in range(4):
            root = (root*(ONE+ONE+ONE-norm2*root*root)*Model.from_row([D//2])).fit(32)
            root = root._replace(error=0)
        assert (ONE-root).radius()*10 < D
        # |1/sqrt(p)-q| <= |1-pq^2| once p >= .81 and q >= .9
        root = inflate(root, (ONE-norm2*root*root).radius())
        roots.append(list(digits(root.c)))
        for i in range(7):
            q[i, j] = (v[i]*root).fit(32) if wp3.IRREP[i] == wp3.IRREP[j] else ZERO
    return q, lower, roots


def bank():
    tables = json.loads((ROOT/'data/stage8_beh2_first_principles.json').read_text())
    assert tables['denominator'] == D
    env = tables['envelopes']
    def row(r):
        return Model.from_row(r['coeff'], max(r['radius_num'], r.get('replay_radius_num', 0)))
    h = expand(env['h1'], (7, 7), row, ZERO)
    g = expand(env['ERI'], (7,)*4, row, ZERO)
    x = np.empty((7, 7), dtype=object)
    x.fill(ZERO)
    # Preserve the high Taylor coefficients through the orthogonalization.
    z = wp3.lit(F(2825, 1000))+wp3.lit(F(327, 1000))*Model.from_row([0, D])
    _, _, sao = wp3.engine(z, wp3.lit, Model.sqrt, wp3.arb.pi(), wp3.taylor)
    full, _, _ = wp3.cholesky({k: sao(k)[0] for k in wp3.OVERLAP})
    for r in env['X']:
        k = tuple(r['indices'])
        assert wp3.compress(full[k])['coeff'] == r['coeff']
        x[k] = full[k].fit(32)
    return x, h, g


def inflate(v, radius):
    return v._replace(error=v.error+radius)


def cayley_bound(radius):
    # ||K||_2 <= ||K||_F = sqrt(2)*radius, ||(1+K)^(-1)|| <= 1.
    # Y=2(1+K)^(-1)-1 and dY=-2(1+K)^(-1)dK(1+K)^(-1).
    return tm_array((7, 7), lambda i, j:
        inflate(ONE if i == j else ZERO, math.ceil((4*radius**2 if i == j else 2*radius+4*radius**2)*D))
        if wp3.IRREP[i] == wp3.IRREP[j] and i != 6 else (ONE if i == j else ZERO))


def tangent(k):
    i, j = PAIRS[k]
    def entry(a, b):
        if wp3.IRREP[i] != wp3.IRREP[a] or wp3.IRREP[i] != wp3.IRREP[b]:
            return ZERO
        return Model.from_row([2*D*(int((a, b) == (j, i))-int((a, b) == (i, j)))],
                              math.ceil(6*R*D))
    return tm_array((7, 7), entry)


def potential(g, d):
    return tm_array((7, 7), lambda i, j: dot(
        (g[i, j]+g[i, j]-g[i, :, :, j]).flat, d.flat))


def jacobian(h, g):
    y = cayley_bound(R)
    u = y[:, OCC]
    f = h+potential(g, matmul(u, u.T))
    columns = []
    for k in range(7):
        dy = tangent(k)
        dd = matmul(dy[:, OCC], u.T)
        df = potential(g, dd+dd.T)
        term = matmul(dy.T, matmul(f, y))
        j = term+term.T+matmul(y.T, matmul(df, y))
        columns.append([j[i, l] for i, l in PAIRS])
    return tm_array((7, 7), lambda i, j: columns[j][i])


def mo_fock(h, g):
    return sum((g[:, :, i, i]+g[:, :, i, i]-g[:, i, i, :] for i in OCC), h)


def reduced(p):
    return wp3.compress(p)


def interval(p, l, u):
    """Absolute range bound by Horner on a dyadic subinterval of [-1,1]."""
    a = b = 0
    for c in reversed(list(digits(p.c))):
        corners = (a*l, a*u, b*l, b*u)
        a, b = c+math.floor(min(corners)), c+math.ceil(max(corners))
    return a-p.error, b+p.error


def magnitude(v):
    return max(map(abs, v))


def norm_up(vals):
    return math.isqrt(sum(int(v)**2 for v in vals))+1

def cheb_radius(p):
    # t^n = 2^-n sum_{j=0}^n binomial(n,j) T_{|n-2j|}(t)
    terms = [0]*p.n
    for n, c in enumerate(digits(p.c)):
        for j in range(n+1):
            terms[abs(n-2*j)] += c*math.comb(n, j) << (p.n-n)
    return p.error+((sum(map(abs, terms))+(1 << p.n)-1) >> p.n)


def patch_bounds(j, b):
    n = 8
    out = []
    for k in range(n):
        l, u = F(2*k-n, n)-F(1, 512), F(2*k+2-n, n)+F(1, 512)
        mid = float((l+u)/2)
        a = np.array([[np.polynomial.polynomial.polyval(mid, [v/D for v in digits(p.c)] or [0])
                       for p in row] for row in j])
        pn = stage5.ints(np.linalg.inv(a), 10**12)
        p = tm_array((7, 7), lambda i, j: wp3.fixed(F(pn[i, j], 10**12)))
        delta = matmul(p, j)
        for i in range(7):
            delta[i, i] -= ONE
        norm = np.array([[magnitude(interval(v, l, u)) for v in row] for row in delta],
                        dtype=object)
        res = [cheb_radius(dot(row, b)) for row in p]
        print(k, norm_up(res)/D, np.linalg.norm(norm.astype(float)/float(D), 2),
              norm_up(norm.flat)/D, flush=True)
        assert norm_up(res) <= (1-RATE)*INNER*D
        gram = np.eye(7, dtype=object)*math.floor(RATE*D)**2 - norm.T@norm
        den, low, diag = stage5.ldl(gram)
        out.append(dict(lo=str(l), hi=str(u), P=pn.tolist(), scale=10**12,
                        defect_entry_bounds=norm.tolist(), residual_bounds=res,
                        LDL=dict(den=den, L=low.tolist(), D=diag.tolist())))
    return out

def qr_data(poly):
    env = json.loads((ROOT/'data/stage8_beh2_first_principles.json').read_text())
    q = tm_array((7, 7), lambda i, j: Model.from_row(list(poly[i, j])))
    gram = matmul(q.T, q)
    xm = np.empty((7, 7), dtype=object)
    xm.fill(ZERO)
    for row in env['envelopes']['X']:
        xm[tuple(row['indices'])] = Model.from_row(row['coeff'])
    cm = matmul(xm, q)
    qr, cp = [], []
    for i, j in np.ndindex((7, 7)):
        p = gram[i, j]-(ONE if i == j else ZERO)
        qr.append(dict(indices=[i, j], **reduced(p)))
        cp.append(dict(indices=[i, j], **reduced(cm[i, j])))
    return qr, cp


def encode(row):
    assert all(-2**79 <= x < 2**79 for x in row)
    return hex(sum((x+2**79) << (80*i) for i, x in enumerate(row)))


def lean_data(poly):
    def entry(row):
        if not any(row):
            return 'Bank.zeroEnv'
        return '⟨Bank.readRow '+encode(row)+', []⟩'
    def grid(name, typ, vals):
        return ('def '+name+' : AO → AO → '+typ+' := ![\n  '+
                ',\n  '.join('!['+', '.join(vals[i:i+7])+']' for i in range(0, 49, 7))+']\n')
    qr, cp = qr_data(poly)
    digits9 = [(r['radius_num']*10**9)//D+1 for r in qr]
    assert norm_up(digits9) <= 120
    extra = grid("gramQuot", 'List ℤ', [('Bank.readRow '+encode(r['chebyshev_quotient']))
                 if any(r['chebyshev_quotient']) else '[]' for r in qr])
    extra += grid("gramRadius", 'ℤ', list(map(str, digits9)))
    extra += grid("cEnv", 'PolyEnv', ['Bank.unpack '+encode(r['coeff'])+' '+encode(
        r['chebyshev_quotient']) if any(r['coeff']) else 'Bank.zeroEnv' for r in cp])
    return ('def qEnv : AO → AO → PolyEnv := ![\n  '+
            ',\n  '.join('!['+', '.join(map(entry, row))+']' for row in poly)+']\n'+extra)

def active_data(poly, cert):
    """Second set of rows for kernel replay with WP-3's uniform budgets."""
    x, _, _ = bank()
    q = tm_array((7, 7), lambda i, j: Model.from_row(list(poly[i, j])))
    basis = matmul(x, q)
    def co(v):
        return (list(digits(v.c))+[0]*16)[:16]
    basis_rows = [co(v) for v in basis.flat]
    assert max(v.fit(16).error for v in basis.flat)*10**9 <= D
    def grid(name, typ, vals):
        return ('def '+name+' : AO → AO → '+typ+' := ![\n  '+
                ',\n  '.join('!['+', '.join(vals[i:i+7])+']' for i in range(0, 49, 7))+']\n')
    rows = grid('basisRows', 'List ℤ', ['Bank.readRow '+encode(r[:8])+' ++ Bank.readRow '+
        encode(r[8:]) if any(r) else '[]' for r in basis_rows])
    # Retain the constant-through-seventh coefficients used in the PySCF audit.
    # The Qpoly transform has different high-degree terms before the small rotation.
    b = tm_array((7, 7), lambda i, j: Model.from_row(basis_rows[7*i+j]))
    _, h, g = bank()
    h, g = rotate(h, b), rotate(g, b)
    h = h+g[:, :, 0, 0]+g[:, :, 0, 0]-g[:, 0, 0, :]
    for tag, tensor in [('h', h), ('g', g)]:
        table = cert[tag]
        lines = []
        for r in table:
            value = tensor[tuple(ACTIVE[i] for i in r['indices'])]
            r['kernel_quotient'] = reduced(value)['chebyshev_quotient']
            lines.append('Bank.unpack '+encode(r['coeff'])+' '+encode(r['kernel_quotient']))
        rows += ('def '+tag+'Data : Fin '+str(len(table))+' → PolyEnv := ![\n  '+
                 ',\n  '.join(lines)+']\n')
        keys = [('('+','.join(map(str, r['indices']))+')') for r in table]
        rows += ('def '+tag+'Keys : Fin '+str(len(table))+' → '+
                 ('Orb × Orb' if tag == 'h' else 'Orb × Orb × Orb × Orb')+
                 ' := !['+', '.join(keys)+']\n')
    return rows


def certificate(poly):
    q, lower, roots = gs(poly)
    x, h, g = bank()
    c = matmul(x, q)
    hm, gm = rotate(h, c), rotate(g, c)
    f = mo_fock(hm, gm)
    patches = patch_bounds(jacobian(hm, gm), [f[i, j] for i, j in PAIRS])
    assert F(patches[0]['lo']) < -1 and F(patches[-1]['hi']) > 1
    assert all(F(a['hi']) > F(b['lo']) for a, b in zip(patches, patches[1:]))
    y = cayley_bound(INNER)
    cs = matmul(c, y)
    a, b = rotate(hm, y), rotate(gm, y)
    fs = mo_fock(a, b)
    a = a+b[:, :, 0, 0]+b[:, :, 0, 0]-b[:, 0, 0, :]
    phases = [interval(cs[i, j], F(-1), F(1))[0] for i, j in PHASE]
    levels = [0]+ACTIVE
    gaps = [interval(fs[j, j]-fs[i, i], F(-1), F(1))[0] for i, j in zip(levels, ACTIVE)]
    print('phase', [p/D for p in phases], 'gap', [p/D for p in gaps])
    assert min(phases) > 0 and min(gaps) > 0
    def rows(t, keys):
        return [dict(indices=k, **reduced(t[k])) for k in keys]
    pairs = list(it.combinations_with_replacement(range(4), 2))
    def char(p):
        return stage6.IR[p[0]] ^ stage6.IR[p[1]]
    hh = rows(a[np.ix_(ACTIVE, ACTIVE)], [p for p in pairs if not char(p)])
    gg = rows(b[np.ix_(*([ACTIVE]*4))], [p+r for p, r in
             it.combinations_with_replacement(pairs, 2) if char(p) == char(r)])
    cc = rows(cs, list(np.ndindex((7, 7))))
    cr = norm_up([v['radius_num'] for v in cc])
    print('C', cr/D, 'h', len(hh), max(v['radius'] for v in hh),
          'g', len(gg), max(v['radius'] for v in gg))
    assert cr*10**6 <= 3*D
    assert max(v['radius_num'] for v in hh+gg)*10**6 <= 2*D
    return dict(gs_squared_lower=lower, gs_inverse_roots=roots, patches=patches,
                phase_lower=phases, energy_gap_lower=gaps, orbital_frobenius_upper=cr,
                C=cc, h=hh, g=gg)


def evaluate(rows, t):
    return np.polynomial.polynomial.polyval(t, [v/D for v in rows['coeff']])


def check_centers(cert):
    data = json.loads((ROOT/'data/stage5_molecular_certs.json').read_text())['cover']
    out = []
    for i, cell in enumerate(data['cells']):
        z = cell['center_z']/data['parameter_scale']
        amp = np.array(cell['center'])/data['center_scale']
        t = coord(z)
        val = lambda r: evaluate(r, t)
        he = expand(cert['h'], (4,)*2, val, 0.).astype(float)
        ge = expand(cert['g'], (4,)*4, val, 0.).astype(float)
        s, h, g = integrals(z)
        x, q = orbitals(s, h, g)
        ha, ga = active(x@q, h, g)
        for rows, exact in [(cert['h'], ha), (cert['g'], ga), (cert['C'], x@q)]:
            for row in rows:
                assert abs(exact[row['indices']]-val(row)) <= row['radius']+1.e-13
        errh, errg = float(abs(ha-he).max()), float(abs(ga-ge).max())
        assert max(errh, errg) < 2e-6
        def residual(a, b):
            return stage5.shifted(stage6.raw(a, b), amp)[0]
        exact = residual(ha, ga)
        estimate = residual(he, ge)
        base = stage5.shifted(stage5.tensors(z)[0], amp)[0]
        assert np.linalg.norm(exact-base) < 1.e-8
        assert np.linalg.norm(estimate-base) < 2.e-6
        out.append(dict(index=i, z=z, center_num=cell['center'], h_max=errh, g_max=errg,
                        stage5_residual=base.tolist(), polynomial_residual=estimate.tolist(),
                        exact_difference=float(np.linalg.norm(exact-base)),
                        polynomial_difference=float(np.linalg.norm(estimate-base))))
    assert len(out) == 30
    print('centers', len(out), max(r['polynomial_difference'] for r in out))
    return out



def uniform_integrals():
    env = json.loads((ROOT/'data/stage8_beh2_first_principles.json').read_text())['envelopes']
    def r(k):
        return Model.from_row(k['coeff'],D//10**7+1)
    h = expand(env['h1'], (7,7),r,Model.from_row([],D//10**7+1))
    g = expand(env['ERI'], (7,)*4,r,Model.from_row([],D//10**7+1))
    return h, g


def transform(t, m):
    for ax in reversed(range(t.ndim)):
        moved = t.swapaxes(0,ax)
        v = moved.reshape(7,-1)
        t = tm_array(v.shape, lambda i,j: sum(
            (m[k,i]*v[k,j] for k in range(7) if wp3.IRREP[k]==wp3.IRREP[i]),
            ZERO)).reshape(moved.shape).swapaxes(0,ax)
    return t


def matrix_literal(rows):
    return '![\n  '+',\n  '.join('!['+', '.join(map(str,r))+']' for r in rows)+']'


def patch_data(poly, patches):
    """Supply polynomial witnesses for C(z,0) and for P times its residual."""
    x, _, _ = bank()
    q = tm_array((7, 7), lambda i, j: Model.from_row(list(poly[i, j])))
    gram = matmul(q.T, q)
    # First-order inverse of the triangular factor. The Lean proof includes
    # the second-order error, so only the polynomial center is needed here.
    def correction(i, j):
        if i == j:
            return ONE - (gram[i, j]-ONE)*wp3.fixed(F(1,2))
        return -gram[i, j] if i < j else ZERO
    base = matmul(matmul(x, q), tm_array((7, 7), correction))
    c = tm_array((7, 7), lambda i,j: Model.from_row(list(digits(base[i,j].c))[:20])
                 if wp3.IRREP[i] == wp3.IRREP[j] else ZERO)
    def chunks(v):
        values = list(digits(v.c))
        return ' ++ '.join('Bank.readRow '+encode((values[i:i+8]+[0]*8)[:8])
                           for i in range(0, len(values), 8)) or '[]'
    env = json.loads((ROOT/'data/stage8_beh2_first_principles.json').read_text())['envelopes']
    t8 = Model.from_row([D,0,-32*D,0,160*D,0,-256*D,0,128*D])
    def restore(v):
        return Model.from_row(v['coeff']) + Model.from_row(v['chebyshev_quotient'])*t8
    h = expand(env['h1'], (7, 7), restore, ZERO)
    g = expand(env['ERI'], (7,)*4, restore, ZERO)
    f = matmul(matmul(c.T, h + potential(g, matmul(c[:,OCC],c[:,OCC].T))), c)
    b = [f[i,j] for i,j in PAIRS]
    def quotient(row):
        v = dot([wp3.fixed(F(k,10**12)) for k in row], b)
        return 'Bank.readRow '+encode(reduced(v)['chebyshev_quotient'])
    return ('def refRows : AO → AO → List ℤ := '+
            matrix_literal([[chunks(v) for v in row] for row in c])+
            '\n\ndef pinv : Fin 8 → AO → AO → ℤ := ![\n  '+
            ',\n  '.join(matrix_literal(p['P']) for p in patches)+']'+
            '\n\ndef innerQuot : Fin 8 → AO → List ℤ := '+
            matrix_literal([[quotient(row) for row in p['P']] for p in patches])+'\n')


def jacobian_data(orbitals):
    """Propose degree-seven enclosures for the seven Cayley derivatives.

    The seven Lean column proofs check these against the differentiated
    Fock operator before any of the patch checks uses them.
    """
    h, g = uniform_integrals()
    c = tm_array((7,7), lambda i,j: Model.from_row(orbitals[7*i+j]['coeff'],3*D//10**6+1))
    half = wp3.fixed(F(1,2))
    kernel = tm_array(g.shape, lambda i,j,k,l: g[i,j,k,l] - g[i,k,l,j]*half)
    def tight(t):
        return tm_array(t.shape, lambda *k: t[k]._replace(mass=sum(map(abs,digits(t[k].c)))))
    h, g = (tight(transform(t,c)) for t in (h,kernel))
    y = tm_array((7,7), lambda i,j: inflate(ONE if i==j else ZERO,3*D//2500+1)
                 if wp3.IRREP[i]==wp3.IRREP[j] else ZERO)
    u = tm_array(y.shape, lambda i,j: y[i,j]+(ONE if i==j else ZERO))
    def field(d):
        return tm_array(h.shape, lambda i,j: sum(
            (g[i,j,k,l]*d[k,l] for k,l in np.ndindex(7,7)
             if wp3.IRREP[k]==wp3.IRREP[l]), ZERO))
    def double(t):
        return tm_array(t.shape, lambda *k: t[k]*wp3.fixed(2))
    f = tight(h+field(tight(double(y[:,OCC] @ y[:,OCC].T))))
    columns = []
    for a,b in PAIRS:
        v = tm_array(y.shape,lambda i,j: half*(u[i,b]*u[a,j]-u[i,a]*u[b,j]))
        d = v[:,OCC] @ y[:,OCC].T
        df = field(double(d+d.T))
        j = (v.T @ f + y.T @ df) @ y + y.T @ f @ v
        columns.append([j[i,k] for i,k in PAIRS])
    rows = list(zip(*columns))
    def row(v):
        return 'Bank.readRow '+encode((list(digits(v.c))+[0]*8)[:8])
    return ('def jacRows : AO → AO → List ℤ := '+
            matrix_literal([[row(v) for v in r] for r in rows])+
            '\n\ndef jacError : AO → AO → ℤ := '+
            matrix_literal([[v.fit(8).error*10**6//D+2 for v in r] for r in rows])+'\n')


def replay_mo(poly, bounds):
    """Replay the packed TM operations without evaluating in floating point."""
    x, _, _ = bank()
    q = tm_array((7, 7), lambda i, j: Model.from_row(list(poly[i, j])))
    b = matmul(x, q)
    def row(i,j):
        p = b[i,j].fit(16)
        assert p.error <= D//10**9
        return Model.from_row((list(digits(p.c))+[0]*16)[:16], D//10**9)
    basis = tm_array((7,7),row)
    rot = tm_array((7,7), lambda i,j: Model.from_row([D if i==j else 0],
        (152 if i==j else 362)*D//10**9+1))
    h, g = uniform_integrals()
    def reference(t):
        p = transform(t,basis)
        return tm_array(p.shape, lambda *k: p[k]._replace(mass=sum(map(abs,digits(p[k].c)))))
    ht, gt = [transform(reference(t),rot) for t in (h,g)]
    for name in ['h','g']:
        for item in bounds[name]:
            key = tuple(ACTIVE[i] for i in item['indices'])
            if name=='g':
                v=gt[key]
            else:
                i,j=key
                v=ht[i,j]+wp3.fixed(2)*gt[i,j,0,0]-gt[i,0,0,j]
            quo=Model.from_row(item['kernel_quotient'])
            rest=v-Model.from_row(item['coeff'])-quo*Model.from_row([D,0,-32*D,0,160*D,0,-256*D,0,128*D])
            assert rest.mass < wp3.H
            item['kernel_radius_num']=rest.radius()+quo.mass
            assert item['kernel_radius_num']*10**6<=5*D, (key,item['kernel_radius_num']/D)
        print('kernel model',name,max(item['kernel_radius_num']/D for item in bounds[name]))


def main():
    poly = fit_reference()
    cert = certificate(poly)
    active_rows = active_data(poly, cert)
    replay_mo(poly, cert)
    checks = [pyscf_check(z) for z in POINTS]
    centers = check_centers(cert)
    data = dict(pyscf=wp3.pyscf.__version__, denominator=D, coordinate='(1000*z-2825)/327',
                interval_millibohr=[2498, 3152], pairs=PAIRS, occupied=OCC, active=ACTIVE,
                phase_indices=PHASE, qpoly=poly.tolist(), orbital_polynomial=qr_data(poly)[1],
                inner=str(INNER), outer=str(R),
                rate=str(RATE), audit=checks, centers=centers,
                inputs='WP-3 individual h1 and ERI radii, full Cholesky Taylor models',
                bounds=cert)
    (ROOT/'data/stage8_beh2_rhf_branch.json').write_text(json.dumps(data, indent=2)+'\n')
    if '--emit-lean' in sys.argv:
        sections = [
            ('CCBeH2RHFCore', '-- BEGIN REFERENCE\n', '-- END REFERENCE', lean_data(poly)),
            ('CCBeH2ActiveMOEnvelopesData', '-- BEGIN ACTIVE\n', '-- END ACTIVE', active_rows),
            ('CCBeH2RHFReference', '-- BEGIN PATCH DATA\n', '-- END PATCH DATA',
             patch_data(poly, cert['patches'])),
            ('CCBeH2RHFJacobianModel', '-- Low-degree representatives of the directional derivatives.\n',
             '\ndef jacBudget ', jacobian_data(data['orbital_polynomial'])),
        ]
        for module, start, end, rows in sections:
            path = ROOT/(module+'.lean')
            head, body = path.read_text().split(start)
            old, tail = body.split(end)
            if old != rows:
                path.write_text(head+start+rows+end+tail)


if __name__ == '__main__':
    main()
