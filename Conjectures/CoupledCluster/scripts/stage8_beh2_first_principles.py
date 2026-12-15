"""BeH2 insertion. Audit the Cartesian s,p integrals against libcint and
generate signed fixed-point Taylor models in s = (z - 2.825)/0.327.
The extra 0.001 on both sides covers the open differentiability domain.
"""
from __future__ import annotations

import os
import sys
for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

import json
import math
import itertools as it
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from typing import NamedTuple

import numpy as np
import pyscf
from pyscf import gto
from scipy.special import hyp1f1
from w46_real_molecules_benchmark import STO3G_TABLES

ROOT = Path(__file__).resolve().parents[1]
TABLE = [STO3G_TABLES[e][sh] for e, sh in
         [('Be', '1s'), ('Be', '2s'), ('Be', '2p'), ('H', '1s')]]
SHELL = (0, 1, 2, 2, 2, 3, 3)
AXIS = (0, 0, 1, 2, 3, 0, 0)
IRREP = (0, 0, 0, 0, 1, 1, 2)
SAO = ('Be1s', 'Be2s', 'Be2pz', 'H1+H2', 'Be2py', 'H1-H2', 'Be2px')
A = np.zeros((7, 7))
A[[0, 1, 4, 5, 6, 3, 5, 6, 2], [0, 1, 2, 3, 3, 4, 5, 5, 6]] = [1]*7+[-1, 1]
PAIRS = list(it.combinations_with_replacement(range(7), 2))
QUADS = [p+q for p, q in it.combinations_with_replacement(PAIRS, 2)]
CHANNELS = ('ovlp', 'kin', 'nuc', 'eri')
GRID = (2.499, 2.50, 2.70, 2.74, 2.825, 3.00, 3.15, 3.151)


def allowed(key):
    a, b, *rest = key
    if not rest:
        return IRREP[a] == IRREP[b]
    c, d = rest
    return (IRREP[a] ^ IRREP[b] == IRREP[c] ^ IRREP[d] and
            (3 in key or 5 in key or key.count(2) % 2 == 0))


OVERLAP = [k for k in PAIRS if allowed(k) and k not in ((0, 2), (1, 2))]
CORE = [k for k in PAIRS if allowed(k)]
ERI = [k for k in QUADS if allowed(k)]
assert (len(OVERLAP), len(CORE), len(ERI)) == (12, 14, 138)


class Pair(NamedTuple):
    width: object
    mu: object
    dist: object
    P: tuple
    weight: object
    axes: tuple


def engine(z, literal, sqrt, pi, aux):
    zero = literal(0)
    y = literal(Q(254, 100)) - literal(Q(46, 100))*z
    be, h, h2 = (0, 0, 0, 0), (0, 0, 1, 1), (0, 0, -1, 1)
    def pos(U, i):
        return literal(U[i])*(y if i == 2 else z) if U[i] else zero

    @cache
    def dist2(w, u, v):
        a, b = w*(u[2]-v[2])**2, w*(u[3]-v[3])**2
        return (literal(a)*(y*y) if a else zero)+(literal(b)*(z*z) if b else zero)

    sites = (be,)*5 + (h, h2)
    table = [[(Q(str(a)), Q(str(w))) for a, w in shell] for shell in TABLE]

    @cache
    def pref(i, j, k, l):
        a, c = table[i][k]
        b, d = table[j][l]
        t = 4*a*b/(a+b)**2
        v = literal(c*d)*sqrt(sqrt(literal(t**3)))
        if i == 2:
            v = v*sqrt(literal(4*a))
        if j == 2:
            v = v*sqrt(literal(4*b))
        return v

    @cache
    def norm(i):
        s = zero
        for k, l in it.product(range(3), repeat=2):
            v = pref(i, i, k, l)
            if i == 2:
                v = v*literal(1/(2*(table[i][k][0]+table[i][l][0])))
            s = s+v
        return 1 / sqrt(s)

    @cache
    def pair(a, b, i, j):
        u, v = SHELL[a], SHELL[b]
        x, _ = table[u][i]
        w, _ = table[v][j]
        p = x+w
        mu = x*w/p
        P = tuple((x*s+w*t)/p for s, t in zip(sites[a], sites[b]))
        dist = dist2(mu, sites[a], sites[b])
        factor = pref(u, v, i, j)*norm(u)*norm(v)*aux(-1, dist)
        return Pair(p, mu, dist, P, factor, tuple(t for t in (AXIS[a], AXIS[b]) if t))

    @cache
    def coulomb_factor(rho):
        return literal(2)*sqrt(literal(rho)/pi)

    @cache
    def coulomb(p, q, P, R, left, right):
        # q=None denotes a point charge. Every p orbital is on Be.
        rho = p*q/(p+q) if q else p
        h1 = literal(rho/p)
        h2 = literal(rho/q if q else 0)
        arg = dist2(rho, P, R)
        f = [aux(m, arg) for m in range(len(left)+len(right)+1)]
        inv1 = literal(1/(2*p))
        inv2 = literal(1/(2*q) if q else 0)
        cross = h2*inv1
        # Vertical Cartesian recurrence. Empty list gives the Boys seed.
        @cache
        def os_rec(m, legs):
            if not legs:
                return f[m]
            (side, axis), tail = legs[0], legs[1:]
            U, V, h, inv = (R, P, h2, inv2) if side else (P, R, h1, inv1)
            value = pos(U, axis)*os_rec(m, tail)+h*(pos(V, axis)-pos(U, axis))*os_rec(m+1, tail)
            for t, (other, index) in enumerate(tail):
                if index != axis:
                    continue
                rem = tail[:t]+tail[t+1:]
                value += (inv*(os_rec(m, rem)-h*os_rec(m+1, rem)) if other == side
                          else cross*os_rec(m+1, rem))
            return value
        legs = tuple((0, a) for a in left)+tuple((1, a) for a in right)
        return coulomb_factor(rho)*os_rec(0, legs)

    @cache
    def one(a, b):
        s = t = v = zero
        for i, j in it.product(range(3), repeat=2):
            p, mu, arg, P, w, axes = pair(a, b, i, j)
            if len(axes) == 0:
                ov = w
            elif len(axes) == 1:
                ov = w*pos(P, axes[0])
            else:
                ov = w*literal(1/(2*p) if axes[0] == axes[1] else 0)
            s += ov
            t += ov*literal(mu)*(literal(5 if axes else 3)-literal(2)*arg)
            v -= w*(literal(4)*coulomb(p, None, P, be, axes, ()) +
                    coulomb(p, None, P, h, axes, ()) + coulomb(p, None, P, h2, axes, ()))
        return s, t, v

    @cache
    def two(a, b, c, d):
        g = zero
        for i, j, k, l in it.product(range(3), repeat=4):
            x, w = pair(a, b, i, j), pair(c, d, k, l)
            g += x.weight*w.weight*coulomb(x.width, w.width, x.P, w.P, x.axes, w.axes)
        return g

    def sao(key):
        val = [zero] * (1 if len(key) == 4 else 3)
        for indices in it.product(*(np.flatnonzero(A[:, k]) for k in key)):
            sign = int(math.prod(A[i, k] for i, k in zip(indices, key)))
            if len(key) == 4:
                (a, b), (c, d) = sorted([sorted(indices[:2]), sorted(indices[2:])])
                terms = (two(a, b, c, d),)
            else:
                terms = one(*sorted(indices))
            val = [s+t if sign > 0 else s-t for s, t in zip(val, terms)]
        return val
    return one, two, sao


def transform(M):
    if M.ndim == 2:
        return A.T@M@A
    return np.einsum('ia,jb,kc,ld,ijkl->abcd', A, A, A, A, M, optimize=True)


def audit(z):
    y = 2.54-.46*z
    basis = {el: [[int(sh.endswith('p')), *rows] for sh, rows in shells.items()]
             for el, shells in STO3G_TABLES.items() if el in ('Be', 'H')}
    mol = gto.M(atom=[('Be', (0, 0, 0)), ('H', (0, y, z)), ('H', (0, -y, z))],
                unit='Bohr', basis=basis, symmetry='C2v', verbose=0)
    ref = [mol.intor(name) for name in ('int1e_ovlp', 'int1e_kin', 'int1e_nuc', 'int2e')]

    @cache
    def aux(m, t):
        if m == -1:
            return math.exp(-t)
        if t == 0:
            return 1/(2*m+1)
        return float(hyp1f1(m+.5, m+1.5, -t)/(2*m+1))

    one, two, sao = engine(z, float, math.sqrt, math.pi, aux)
    ao = [np.zeros_like(u) for u in ref]
    for i, j in PAIRS:
        for M, v in zip(ao, one(i, j)):
            M[i, j] = M[j, i] = v
    for i, j, k, l in QUADS:
        u = two(i, j, k, l)
        for a, b in ((i, j), (j, i)):
            for c, d in ((k, l), (l, k)):
                ao[3][a, b, c, d] = ao[3][c, d, a, b] = u
    direct = list(map(transform, ao))
    for key in CORE+ERI:
        for a, b in zip(sao(key), [f[key] for f in (direct[3:] if len(key) == 4 else direct[:3])]):
            assert abs(a-b) < 1.e-12
    S, T, V, G = direct
    for keys, keep, M in ((PAIRS, OVERLAP, S), (PAIRS, CORE, T+V), (QUADS, ERI, G)):
        assert [k for k in keys if abs(M[k]) > 1.e-12] == keep
    result = {'z': z}
    for tag, own, reference in [('AO', ao, ref), ('SAO', direct, list(map(transform, ref)))]:
        errors = {label: float(abs(a-b).max()) for label, a, b in zip(CHANNELS, own, reference)}
        assert max(errors.values()) < 1.e-12, errors
        result[tag] = errors
    X = np.linalg.inv(np.linalg.cholesky(S).T)
    result['metric_error'] = float(abs(X.T@S@X-np.eye(7)).max())
    print(z, result['AO'], result['SAO'], flush=True)
    return result, (S, T+V, G, X)

# Arb is used only for the scalar constants (including the Taylor coefficients
# at the expansion point). Products of polynomials use exact integer packing.
from flint import arb, ctx
ctx.prec = 224
D = 1 << 72
B = 1 << 192
H = B//2


@cache
def mask(n):
    return ((B**n-1)//(B-1))*(D-1), ((B**n-1)//(B-1))*H


def digits(c):
    while c:
        rem = (c+H) % B-H
        yield rem
        c = (c-rem)//B


def packed(coeff):
    return sum(v << (192*i) for i, v in enumerate(coeff))


class Model(NamedTuple):
    n: int
    c: int
    mass: int
    error: int

    @staticmethod
    def from_ball(v):
        a = int((v*D).lower().floor().unique_fmpz())
        b = int((v*D).upper().ceil().unique_fmpz())
        return Model(1, a, abs(a), b-a)

    @staticmethod
    def from_row(row, err=0):
        return Model(len(row), packed(row), sum(map(abs, row)), err)

    def __add__(self, other):
        return Model(max(self.n, other.n), self.c+other.c, self.mass+other.mass,
                     self.error+other.error)

    def __neg__(self):
        return Model(self.n, -self.c, self.mass, self.error)

    def __sub__(self, other):
        return self+(-other)

    def __mul__(self, other):
        n = self.n+other.n
        prod = self.c*other.c
        m = self.mass*other.mass
        assert m < H
        low, shift = mask(n)
        c = (prod-((prod+shift) & low))//D
        e = self.error*(other.mass+other.error)+self.mass*other.error
        return Model(n, c, m//D+n, e//D+1+n)

    def __rtruediv__(self, numerator):
        assert numerator == 1
        return Model.from_ball(1/self.as_ball())

    def __truediv__(self, denominator):
        return Model.from_ball(self.as_ball()/denominator)

    def as_ball(self):
        assert self.mass < H and abs(self.c) < H
        return arb(self.c, self.error)/D

    def sqrt(self):
        return Model.from_ball(self.as_ball().sqrt())

    def fit(self, n):
        row = list(digits(self.c))
        return Model.from_row(row[:n], self.error + sum(map(abs, row[n:])))

    def radius(self):
        return self.error+sum(map(abs, digits(self.c)))


@cache
def lit(r):
    v = Q(r)
    return Model.from_ball(arb(v.numerator)/v.denominator)


@cache
def seed(m, a):
    if m == -1:
        return arb(-a).exp()
    if a == 0:
        return arb(1)/(2*m+1)
    u = arb(m)+arb(1)/2
    return arb(-a).hypgeom_1f1(u, u+1)/(2*m+1)


@cache
def series(m, a, b):
    length = 22 if a < 4 else 30
    terms = [Model.from_ball(seed(-1 if m < 0 else m+i, a)*b**i/math.factorial(i))
             for i in range(length)]
    high = Model.from_ball(seed(m, a-b))
    tail = high.c+high.error-sum(t.c for t in terms)
    assert tail >= 0
    return terms, tail


SERIES_GRID = ((3, 2, 2),
               (7, 5, 4),
               (11, 9, 5),
               (16, 14, 7),
               (23, 20, 9),
               (32, 28, 13),
               (44, 39, 17),
               (62, 55, 24),
               (89, 78, 34),
               (125, 110, 49),
               (177, 155, 69),
               (249, 219, 97),
               (349, 307, 137),
               (492, 433, 191),
               (1000, 600, 264))


@cache
def taylor(m, arg):
    if arg == lit(0):
        return Model.from_ball(seed(m, 0))
    t = ((arg.c+H) % B-H)//D
    a, b = next((a, b) for bound, a, b in SERIES_GRID if t < bound)
    u = ((lit(a)-arg)*lit(Q(1, b))).fit(3)
    assert u.mass+u.error <= D, (m, a, b, list(digits(arg.c)), u)
    terms, tail = series(m, a, b)
    out = lit(0)
    for v in reversed(terms):
        out = v+u*out
    return out._replace(error=out.error+tail)


def reciprocal_root(p):
    # The candidate may be computed approximately. Acceptance uses a residual
    # in the same fixed-point polynomial algebra and a positive lower bound.
    coeff = list(digits(p.c))
    assert coeff[0]-sum(map(abs, coeff[1:]))-p.error > D//2
    q = lit(1)
    for _ in range(7):
        q = (q*(lit(3)-p*q*q)*lit(Q(1, 2))).fit(18)
        q = q._replace(error=0)
    c = list(digits(q.c))
    assert c[0]-sum(map(abs, c[1:])) > D//2
    # p*(p^(-1/2)+q) >= p*q >= 1/4.
    return q._replace(error=4*(lit(1)-p*q*q).radius())


def cholesky(s):
    a, b, c, d, e, g, h = [s[k] for k in [(0, 1), (0, 3), (1, 3), (2, 3), (3, 3), (4, 5), (5, 5)]]
    t = lit(1)-a*a
    u = c-a*b
    w = u*(1/t)
    piv = (lit(1), t, lit(1), e-b*b-w*u-d*d, lit(1), h-g*g, lit(1))
    roots = [reciprocal_root(v) if j in (1, 3, 5) else lit(1) for j, v in enumerate(piv)]
    terms = {(i, i): v for i, v in enumerate(roots)}
    for i, j, v in [(0, 1, -a), (0, 3, a*w-b), (1, 3, -w), (2, 3, -d), (4, 5, -g)]:
        terms[i, j] = v*roots[j]
    lower = [((p.c+H) % B-H-sum(map(abs, list(digits(p.c))[1:]))-p.error) for p in piv]
    return terms, lower, roots


def compress(p):
    # Subtract a multiple of T8(s) = 2*(2*(2*s^2-1)^2-1)^2-1. Its absolute
    # value on the closed unit interval is at most 1.
    row = list(digits(p.c))
    row += [0]*(16-len(row))
    h = [0]*8
    for i in reversed(range(8)):
        q = (row[8+i]+64)//128
        h[i] = q
        for j, v in enumerate((1, -32, 160, -256, 128)):
            row[i+2*j] -= v*q
    error = p.error+sum(map(abs, row[8:]))+sum(map(abs, h))
    return dict(coeff=row[:8], chebyshev_quotient=h, radius_num=error, radius=error/D)


def models():
    z = lit(Q(2825, 1000))+lit(Q(327, 1000))*Model.from_row([0, D])
    _, _, sao = engine(z, lit, Model.sqrt, arb.pi(), taylor)
    sh = {k: sao(k) for k in CORE}
    s = {k: sh[k][0] for k in OVERLAP}
    core = {k: t+v for k, (_, t, v) in sh.items()}
    eri = {k: sao(k)[0] for k in ERI}
    chol, pivots, roots = cholesky(s)
    groups = {'S': s, 'h1': core, 'ERI': eri, 'X': chol}
    rows = {name: [dict(indices=k, **compress(v)) for k, v in family.items()]
            for name, family in groups.items()}
    for name, table in rows.items():
        worst = max(table, key=lambda r: r['radius'])
        print(name, len(table), worst['indices'], worst['radius'])
        assert worst['radius_num']*10**7 <= D
    print("Taylor polynomials", taylor.cache_info(), "pivot lower bounds", [v/D for v in pivots])
    return rows, pivots, [list(digits(v.c)) for v in roots]



def lean_certificates(rows, roots):
    """Generate only the data section. The kernel evaluates the checks."""
    def enc(v):
        assert len(v) == 8 and all(abs(x) < 2**79 for x in v)
        return hex(sum((x+2**79) << (80*i) for i, x in enumerate(v)))

    def render(row):
        if not row:
            return 'zeroEnv'
        return f"unpack {enc(row['coeff'])} {enc(row['chebyshev_quotient'])}"

    def vec(items):
        return '![\n  '+',\n  '.join(items)+']'

    def matrix(label, name):
        idx = {tuple(r['indices']): r for r in rows[label]}
        def lookup(i, j):
            if label != 'X':
                i, j = sorted((i, j))
            return render(idx.get((i, j)))
        return f'def {name} : AO → AO → PolyEnv := '+vec(
            vec(lookup(i, j) for j in range(7)) for i in range(7))

    def key(a, b, c, d):
        return ((a*7+b)*7+c)*7+d

    def quad(indices):
        a, b, c, d = indices
        return f'(({a},{b}),({c},{d}))'

    lookup = sum(i << (8*key(*r['indices'])) for i, r in enumerate(rows['ERI']))
    return '\n\n'.join([
        matrix('S', 'overlapEnv'), matrix('h1', 'coreEnv'), matrix('X', 'inverseEnv'),
        'def rootHints : AO → List ℤ := '+vec(map(str, roots)),
        'def representative : Fin 138 → Sym.Quartet := '+vec(quad(r['indices']) for r in rows['ERI']),
        'def integralEnv : Fin 138 → PolyEnv := '+vec(map(render, rows['ERI'])),
        'def addresses : ℕ := '+hex(lookup)])


def emit_data(rows, roots):
    part, marker, eri = lean_certificates(rows, roots).partition('def representative')
    if not marker:
        raise ValueError('Missing ERI representatives')
    for name, text in [('CCBeH2Integrals.lean', part.rstrip()),
                       ('CCBeH2IntegralEnvelopes.lean', marker+eri)]:
        path = ROOT / name
        head, tail = path.read_text().split('-- BEGIN MODEL DATA\n')
        _, tail = tail.split('-- END MODEL DATA\n')
        path.write_text(head+'-- BEGIN MODEL DATA\n'+text+'\n-- END MODEL DATA\n'+tail)


# Replay the integer ERI checker independently of the Arb coefficient
# generator. The replay includes the outward rounding of every scalar box.
class Box(NamedTuple):
    lo: int
    hi: int

    @staticmethod
    def of(q):
        r = Q(q)*D
        return Box(math.floor(r), math.ceil(r))

    def __add__(self, other):
        return Box(self.lo+other.lo, self.hi+other.hi)

    def __mul__(self, other):
        corners = tuple(a*b for a in self for b in other)
        return Box(min(corners)//D, -(-max(corners)//D))

    def inv(self):
        assert self.lo > 0
        return Box(D**2//self.hi, -(-D**2//self.lo))

    def sqrt(self):
        assert self.lo >= 0
        a = math.isqrt(self.hi*D)
        return Box(math.isqrt(self.lo*D), a+int(a*a != self.hi*D))

    def fixed(self):
        return Model(1, self.lo, abs(self.lo), self.hi-self.lo)


FINE = 10**95


@cache
def starts(k, a):
    # CCH4PolyEnvelope.Alternating.horner at an integer argument.
    n = 2*(18+2*a)+1
    x, y, u, v = 1, 0, 1, k*n+1
    for i in reversed(range(n)):
        h, t = (i+1)*v, (k*i+1)*a
        x, y, u, v = h+t*y, t*x, t*u, (k*i+1)*h
    return Box((x-y)*FINE//v, -((y-x-u)*FINE//v))


@cache
def fine(m, a):
    if m < 0:
        return starts(0, a)
    if not a:
        return Box(FINE//(2*m+1), -(-FINE//(2*m+1)))
    if m == 0:
        return starts(2, a)
    b, e = fine(m-1, a), fine(-1, a)
    return Box(((2*m-1)*b.lo-e.hi)//(2*a), -((e.lo-(2*m-1)*b.hi)//(2*a)))


def rescale(v):
    return Box(v.lo*D//FINE, -(-v.hi*D//FINE))


@cache
def integer_terms(m, a, b):
    terms = []
    for i in range(22 if a < 4 else 30):
        f = fine(-1 if m < 0 else m+i, a)
        q = math.factorial(i)
        v = rescale(Box(f.lo*b**i//q, -(-f.hi*b**i//q)))
        assert 0 <= v.lo and v.hi-v.lo <= 3
        terms.append(v.lo)
    assert sum(terms) <= D
    tail = rescale(fine(m, a-b)).hi-sum(terms)
    assert tail >= 0
    return terms, tail


@cache
def fixed(q):
    return Box.of(q).fixed()


@cache
def integer_aux(m, p):
    if p.c == p.error == 0:
        assert p.mass < H
        return rescale(fine(m, 0)).fixed()
    n = ((p.c+H) % B-H)//D
    a, b = next((a, b) for bound, a, b in SERIES_GRID if n < bound)
    u = ((fixed(a)-p)*fixed(Q(1, b))).fit(3)
    assert u.mass+u.error <= D and 0 <= u.error
    terms, tail = integer_terms(m, a, b)
    c = 0
    for i, q in enumerate(reversed(terms), 1):
        low, bias = mask(3*i+1)
        v = u.c*c
        c = q+(v-((v+bias) & low))//D
    return Model(3*len(terms)+1, c, 2*D, len(terms)*(100+2*u.error)+tail)


def replay_eri(rows):
    z = fixed(Q(2825, 1000))+fixed(Q(327, 1000))*Model.from_row([0, D])
    y = fixed(Q(254, 100))-fixed(Q(46, 100))*z
    yy, zz = y*y, z*z
    O = fixed(0)
    B0 = Box.of
    sites = [(0, 0)]*5+[(1, 1), (-1, 1)]
    table = [[(Q(str(a)), Q(str(c))) for a, c in sh] for sh in TABLE]

    def pos(P, i):
        return fixed(P[0])*y if i == 2 else fixed(P[1])*z if i == 3 else O

    def dist(r, P, R):
        a, b = (r*(v-w)**2 for v, w in zip(P, R))
        return (fixed(a)*yy if a else O)+(fixed(b)*zz if b else O)

    @cache
    def prim(s, t, i, j):
        a, c = table[s][i]
        b, d = table[t][j]
        v = B0(c*d)*B0((4*a*b/(a+b)**2)**3).sqrt().sqrt()
        if s == 2:
            v *= B0(4*a).sqrt()
        if t == 2:
            v *= B0(4*b).sqrt()
        return v

    @cache
    def shell_norm(s):
        val = B0(0)
        for i, j in it.product(range(3), repeat=2):
            v = prim(s, s, i, j)
            if s == 2:
                v *= B0(1/(2*(table[s][i][0]+table[s][j][0])))
            val += v
        return val.sqrt().inv()

    @cache
    def pair(a, b, i, j):
        s, t = SHELL[a], SHELL[b]
        c, d = table[s][i][0], table[t][j][0]
        p, mu = c+d, c*d/(c+d)
        P = tuple((c*v+d*w)/p for v, w in zip(sites[a], sites[b]))
        arg = dist(mu, sites[a], sites[b])
        f = prim(s, t, i, j)*shell_norm(s)*shell_norm(t)
        w = f.fixed()*integer_aux(-1, arg)
        return Pair(p, mu, arg, P, w, tuple(t for t in (AXIS[a], AXIS[b]) if t))

    inv_pi = Box.of(Q('3.14159265358979323846'))
    inv_pi = Box(inv_pi.lo, Box.of(Q('3.14159265358979323847')).hi).inv()

    @cache
    def factor(r):
        return (B0(2)*(B0(r)*inv_pi).sqrt()).fixed()

    @cache
    def angular(p, q, r, P, R, left, right):
        if len(left) < len(right):
            return angular(q, p, r, R, P, right, left)
        arg = dist(r, P, R)
        f0, f1, f2, f3 = [integer_aux(m, arg) if m <= len(left)+len(right) else O
                          for m in range(4)]
        if not left:
            return f0
        s, t, k = fixed(1/(2*p)), fixed(1/(2*q)), fixed(r/(2*p*q))

        def d(i):
            return fixed(r/p)*(pos(R, i)-pos(P, i))

        def e(i):
            return fixed(r/q)*(pos(P, i)-pos(R, i))

        i = left[0]
        if len(left) == 1:
            if not right:
                return pos(P, i)*f0+d(i)*f1
            j = right[0]
            return (pos(P, i)*pos(R, j)*f0+
                    (pos(P, i)*e(j)+d(i)*pos(R, j)+(k if i == j else O))*f1+d(i)*e(j)*f2)
        j = left[1]
        L = (s*(f0-fixed(r/p)*f1) if i == j else O)+d(i)*d(j)*f2
        if not right:
            return L
        l = right[0]
        if len(right) == 1:
            return (pos(R, l)*L+e(l)*((s*(f1-fixed(r/p)*f2) if i == j else O)+d(i)*d(j)*f3)+
                    k*((d(j) if i == l else O)+(d(i) if j == l else O))*f2)
        m = right[1]
        return ((s*t*(f0-fixed(r/p+r/q)*f1+fixed(r*r/(p*q))*f2) if i == j and l == m else O)+
                (k*k*f2 if i == l and j == m else O)+(k*k*f2 if i == m and j == l else O))

    @cache
    def two(a, b, c, d):
        val = O
        for i, j, k, l in it.product(range(3), repeat=4):
            s, t = pair(a, b, i, j), pair(c, d, k, l)
            p, q = s.width, t.width
            r = p*q/(p+q)
            val += s.weight*t.weight*factor(r)*angular(p, q, r, s.P, t.P, s.axes, t.axes)
        return val

    T8 = Model.from_row([D, 0, -32*D, 0, 160*D, 0, -256*D, 0, 128*D])
    for row in rows:
        key = row['indices']
        val = O
        for indices in it.product(*(np.flatnonzero(A[:, k]) for k in key)):
            sign = int(math.prod(A[i, k] for i, k in zip(indices, key)))
            (a, b), (c, d) = sorted([sorted(indices[:2]), sorted(indices[2:])])
            term = two(a, b, c, d)
            val = val+term if sign > 0 else val-term
        quotient = Model.from_row(row['chebyshev_quotient'])
        residual = val-Model.from_row(row['coeff'])-quotient*T8
        assert residual.mass < H
        error = residual.radius()+quotient.mass
        assert error*10**7 <= D
        row['replay_radius_num'] = error
    print('ERI integer replay', len(rows), max(r['replay_radius_num']/D for r in rows))


def main():
    rows, pivots, roots = models()
    replay_eri(rows["ERI"])
    checks = []
    for z in GRID:
        log, values = audit(z)
        t = (z-2.825)/.327
        for family, reference in zip(rows.values(), values):
            for r in family:
                estimate = sum(v*t**i for i, v in enumerate(r['coeff']))/D
                assert abs(estimate-reference[r['indices']]) <= r['radius']+1.e-12
        checks.append(log)
    out = dict(pyscf=pyscf.__version__, basis=TABLE, sao_order=SAO, audit=checks,
               interval_millibohr=[2499, 3151], center_millibohr=2825, scale_millibohr=327,
               denominator=D, pivot_lower_numerators=pivots, inverse_sqrt_hints=roots,
               method='Arb scalar intervals, packed integer products, signed Taylor tails, T8 reduction',
               envelopes=rows)
    path = ROOT / 'data/stage8_beh2_first_principles.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    if '--emit-lean' in sys.argv:
        emit_data(rows, roots)


if __name__ == '__main__':
    main()
