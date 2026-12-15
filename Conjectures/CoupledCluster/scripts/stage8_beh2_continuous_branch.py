"""Regenerate the BeH2 insertion witnesses and per-patch numerical bounds.

Read the packed cover and integral envelopes from Lean. Stage 6 supplies
integer nested commutators on each of the 27 basis integral tables. Floating
point selects a trial inverse and reports midpoint diagnostics. All bounds
use integer arithmetic, and Lean independently checks the generated data.
"""
import ast
import itertools as it
import json
import math
import os
import re
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
from stage6_beh2_active_mo import raw

BASE = Path(__file__).resolve().parents[1]
TARGET = BASE / 'CCBeH2ContinuousBranchModel.lean'
D = 2**72
S = 10**8
COVER = (BASE / 'CCBeH2N2TensorCert.lean').read_text()
BANK = (BASE / 'CCBeH2ActiveMOEnvelopesData.lean').read_text()
MESH = ast.literal_eval(re.search(r'def mesh .*?!(.*)', COVER)[1])
CODES = ast.literal_eval(re.search(r'def centerNum .*?!(\[.*?\])', COVER, re.S)[1])
KEYS = sum((ast.literal_eval(re.search('def '+k+'Keys .*?!(.*)', BANK)[1]) for k in 'hg'), [])
COEFF = np.array([[(int(a, 16) >> (80*j)) % 2**80 - 2**79 for j in range(8)]
                  for a in re.findall(r'Bank.unpack (0x\w+)', BANK)], dtype=object)


def center(i):
    def decode(v):
        return (-1 if v%2 else 1)*(v//2)
    return np.array([decode(CODES[i] >> (29*j) & (2**29-1)) for j in range(6)])


def tensors(values):
    h, g = np.zeros((4, 4), dtype=values.dtype), np.zeros((4,)*4, dtype=values.dtype)
    for k, v in zip(KEYS, values):
        if len(k) == 2:
            h[k] = h[k[::-1]] = v
        else:
            for a, b in it.product([k[:2], k[:2][::-1]], [k[2:], k[2:][::-1]]):
                g[a+b] = g[b+a] = v
    return raw(h, g)


def shift(t, c):
    """Taylor shift of the unscaled symmetric derivative tensors."""
    s = [m.copy() for m in t]
    for j, m in enumerate(t):
        for k in range(1, j+1):
            m = m @ c
            s[j-k] += m/math.factorial(k)
    return s


def multi_factorial(ids):
    return math.prod(math.factorial(n) for n in Counter(ids).values())


@cache
def basis():
    return [np.stack(u, axis=-1) for u in zip(*(tensors(v) for v in np.eye(27, dtype=int)))]


@cache
def indices(k):
    """Sorted input tuples with at least one nonzero derivative."""
    return [a for a in it.combinations_with_replacement(range(6), k)
            if basis()[k][(slice(None), *a)].any()]


@cache
def tab():
    return sum([indices(k) for k in range(5)], [])


def factors(i, a):
    """Nonzero terms of the derivative with ordered inputs a, at c."""
    for b in tab():
        rem = list(b)
        for j in a:
            if j not in rem:
                break
            rem.remove(j)
        else:
            den = multi_factorial(rem)
            v = basis()[len(b)][(i, *b)]
            if v.any():
                assert (v % den == 0).all()
                yield list(map(int, v//den)), rem


def form(i, a):
    terms = []
    for v, rem in factors(i, a):
        lin = [('+' if m > 0 else '-', f'u {j}') for j, m in enumerate(v) for _ in range(abs(m))]
        sign = lin[0][0]
        body = lin[0][1]+''.join((' + ' if s == sign else ' - ')+x for s, x in lin[1:])
        if (rem or sign == '-') and len(lin) > 1:
            body = '('+body+')'
        body += ''.join(f' * c {j}' for j in rem)
        terms.append((sign, body))
    return ''.join((' + ' if s == '+' else ' - ') + x for s, x in terms).lstrip(' +') or '0'


def vec(xs):
    return '!['+', '.join(map(str, xs))+']'


def emit_formulas():
    rows = [',\n    '.join(form(i, a) for a in tab()) for i in range(6)]
    text = f'def jet : Fin 6 → Fin {len(tab())} → Term := ![\n  !['+'],\n  !['.join(rows)+']]\n'
    for k in [2, 3, 4]:
        slots = sorted({p for a in indices(k) for p in it.permutations(a)})
        js = [tab().index(tuple(sorted(p))) for p in slots]
        text += f'def slots{k} : Fin {len(js)} → Fin {k} → Fin 6 :=\n  {vec(map(vec, slots))}\n'
        text += f'def cols{k} : Fin {len(js)} → Fin {len(tab())} :=\n  {vec(js)}\n'
    return text


def evaluate_at(i, z):
    """Evaluate at z while holding the patch center fixed."""
    x = (z-F(2825, 1000))/F(327, 1000)
    v = COEFF.astype(float) @ (float(x)**np.arange(8))/float(D)
    return shift([a @ v for a in basis()], center(i)/S)[:2]


@cache
def witness(i):
    """Use the true midpoint and include 0.0001 bohr of overlap on each side."""
    mid = F(MESH[i]+MESH[i+1], 2*10**6)
    w = F(MESH[i+1]-MESH[i]+200, 2*10**6)
    b, j = evaluate_at(i, mid)
    p = np.rint(np.linalg.inv(j)*S).astype(int)
    return mid, w, b, j, p


def pack(v):
    def dig(x):
        m = 2*abs(int(x)) + int(x < 0)
        assert m < 2**36
        return m
    return hex(sum(dig(x) << (36*j) for j, x in enumerate(v)))


def emit_params():
    x = ',\n  '.join('unpack 36 '+vec(map(pack, witness(i)[-1])) for i in range(30))
    return 'def preNum : Fin 30 → ZMat 6 6 := ![\n  '+x+']\n'


def generate():
    text = TARGET.read_text()
    for name, code in [('JET', emit_formulas()), ('PRE', emit_params())]:
        text = re.sub(f'-- BEGIN {name}.*?-- END {name}', f'-- BEGIN {name}\n{code}-- END {name}', text, flags=re.S)
    if TARGET.read_text() != text:
        TARGET.write_text(text)


def projected_entries():
    """Expose the exact determinant expressions by definitional equality."""
    det = [[0, 1, 2, 3], [1, 2, 3, 4], [0, 2, 3, 5], [2, 3, 4, 5], [2, 3, 6, 7], [0, 1, 4, 5], [0, 1, 6, 7],
           [1, 4, 6, 7], [0, 5, 6, 7], [4, 5, 6, 7]]
    name = ['ref'] + [f'(sd {i})' for i in range(6)] + ['ta', 'tb', 'topDet']
    def sign(a, b):
        return (-1)**sum(v.index(j) for v, w in [(a, b), (b, a)] for j in v if j not in w)
    def total(terms):
        r = '0'
        for x in reversed(list(terms)):
            r = f'({x} + {r})'
        return r
    def direct(p, q, r, s):
        if p%2 != r%2 or q%2 != s%2:
            return '0'
        return f'I.g {p//2} {r//2} {q//2} {s//2}'
    def anti(p, q, r, s):
        return f'({direct(p, q, r, s)} - {direct(p, q, s, r)})'
    def expr(a, b):
        l = [p for p in a if p not in b]
        r = [p for p in b if p not in a]
        phase = sign(det[0], a)*sign(det[0], b)*sign(a, b)
        if not l:
            return total(f'(I.h {p//2} {p//2} + '+total(anti(p, q, p, q) for q in a if q > p)+')' for p in a)
        if len(l) == 1:
            p, q = l[0], r[0]
            core = f'I.h {p//2} {q//2}' if p%2 == q%2 else '0'
            return f'({phase}) * ({core} + '+total(anti(p, k, q, k) for k in a if k in b)+')'
        return f'({phase}) * {anti(*l, *r)}' if len(l) == 2 else '0'
    out = ''
    for i in range(7):
        for j in range(10):
            out += f'private theorem elem{i}{j} : entry I {name[i]} {name[j]} =\n    {expr(det[i], det[j])} := rfl\n'
    out += '\n'
    def replace(m):
        key = KEYS[int(m[1])]
        return '(a.'+('h' if len(key) == 2 else 'g')+' '+' '.join(map(str, key))+')'
    for i in range(6):
        v = re.sub(r'u (\d+)', replace, form(i, ())).replace('c ', 't ')
        out += f'private theorem row{i} (a : RealIntegrals) (t : E 6) : realPoly a t {i} =\n    {v} := rfl\n'
    return out


def write_bridge():
    path = BASE/'CCBeH2ContinuousBranchBridge.lean'
    text = path.read_text()
    code = projected_entries()
    text = re.sub('-- BEGIN ENTRIES.*?-- END ENTRIES', '-- BEGIN ENTRIES\n'+code+'-- END ENTRIES', text, flags=re.S)
    if text != path.read_text():
        path.write_text(text)


class Model:
    """Unpacked counterpart of Packed.TM, including its outward rounding."""
    def __init__(self, p, err=0, mass=None):
        self.p = p
        self.e = err
        self.m = sum(map(abs, p)) if mass is None else mass

    @classmethod
    def rat(cls, x):
        return cls([math.floor(x*D)], math.ceil(x*D)-math.floor(x*D))

    def __add__(self, other):
        return Model([x+y for x, y in it.zip_longest(self.p, other.p, fillvalue=0)],
                     self.e + other.e, self.m + other.m)

    def scale(self, k):
        return Model([k*x for x in self.p], abs(k)*self.e, abs(k)*self.m)

    def __mul__(self, other):
        n = len(self.p) + len(other.p)
        assert self.m * other.m < 2**191
        p = [0]*n
        for i, x in enumerate(self.p):
            for j, y in enumerate(other.p):
                p[i+j] += x*y
        return Model([x//D for x in p],
                     (self.e*(other.m+other.e)+self.m*other.e)//D+1+n,
                     self.m*other.m//D+n)

    def radius(self):
        assert self.m < 2**191
        return sum(map(abs, self.p))+self.e


def envelopes(mid, width):
    x = Model.rat((mid-F(2825, 1000))/F(327, 1000)) + Model.rat(width/F(327, 1000))*Model([0, D])
    values = []
    for p in COEFF:
        v = Model([0])
        for a in reversed(p):
            v = Model([int(a)]) + x*v
        v.e += D*5//10**6+1
        values.append(v)
    return values


def upper(sq, loss=0):
    """Integer square-root bound, rounded up in units of 1e-9."""
    den = D*(1000-loss)
    return (math.isqrt(sq*10**24)+den)//den


def certificate(i):
    """Apply the inverse before taking coefficient absolute values.

    Each column contributes once per distinct permutation. For loss δ,
    the correction from the trial inverse to the exact one is 1/(1-δ).
    """
    mid, w, b, j, p = witness(i)
    v = envelopes(mid, w)
    c = [Model.rat(F(int(x), S)) for x in center(i)]
    inv = [[Model.rat(F(int(x), S)) for x in row] for row in p]
    zero = Model([0])
    def coefficient(row, inputs):
        r = zero
        for weight, rem in factors(row, inputs):
            term = sum((u.scale(m) for u, m in zip(v, weight) if m), zero)
            for k in rem:
                term = term*c[k]
            r = r + term
        return r
    sq = [0]*5
    mid_sq = 0
    for a in tab():
        col = [coefficient(row, a) for row in range(6)]
        if not a:
            mid_sq = sum((abs(q.p[0])+q.e)**2 for q in col)
        mult = math.factorial(len(a))//multi_factorial(a)
        for row in range(6):
            q = sum((r*y for r, y in zip(inv[row], col)), zero)
            if a == (row,):
                q = q + Model([-D])
            sq[len(a)] += mult*q.radius()**2
    delta = ast.literal_eval(re.search(r'def delta .*?\s+!(.*)', TARGET.read_text())[1])[i]
    assert sq[1]*1000**2 <= (delta*D)**2 and delta < 1000
    assert mid_sq*10000 < D*D
    assert np.linalg.norm(b) < .01
    bounds = [upper(sq[k], delta) for k in (0, 2, 3, 4)]
    slack = [bnd-est for bnd, est in zip([80000000, 3600000000, 2200000000, 1000000000], bounds)]
    assert min(slack) > 0
    # Keep the 2.825 bohr diagnostic (patch 3) separate from the midpoint.
    right = F(MESH[i+1], 10**6)
    rb, rj = evaluate_at(i, right)
    return dict(index=i, midpoint_bohr=float(mid), half_width_bohr=float(w),
                center_num=list(map(int, center(i))), inverse_num=p.tolist(),
                midpoint_residual_estimate=float(f'{np.linalg.norm(b):.9g}'),
                midpoint_sigma_min_estimate=float(f'{np.linalg.svd(j, compute_uv=False)[-1]:.9g}'),
                right_mesh_node_bohr=float(right),
                right_mesh_sigma_min_estimate=float(f'{np.linalg.svd(rj, compute_uv=False)[-1]:.9g}'),
                right_mesh_step_estimate=float(f'{np.linalg.norm(np.linalg.solve(rj, rb)):.9g}'),
                midpoint_residual_upper=upper(mid_sq), defect_upper=upper(sq[1]),
                loss_permille=delta, upper=bounds, slack=slack)


def main():
    generate()
    write_bridge()
    patches = list(map(certificate, range(30)))
    worst = [max(p['upper'][k] for p in patches) for k in range(4)]
    slack = [min(p['slack'][k] for p in patches) for k in range(4)]
    payload = dict(integral_error='5/1000000', coordinate='(z-2.825)/0.327',
                   derivative_orders=[0, 2, 3, 4], scale_center_and_inverse=S,
                   scale_all_upper_bounds_and_slacks=10**9, maximum_upper=worst,
                   minimum_slack=slack, patches=patches)
    path = BASE/'data'/'stage8_beh2_continuous_branch.json'
    text = json.dumps(payload, indent=2)+'\n'
    if not path.exists() or path.read_text() != text:
        path.write_text(text)
    print(f'patches={len(patches)}; scale=1e-9; maxima={worst}; minimum slack={slack}')
    print('patch 3:', patches[3]['upper'], 'slack:', patches[3]['slack'])


if __name__ == '__main__':
    main()
