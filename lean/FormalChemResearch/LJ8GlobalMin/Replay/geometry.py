"""Untrusted search for integer certificates for the v2 LJ8 boxes.

The weights/PSD directions are hints only. Lean recomputes every row, scalar
bound and residual. The archive is read as data, never imported as Python.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb

EDGES = list(combinations(range(8), 2))
QUADS = list(combinations_with_replacement(range(28), 2))
INDEX = {p: i+29 for i, p in enumerate(QUADS)}
DIAG = [INDEX[i, i] for i in range(28)]
CROSS = [INDEX[i, j] for i, j in QUADS if i != j]
UNIT = 1 << 44
D = 10**8
S = 10**20
U = 12*S*S
LIMIT = U * 396429783843 // 20000000000
ONE = 'one X'


def root_box(mask):
    return tuple((195430577, 616379929) if mask >> i & 1 else (81234169, 195430578)
                 for i in range(28))


def args(v):
    return ' '.join(str(x) if x >= 0 else f'({x})' for x in v)


def position(i, j):
    if min(i, j) == 0:
        return max(i, j)
    return INDEX[min(i, j)-1, max(i, j)-1]


def product(a, b):
    row = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items():
            row[position(i, j)] += x*y
    return row


def gram(v):
    w = [*v, -sum(v)]
    return {e+1: -2*w[i]*w[j] for e, (i, j) in enumerate(EDGES)}


def tensor_map():
    # Twelve times the inner products of the trace-free direction tensors.
    for e, f in QUADS:
        i, j = EDGES[e]
        k, l = EDGES[f]
        u = defaultdict(int)
        for a, b, sign in [(i,l,1), (j,k,1), (i,k,-1), (j,l,-1)]:
            if a != b:
                u[EDGES.index(tuple(sorted((a,b))))+1] += sign
        row = product(u, u)
        out = {n: 3*v for n, v in row.items()}
        out[INDEX[e,f]] = out.get(INDEX[e,f], 0) - 4
        yield e, f, [(n, v*(1+(e != f))) for n, v in out.items() if v]


TENSOR = list(tensor_map())


def tensor(v):
    row = defaultdict(int)
    for i, j, entries in TENSOR:
        z = v[i]*v[j]
        for n, w in entries:
            row[n] += z*w
    return row


def constraints(box, order):
    box_forms = []
    for e, (a, b) in enumerate(box):
        box_forms.append(((f'low{e} b{e}', {0: -a, e+1: D}),
                          (f'high{e} b{e}', {0: b, e+1: -D})))
    for i, j in QUADS:
        for x, y in [(0,0), (1,1), (1,0), (0,1)]:
            yield box_forms[i][x], box_forms[j][y], D*D
    for t, (i, j) in enumerate(order):
        u = (f'o{t}', {i+1: 1, j+1: -1})
        yield u, (ONE, {0: 1}), 1
        for pair in box_forms:
            for h in pair:
                yield u, h, D


def factors(mask, box, cert):
    blocks = cert['factors']
    if len(blocks) != 3 + 2*mask.bit_count():
        raise ValueError('PSD block count')
    for v in blocks[0]:
        yield 'tensor', v, 1, None
    for v in blocks[1]:
        # Drop the constant projector. Center the eight coefficients.
        yield 'gram', [8*x-sum(v) for x in v[:7]], 8, (ONE, {0: 1})
    for v in blocks[2]:
        yield 'square', v, 1, None
    k = 3
    for i, (a,b) in enumerate(box):
        if mask >> i & 1:
            for form in [(f'low{i} b{i}', {0:-a, i+1:D}), (f'high{i} b{i}', {0:b, i+1:-D})]:
                for v in blocks[k]:
                    yield 'local', v, 1, form
                k += 1


def factor_row(kind, v, form):
    if kind == 'tensor':
        return tensor(v), ('tensor', args(v)), 1
    if kind == 'square':
        a = dict(enumerate(v))
        return product(a,a), ('square', '⟨' + ','.join(map(str, v)) + '⟩'), 12
    name, a = form
    return product(a, gram(v)), ('product', f'({name}) (gram_ok X {args(v)})'), 6 if kind == 'gram' else 12


def geometry(mask, box, order, cert, threshold, fit=None):
    row = [0]*435
    terms = []
    def add(r, proof, w):
        if w:
            terms.append((proof, r, w))
            for k, z in r.items():
                row[k] += w*z

    for n, (kind, v, div, form) in enumerate(factors(mask, box, cert)):
        scale = 10000 if kind == 'local' else 1
        if fit is None:
            if max(map(abs, v))**2 < threshold * div**2 * UNIT:
                continue
            a = [round_div(x*S, div*UNIT*scale) for x in v]
        else:
            weight = fit[0].get(n, 0)
            if not weight:
                continue
            a = [round(x*weight*S/scale) for x in v]
        add(*factor_row(kind, a, form))

    ws = dict(cert['linear']) if fit is None else fit[1]
    for n, ((a, u), (b, v), scale) in enumerate(constraints(box, order)):
        w = ws.get(n, 0)
        if w > (threshold if fit is None else 0):
            z = round_div(w*U, UNIT*scale) if fit is None else round(w*U/scale)
            add(product(u, v), ('product', f'({a}) ({b})'), z)
    virial = round_div(dict(cert['equality'])[0]*U, UNIT) if fit is None else round(fit[2]*U)
    return terms, row, virial


def round_div(a, b):
    return (a + b//2)//b


@lru_cache(maxsize=4096)
def bernstein(a, b):
    # Coefficients in (a*x+b*y)^p (x+y)^(8-p) D^(8-p).
    return [tuple(sum(comb(p, j)*comb(8-p, k-j)*a**(p-j)*b**j
                      for j in range(max(0, k+p-8), min(k,p)+1))*D**(8-p)
                  for p in (0,3,6,7,8)) for k in range(9)]


def supports(row, v, box, refine=0):
    # Find an integer constant sufficient on each interval, then subdivide
    # at a local minimum whenever that reduces the Bernstein overestimate.
    import numpy as np
    result = []
    for i, (a,b) in enumerate(box):
        x, y = -row[i+1], -row[DIAG[i]]
        def required(l, h):
            return max(-(((U+2*v)*p-2*(U+v)*q+x*s+y*t)//r)
                       for p,q,r,s,t in bernstein(l,h))
        ts = [a, b]
        best = required(a,b)
        if best > max(-(((U+2*v)*D**8 - 2*(U+v)*z**3*D**5+x*z**7*D+y*z**8)//(z**6*D**2))
                      for z in (a,b)):
            # Derivative of q ↦ x q + y q² + U V(q) + v τ(q), times q⁷.
            roots = np.roots([2*y/U,x/U,0,0,0,6*(U+v)/U,0,0,-6*(U+2*v)/U])
            ts = sorted({a,b,*[round(z.real*D) for z in roots
                               if abs(z.imag)<1e-7 and a<round(z.real*D)<b]})
        for _ in range(refine):
            ts = sorted(set(ts + [(l+h)//2 for l,h in zip(ts,ts[1:])]))
        c = max(required(l,h) for l,h in zip(ts,ts[1:]))
        j = 1
        while j < len(ts)-1:
            if required(ts[j-1],ts[j+1]) <= c:
                ts.pop(j)
            else:
                j += 1
        result.append((c,x,y,ts[1:-1]))
    return result


def search(mask, box, order, cert):
    def attempt(terms, g, v):
        margin = LIMIT - g[0] - 81*sum(max(0, g[n]) for n in CROSS)
        for step in range(3):
            scalars = supports(g, v, box, step)
            gap = margin - sum(s[0] for s in scalars)
            if gap > 0:
                return terms, v, scalars, gap/U
        return None

    if not cert['farkas']:
        for eps in (1e-4, 1e-5, 1e-6):
            t, g, v = geometry(mask, box, order, cert, round(eps*UNIT))
            if len(t) > 250:
                break
            proof = attempt(t, g, v)
            if proof:
                return proof
            absorb_cross_terms(t, g, box)
            proof = attempt(t, g, v)
            if proof:
                return proof
    from refit import refit
    return refit(mask, box, order, cert)


def absorb_cross_terms(terms, row, box):
    # Add centered squares to absorb mixed residuals. A diagonally dominant
    # PSD completion costs at most 28 square rows instead of hundreds of RLTs.
    import numpy as np
    a = np.zeros((28,28))
    mid = np.mean(box, axis=1)/D
    radius = np.diff(box).ravel()/(2*D)
    for i,j in QUADS:
        if i != j:
            a[i,j] = a[j,i] = -row[INDEX[i,j]]/(2*U)
    np.fill_diagonal(a, (np.abs(a) @ radius)/radius)
    weights, vecs = np.linalg.eigh(a)
    for w, col in zip(weights,vecs.T):
        if w <= 0:
            continue
        v = [round(x*S*w**0.5) for x in [-mid@col, *col]]
        r, proof, mult = factor_row('square', v, None)
        terms.append((proof, r, mult))
        for k,x in r.items():
            row[k] += x*mult
