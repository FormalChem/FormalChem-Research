"""Exact shifted BeH2 CCSD certificates. Run with python3 -B.

MO input units are 10^-12 Ha. Newton iterations only select a centre.
All estimates use the residual at the rounded centre and the rounded matrices.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import factorial, isqrt, prod
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"
D, Q, GRID = 10**12, 10**10, 10**14
JET_DEN = 2*D*Q**3
# Fields c, x, w, xx, xw, ww, bx, bw, bb of the Lean Jet, where b = x0*x1.
BLOCKS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (4, 0)]
REF = (0, 1, 2, 3)
SD = [(1, 2, 3, 4), (0, 2, 3, 5), (2, 3, 4, 5), (2, 3, 6, 7),
      (0, 1, 4, 5), (0, 1, 6, 7)]
KET = [REF, *SD, (1, 4, 6, 7), (0, 5, 6, 7), (4, 5, 6, 7)]


def hamiltonian(point):
    h, g = point["h_num"], point["g_num"]

    def direct(p, q, r, s):
        return g[p//2][r//2][q//2][s//2] if (p-r) % 2 == (q-s) % 2 == 0 else 0

    def anti(p, q, r, s):
        return direct(p, q, r, s) - direct(p, q, s, r)

    def sign(a, b):
        return (-1)**sum(i for u, v in [(a, b), (b, a)]
                         for i, p in enumerate(u) if p not in v)

    def entry(a, b):
        left, right = sorted(set(a)-set(b)), sorted(set(b)-set(a))
        phase = sign(REF, a) * sign(REF, b) * sign(a, b)
        if not left:
            return sum(h[p//2][p//2] for p in a) + sum(
                anti(p, q, p, q) for p, q in combinations(a, 2))
        if len(left) == 1:
            p, q = left[0], right[0]
            return phase * ((h[p//2][q//2] if (p-q) % 2 == 0 else 0)
                            + sum(anti(p, k, q, k) for k in a if k in b))
        return phase * anti(*left, *right) if len(left) == 2 else 0

    return [[F(entry(a, b), D) for b in KET] for a in KET[:7]]


# Sparse polynomials in x0, x1, w0, ..., w3. A key lists the factors in order.
def add(*terms):
    out = {}
    for p in terms:
        for k, v in p.items():
            out[k] = out.get(k, F(0)) + v
    return {k: v for k, v in out.items() if v}


def mul(p, q):
    return add(*({tuple(sorted(i+j)): v*u} for i, v in p.items() for j, u in q.items()))


def dot(row, polys):
    return add(*({k: a*v for k, v in p.items()} for a, p in zip(row, polys, strict=True)))


def residual(h, y, slope):
    a, b, *w = [{(i,): F(1)} for i in range(6)]
    t = [a, b] + [add({(): z}, dot(row, [a, b]), u)
                  for z, row, u in zip(y, slope, w, strict=True)]
    ab = mul(a, b)
    top = add(mul(t[2], t[5]), mul(t[3], t[4]), mul(ab, t[5]))
    ket = [{(): F(1)}, *t, mul(a, t[5]), mul(b, t[5]), top]
    ket[3] = add(t[2], ab)
    c, *ci = [dot(row, ket) for row in h]
    f = [dot([1, -1], [p, mul(u, c)]) for p, u in zip(ci, t, strict=True)]
    f[2] = dot([1, 1, -1, -1], [f[2], mul(ab, c), mul(a, ci[1]), mul(b, ci[0])])
    return f[:2], f[2:]


def inverse(matrix):
    rows = [row + [F(i == j) for j in range(4)] for i, row in enumerate(matrix)]
    for i in range(4):
        pivot = next(k for k in range(i, 4) if rows[k][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for k in range(4):
            if k != i:
                rows[k] = [x-rows[k][i]*y for x, y in zip(rows[k], rows[i])]
    return [r[4:] for r in rows]


def quantize(value, grid=Q):
    return F(round(value*grid), grid)


def predictor(h):
    y, zeros = [F(0)]*4, [[F(0)]*2]*4
    for _ in range(12):
        _, g = residual(h, y, zeros)
        jac = [[p.get((i,), F(0)) for i in range(2, 6)] for p in g]
        inv = inverse(jac)
        step = [dot(row, g) for row in inv]
        nxt = [quantize(z-p.get((), 0)) for z, p in zip(y, step)]
        if y == nxt:
            slope = [[quantize(-p.get((j,), 0)) for j in range(2)] for p in step]
            return y, slope, [[quantize(x) for x in r] for r in inv], jac
        y = nxt
    raise ArithmeticError("Newton centre did not stabilize")


def upper(sq):
    n = isqrt(sq.numerator*GRID**2//sq.denominator)
    return F(n + (F(n, GRID)**2 < sq), GRID)


def tensor(polys):
    # Frobenius mass of the separately symmetric Taylor tensors (factorials included).
    mass, factored = {}, {}
    for p in polys:
        for key, v in p.items():
            i = sum(k < 2 for k in key)
            j = len(key)-i
            count = factorial(i)*factorial(j)//prod(factorial(key.count(k)) for k in set(key))
            mass[i, j] = mass.get((i, j), F(0)) + v*v/count
            # The Lean representation factors x0*x1 from cubic and quartic terms.
            if i+j > 2:
                assert key in [(0, 0, 1, 1), *(tuple(sorted((0, 1, k))) for k in range(6))]
            factored[i, j] = factored.get((i, j), F(0)) + v*v/(count if i+j <= 2 else 1)
    return mass, factored


def estimates(mass, r, w, factor=False):
    bound = dx = dw = F(0)
    for (i, j), sq in mass.items():
        # One ab factor costs R^2/2, with Lipschitz bound 2R.
        pairs = max(0, i+j-2) if factor else 0
        term = upper(sq)*r**i*w**j/2**pairs
        bound += term
        dx += (i+2*pairs)*term/r
        dw += j*term/w
    return bound, dx, dw


def certificate(point, r, w, radius, a, lip):
    h = hamiltonian(point)
    y, slope, pre, jac = predictor(h)
    s, g = residual(h, y, slope)
    t = [dot([1, *(-v for v in row)], [{(i+2,): F(1)}, *g]) for i, row in enumerate(pre)]
    c, alpha, beta = s[0][()], s[0][0,], s[0][1,]
    assert (c, alpha, beta) == (s[1][()], s[1][1,], s[1][0,])
    assert alpha > beta > 0 and c > 0 and (4*beta*r)**2 <= 2*c*c
    tm, tf = tensor(t)
    sm, sf = tensor(s)
    assert tm[0, 1] == sum((F(i == j)-sum(pre[i][k]*jac[k][j] for k in range(4)))**2
                           for i, j in product(range(4), repeat=2)) < 1
    yn = upper(sum(z*z for z in y))
    ln = upper(sum(z*z for row in slope for z in row))
    q = upper(F(2))
    assert q*q > 2
    containment = yn + ln*r + w
    assert containment <= radius

    jnum = [[round(x*Q) for x in row] for row in jac]
    jp = sum((F(i == j)-sum(jnum[i][k]*pre[k][j]/Q for k in range(4)))**2
             for i, j in product(range(4), repeat=2))
    assert jp <= F(1, 1000)**2

    def summarize(mt, ms, factor=False):
        bt, tx, tw = estimates(mt, r, w, factor)
        bs, sx, sw = estimates(ms, r, w, factor)
        rem = estimates({ij: v for ij, v in ms.items() if ij not in [(0, 0), (1, 0)]}, r, w, factor)[0]
        angle = (alpha+beta)*r*r - q*c*r - rem*r
        root_lip = tx/(1-tw)
        angle_lip = bs + r*(sx+sw*root_lip)
        assert bt <= w and tw < 1 and angle >= a and angle_lip <= lip
        return dict(T=bt, Tx=tx, Tw=tw, s=bs, sx=sx, sw=sw, rem=rem, angle=angle,
                    root_lip=root_lip, angle_lip=angle_lip, room_T=w-bt, room_Tw=1-tw,
                    room_angle=angle-a, room_lip=lip-angle_lip)

    def block(mass):
        return {f"{i},{j}": dict(squared=v, upper=upper(v)) for (i, j), v in sorted(mass.items())}

    def caps(mass):
        return [int(upper(mass.get(key, F(0)))*GRID) for key in BLOCKS]

    return dict(R=r, rw=w, radius=radius, a=a, lip=lip, q=q, y_q=[int(z*Q) for z in y],
                L=[[int(z*Q) for z in row] for row in slope],
                P=[[int(z*Q) for z in row] for row in pre], J_num=jnum, JP_defect_sq=jp,
                PJ_defect_sq=tm[0, 1], norm_y=yn, norm_L=ln, containment=containment,
                room_y=radius-containment, T_caps=caps(tf), s_caps=caps(sf),
                schur_num=[int(x*JET_DEN) for x in (c, alpha, beta)],
                c=c, alpha=alpha, beta=beta, spin_margin=2*c*c-(4*beta*r)**2,
                T=block(tm), s=block(sm), symmetric=summarize(tm, sm),
                factored_T=block(tf), factored_s=block(sf), factored=summarize(tf, sf, True))


def main():
    raw = json.loads((DATA / "stage6_beh2_active_mo.json").read_text(), parse_float=F)
    assert raw["denominator"] == D
    points = {p["z"]: p for p in raw["points"]}
    out = dict(mo_scale=D, predictor_scale=Q, upper_scale=GRID, jet_scale=JET_DEN,
               cap_bidegrees=BLOCKS,
               z270=certificate(points[F(270, 100)], F(2, 1000), F(3, 10**6), F(4, 10),
                                F(1, 10**7), F(6, 1000)),
               z274=certificate(points[F(274, 100)], F(7, 1000), F(4, 10**5), F(65, 100),
                                F(15, 10**7), F(26, 1000)))
    (DATA / "stage7_beh2_coupled_closure.json").write_text(json.dumps(out, default=str, indent=2)+"\n")


if __name__ == "__main__":
    main()
