"""Outward-rounded screening for the signed physical residual on the 7C-3 inventory.

Pass the unpol7_stage7.json certificate. Results are candidates only. The Lean
checker works from the original factors and masks and never reads these bounds.
"""
import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
import json
from math import comb, factorial, isqrt, prod
from multiprocessing import get_context
from pathlib import Path
from time import monotonic

from inventory import inventory

BITS = 128
Q = 1 << BITS
ONE = (Q, Q)
ZERO = (0, 0)
PI = 0x3243f6a8885a308d313198a2e03707344
LAG = [[(-1)**j * comb(n, j) * prod(2*k+1 for k in range(j+1, n+1)) * (4096 >> (n-j))
        for j in range(n+1)] for n in range(13)]


def fixed(s, bits=BITS):
    v = Fraction(s) * 2**bits
    if v.denominator != 1:
        raise ValueError(s)
    return v.numerator


def mul(x, y):
    a, b = x
    c, d = y
    r = a*c, a*d, b*c, b*d
    return min(r) >> BITS, (max(r)+Q-1) >> BITS


def positive(x, y):
    return (x[0]*y[0] >> BITS, (x[1]*y[1]+Q-1) >> BITS)


def quotient(x, y):
    return (x[0]*Q//y[1], -(-x[1]*Q//y[0]))


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def logarithm(a):
    # The input dyadics have at most 35 fractional bits. Decimal.ln is
    # correctly rounded and the result is widened by one fixed-point unit.
    with localcontext() as ctx:
        ctx.prec = 90
        v = int((Decimal(a)/Q).ln()*Q)
    return v-1, v+1


def wave(x):
    # Taylor at the nearest multiple of pi/2. The reduction uses the
    # lower dyadic endpoint for pi, so include |n| units of phase error.
    n = (2*x+PI//2)//PI
    y = x-n*PI//2
    if abs(y) > Q:
        raise ArithmeticError(y)
    def series(k):
        s = sum((-1)**(j//2)*y**j//(factorial(j)*Q**max(0, j-1)) if j else Q
                for j in range(k, 40, 2))
        return s
    # Each summand is rounded down by less than one unit. 40! > Q.
    c, s = series(0), series(1)
    co, si = [(c,s), (-s,c), (-c,-s), (s,-c)][n % 4]
    return co, si, 24+abs(n)


def gram(blocks, hermite):
    all_rows = []
    for block in blocks:
        raw = []
        for z, vec in zip(block['v0'], block['v'], strict=True):
            values = [z]+(sum(vec, []) if hermite else vec)
            raw.append([(fixed(x, 52), fixed(y, 52)) for x, y in values])
        n = len(raw[0])
        entries = []
        for i in range(n):
            for j in range(n):
                re = im = 0
                for row in raw:
                    a,b = row[i]
                    c,d = row[j]
                    re += a*c+b*d
                    im += a*d-b*c
                entries.append((re, im))
        all_rows.append((fixed(block['mode']['phasor'], 3), entries))
    return n, all_rows


def matrix(grams, center, radius):
    # Sum the signed values and the first derivatives *before* inflating
    # by the radius. The second derivative remainder uses the triangle bound.
    n, blocks = grams
    mid, slope, error = [[0]*(n*n) for _ in range(3)]
    for k, entries in blocks:
        c, s, e = wave(center*k//8)
        w = (k*radius+7)//8
        e += 1 + (w*w+2*Q-1)//(2*Q) + ((e+1)*w+Q-1)//Q
        for i, (u,v) in enumerate(entries):
            mid[i] += c*u-s*v
            slope[i] -= k*(s*u+c*v)
            error[i] += e*(abs(u)+abs(v))
    result = []
    for x,y,z in zip(mid,slope,error):
        r = z+(abs(y)*radius+8*Q-1)//(8*Q)
        result.append(((x-r) >> 104, -((-x-r) >> 104)))
    return [result[i:i+n] for i in range(0,n*n,n)]


@lru_cache(150000)
def exponential(x):
    # e^(-x/4096) is bracketed by adjacent alternating Taylor sums;
    # square twelve times. e^(-128) < 2^(-128).
    if x >= 128*Q:
        return 0, 1
    a = b = Q
    lo = hi = Q
    for i in range(1, 17):
        den = (i*Q) << 12
        a, b = a*x//den, -(-b*x//den)
        if i % 2:
            lo,hi = lo-b,hi-a
        else:
            lo,hi = lo+a,hi+b
    v = lo-b,hi
    for _ in range(12):
        v = positive(v,v)
    return v


def decay(x):
    return exponential(x[1])[0], exponential(x[0])[1]


@lru_cache(150000)
def phi(x):
    # Integral of exp(-s*x) from 0 to 1. Monotone also at zero.
    if not x:
        return ONE
    lo,hi = exponential(x)
    return max(0,(Q-hi)*Q//x), min(Q,-(-(Q-lo)*Q//x))


def herm(s, terms):
    f,g = quotient(s,(PI, PI+1))
    pref = positive((f,g),(isqrt(f*Q), isqrt(g*Q)+1))
    # Collect the Laguerre polynomials into a single power series.
    pol = []
    for j in range(len(terms)):
        lo = hi = 0
        for k in range(j,len(terms)):
            t,u = terms[k]
            q = LAG[k][j]
            lo += min(t*q,u*q)
            hi += max(t*q,u*q)
        pol.append((lo >> 12, -(-hi >> 12)))
    cap = sum(max(abs(l),abs(h))*LAG[k][0] for k,(l,h) in enumerate(terms))
    return s, pref, pol[::-1], (cap+4095)//4096


def powers(x):
    p = [ONE]
    for _ in range(6):
        p.append(positive(p[-1],x))
    return p


@lru_cache(16)
def strip(a,b):
    left, right = logarithm(a)[0], logarithm(b)[1]
    center = (left+right)//2
    rad = right-center
    E,Y = (matrix(m,center,rad) for m in matrices)
    r = (a,b)
    t2 = positive(r,r)
    G = []
    for i,p in enumerate(ps):
        h = 1+7*i
        G.append(herm(p,[E[h+k][0] for k in range(7)]))
        G.append(herm(positive(p,t2),E[0][h:h+7]))
        for j,q in enumerate(ps):
            y = positive(q,t2)
            v = powers(tuple(y[k]*Q//(p[k]+y[k])+k for k in range(2)))
            w = powers((Q-v[1][1],Q-v[1][0]))
            terms = [ZERO]*13
            for k in range(7):
                for m in range(7):
                    z = mul(E[h+k][1+7*j+m],positive(v[k],w[m]))
                    terms[k+m] = add(terms[k+m], z)
            G.append(herm(positive(p,v[1]),terms))
    V = []
    pi4 = (4*PI,4*(PI+1))
    for i,x in enumerate(ys):
        f = positive(ys[i],r)
        V.append((x,ZERO,mul(Y[i+1][0],quotient(positive(x,x),pi4)),False))
        V.append((f,ZERO,mul(Y[0][i+1],quotient(positive(f,f),pi4)),False))
        for j,y in enumerate(ys):
            y = positive(y,r)
            diff = max(0,x[0]-y[1],y[0]-x[0]), max(x[0]-y[0],y[1]-x[0])
            rate = min(x[0],y[0]),min(x[1],y[1])
            p = positive(x,y)
            z = quotient(positive(p,p),positive(pi4,add(x,y)))
            V.append((rate,diff,mul(Y[i+1][j+1],z),True))
    return G,V


def kernel(a,b,c,d):
    # Enclose t*u*K directly, with its continuous extension at u=0.
    G,V = strip(a,b)
    u = c,d
    uu = positive(u,u)
    lo = hi = 0
    for s,pref,pol,cap in G:
        x = positive(s,uu)
        if x[0] >= 72*Q:
            # lag_majorant: |L_n(x)| exp(-x) <= L_n(0) exp(-x/2).
            bound = (cap*exponential(x[0]//2)[1]+Q-1) >> BITS
            value = -bound,bound
        else:
            v = pol[0]
            for z in pol[1:]:
                v = add(mul(v,x),z)
            value = mul(v,decay(x))
        f,g = mul(value,pref)
        lo += f
        hi += g
    lo,hi = mul((lo,hi),u)
    for rate,diff,coeff,pair in V:
        value = decay(positive(rate,u))
        if pair:
            x,y = positive(diff,u)
            value = positive(positive(value,u),(phi(y)[0],phi(x)[1]))
        f,g = mul(value,coeff)
        lo += f
        hi += g
    return lo,hi


@lru_cache(100000)
def price(x):
    i = bisect_right(knots,x)-1
    if i >= len(knots)-1:
        return 0
    a,b = knots[i:i+2]
    return ((b-x)*levels[i]+(x-a)*levels[i+1])//(b-a)


def points(c,d):
    return [c]+knots[bisect_right(knots,c):bisect_right(knots,d)]+[d]


@lru_cache(16)
def controls(a,b):
    # Degree-seven Bernstein coefficients of t^k, scaled by 105*Q^7.
    return [[sum(comb(i,j)*comb(k,j)*(105//comb(7,j))*a**(k-j)*(b-a)**j
                 for j in range(min(k,i)+1))*Q**(7-k)
             for k in (2,3,4,6)] for i in range(8)]


def check(a,b,c,d,q):
    lo,hi = kernel(a,b,c,d)
    h = min(map(price,points(a*c//Q,-(-b*d//Q))))
    # Apply the direct piecewise linear price on every segment. The
    # scaled profile uses its minimum over [ac,bd].
    for u in points(c,d):
        v = (price(u)-q)*105*Q**8
        for t2,t3,t4,t6 in controls(a,b):
            if 2*hi*t2*Q+t3*Q**2-alpha*u*(t3+t4)-h*t6*Q > v:
                return False,lo,hi
    return True,lo,hi


def evaluate(rows):
    result = []
    for i,j,A,B,C,D,top,rem in rows:
        a,b,c,d = A<<97,B<<97,C<<111,D<<111
        q = (top-rem)<<28
        def refine(a,b,c,d,depth):
            ok,lo,hi = check(a,b,c,d,q)
            if ok or depth == 4:
                return int(ok),lo,hi
            t,u = (a+b)//2,(c+d)//2
            halves = ((a,t,c,d),(t,b,c,d)) if depth%2 == 0 else ((a,b,c,u),(a,b,u,d))
            n = 0
            for side in halves:
                count,_,_ = refine(*side, depth+1)
                if not count:
                    return 0,lo,hi
                n += count
            return n,lo,hi
        result.append((i,j,*refine(a,b,c,d,0)))
    return result


def setup(data):
    global ps, ys, knots, levels, matrices, alpha
    j = json.loads(data.read_text())
    ps,ys = [[(fixed(x),fixed(x)) for x in j['cs'][key]] for key in ('p','y')]
    knots,levels = [[fixed(x) for x in j['h'][key]] for key in ('knots','values')]
    alpha = fixed(j['s']['alpha'])
    matrices = [gram(j['cs'][key],key=='E') for key in ('E','Y')]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    parser.add_argument('-j',type=int,choices=range(1,13),default=10)
    parser.add_argument('--output',type=Path,default=Path('build/stage7c4'))
    args = parser.parse_args()
    start = monotonic()
    inventory(args.output)
    setup(args.certificate)
    groups = defaultdict(list)
    for line in (args.output/'remaining_7c3.tsv').read_text().splitlines()[1:]:
        row = tuple(map(int,line.split()))
        groups[row[0]].append(row)
    counts = Counter()
    with get_context('fork').Pool(args.j) as pool, (args.output/'diagnostic.tsv').open('w') as f:
        print('band_index','box_index','subboxes','tuK_lo_2^-128','tuK_hi_2^-128',sep='\t',file=f)
        for batch in pool.imap(evaluate,groups.values()):
            for row in batch:
                print(*row,file=f,sep='\t')
                counts[row[2]] += 1
            f.flush()
    print('subboxes',sorted(counts.items()),'wall_s',round(monotonic()-start,2))
