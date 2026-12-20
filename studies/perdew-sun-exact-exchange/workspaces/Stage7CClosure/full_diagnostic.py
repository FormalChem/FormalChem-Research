"""Full signed phase diagnostic. All reported passes are search results.

Use the checked direct polynomial search unchanged. The non-direct terms
have moving rates. For general strips, use interval Hermite polynomials and
the confluent Yukawa factor, with one signed phase Taylor sum per Gram
entry per band. In the small-t region also try the lower-rank expansion
proved in FullSignedSeparable.lean. Only the latter emits Lean witnesses.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from math import factorial
from multiprocessing import get_context
from pathlib import Path
from time import monotonic

import factored_generate as f
import signed_diagnostic as s
from factored_inventory import remaining
from signed_diagnostic import Q, ZERO, add, mul, LAG


def initialize(certificate, output):
    global physical, projected
    f.initialize(certificate, output)
    remaining(output)
    physical = defaultdict(list)
    for line in (output / "remaining_7c5.tsv").read_text().splitlines()[1:]:
        box = tuple(map(int, line.split()))
        physical[box[0]].append(box)
    projected = projections()


def projections():
    # The common radial factors are t³u(p/pi)^(3/2) for a right
    # Gaussian and t²/(4pi) times 1 or 1-exp(-y_i u) for Yukawa.
    rows = []
    for n, blocks in s.matrices:
        for i in range(8 if n == 57 else 15):
            row = []
            for k, gram in blocks:
                if n == 57:
                    left = [0] + [1+7*r for r in range(8)]
                    terms = [(gram[n*r+1+7*i+l], LAG[l][0]) for r in left for l in range(7)]
                else:
                    terms = [(gram[n*i+j+1], (s.ys[j][0] >> 93)**2) for j in range(14)]
                row.append((k, *(sum(z[h]*a for z,a in terms) for h in range(2))))
            rows.append(row)
    # Abel summation, with the contact after the fourteen finite rates.
    y = rows[9:] + [rows[8]]
    for i in reversed(range(14)):
        y[i] = [(k,x+v,z+w) for (k,x,z),(_,v,w) in zip(y[i],y[i+1])]
    return rows[:8] + y


@lru_cache(None)
def phase(m, k):
    return f.trig(m, k)


def series(row, m, radius, n, bits):
    """Signed frequency moments, including the analytic order-n error."""
    terms = []
    err = 0
    for k, x, y in row:
        c, v = phase(m, k)
        terms.append((k, add(f.scale(c, x), f.scale(v, y)), f.sub(f.scale(c, y), f.scale(v, x))))
        err += (abs(x)+abs(y))*k**n
    e = err*radius**n*2*Q//(2**bits*Q**n*factorial(n))+1
    z = ZERO
    for j in reversed(range(n)):
        h = f.dot(f.scale(r[j%2], k**j) for k,*r in terms)
        h = f.divide(h, factorial(j) << bits)
        z = add(f.negate(h) if j%4 >= 2 else h, mul(z, (-radius,radius)))
    return z[0]-e, z[1]+e


def phased_matrix(data, center, radius):
    # signed_diagnostic.strip supplies the centre and radius in log(t).
    n, blocks = data
    m, r = -(center//8), radius//8+3
    # Set only the previously handled direct column to zero.
    return [[series([(k, *g[n*i+j]) for k,g in blocks], m, r, 8, 104)
             if j else ZERO for j in range(n)] for i in range(n)]


@lru_cache(None)
def envelope(i, n):
    m, r, _ = f.table(i,n)
    herm = [series(z,m,r,n,116) for z in projected[:8]]
    e = sum(max(0, mul(x,p)[1]) for x,p in zip(herm,f.pr))
    # Split the 174-bit numerator into exact 116-bit scaled families.
    yuk = []
    for row in projected[8:]:
        h = series([(k,x>>64,y>>64) for k,x,y in row],m,r,n,116)
        l = series([(k,x%2**64,y%2**64) for k,x,y in row],m,r,n,116)
        yuk.append(f.divide(add(f.scale(h,2**64),l),2**58))
    return e,yuk


def small(b,d):
    return b*2**17 <= Q and b*d <= 80*Q


def caps(i,n):
    e,yuk = envelope(i,n)
    # A common upper bound on the moving Hermite and Yukawa errors.
    return (e//Q+382002, [max(0,y)*2**32//(12*Q)+1 for _,y in yuk])


def compact(i,a,b,c,d,n):
    g, y = caps(i,n)
    edges = [ZERO] + [f.sub(f.ONE,f.exp60((r*c >> 17,r*d >> 17))) for r,_ in s.ys] + [f.ONE]
    z = sum(w*(hi[1]-lo[0]) for w,lo,hi in zip(y,edges,edges[1:])) >> 32
    return ((b*b//Q+1)*(z + g*((b*d >> 17)+1)+100) >> 128)+2


@lru_cache(10000)
def general(a,b,c,d):
    return s.kernel(a,b,c << 111,d << 111)[1]


def fit(row, n, cost, **depths):
    # The 7C-5 search takes its analytic remainder from a module global.
    # Scope the replacement to this call, in a process-local worker.
    previous = f.cost
    try:
        f.cost = cost
        return f.fit(row, n, **depths)
    finally:
        f.cost = previous


def search(row,n,strict=False):
    i,_,A,B,C,D,top,rem = row
    a,b = A << 97,B << 97
    if small(b,D):
        if pieces := fit(row, n, lambda k,x,y,c,d: compact(k,x,y,c,d,n), dt=12):
            return "projected", pieces
        # At the final price knot the right endpoint has zero price.
        # Try the opposite radial secant before discarding the box.
        m, _, rows = f.table(i,n)
        side = s.price(C << 111) <= s.price(D << 111)
        basis = f.radial(C,D,side)
        h = f.linefloor(a,b,C,D,side,m,rows,basis)
        if h > 0:
            k = compact(i,a,b,C,D,n)
            hi,end = f.time_bound(m,a,b,f.contracted(rows,basis,0),D if side else C,k)
            if hi + ((top-rem)<<28) <= h << 8:
                return "projected", [(D,h,bisect_right(s.knots,C << 111)-1,side,[(b,end)])]
    if strict:
        return "open", []
    pieces = fit(row, n, lambda _,x,y,c,d: general(x,y,c,d), dt=10, du=0)
    return ("general",pieces) if pieces else ("open",[])


def analyze(rows):
    # Reuse the original interval arithmetic on all non-direct entries.
    previous = s.matrix
    s.strip.cache_clear()
    try:
        s.matrix = phased_matrix
        results = []
        for row in rows:
            i,j = row[:2]
            mode,pieces = search(row,16)
            results.append((i,j,mode,len(pieces),sum(len(v[-1]) for v in pieces)))
        return results
    finally:
        s.matrix = previous
        s.strip.cache_clear()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path, default=Path("build/stage7c6"))
    parser.add_argument("-j", type=int, default=12, choices=range(1,21))
    args = parser.parse_args()
    start = monotonic()
    initialize(args.certificate,args.output)
    passed = total = projected_count = 0
    complete, ready = [], []
    with get_context("fork").Pool(args.j) as pool, (args.output/"diagnostic.tsv").open("w") as out:
        print("band","box","mode","pieces","time_steps",sep="\t",file=out)
        for rows in pool.imap(analyze,physical.values()):
            total += len(rows)
            hit = sum(r[2] != "open" for r in rows)
            k = sum(r[2] == "projected" for r in rows)
            passed += hit
            projected_count += k
            if hit == len(rows):
                complete.append(rows[0][0])
            if k == len(rows):
                ready.append((rows[0][0],sum(r[3] for r in rows)))
            for row in rows:
                print(*row,sep="\t",file=out)
            out.flush()
    print("boxes",passed,"/",total,"complete",len(complete),"/",len(physical),complete)
    print("projected",projected_count,"complete",sorted(ready,key=lambda v:v[1]))
    print("wall_s",round(monotonic()-start,2))
