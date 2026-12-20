"""Measure low-order Lobatto certificates against the original leaf targets.

The external Stage 7B2 archive provides panel.py and its 192-bit Arb kernel.
The diagnostic uses ideal interval evaluation and rounds the final upper
controls outward, so does not include roundoff inside a Lean fixed-point
implementation. The two profile minorants are exact affine functions.
"""
import argparse
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import comb
from multiprocessing import get_context
from pathlib import Path
import sys

from general_inventory import inventory


DEGREES = (2, 3, 4, 6, 8)
BITS = (64, 80, 96, 128)


def transform(n, degree):
    from panel import ar, arb, arb_mat, fmpq
    seq = range(n+1)
    cos = [arb.cos_pi_fmpq(fmpq(i,n)) for i in seq]
    w = [1 if 0 < i < n else F(1,2) for i in seq]
    dct = arb_mat([[ar(2*w[i]*w[j]/F(n))*cos[n-abs(n-i*j%(2*n))] for j in seq] for i in seq])
    convert = arb_mat([[ar(F(sum((-1)**(i-h)*comb(2*i,2*h)*comb(degree-i,k-h)
                                for h in range(min(i,k)+1)),comb(degree,k)))
                        for i in seq] for k in range(degree+1)])
    return [(x+1)/2 for x in cos], convert*dct


def band(i):
    from panel import ar, arb_mat, line, Radial, r0, tcoeff
    a,b = (F(records[i][k]) for k in ('tlo','thi'))
    ts = [tcoeff(a,b,k) for k in (6,7)]
    base,slope = budget.envelope(b)
    cache = {}
    def radial(x):
        if x not in cache:
            cache[x] = Radial(kernel,ar(a)+ar(b-a)*(tables[x[0]][0][x[1]] if isinstance(x,tuple) else x))
        return cache[x]

    left, right = radial(0),radial(1)
    rows = []
    for _,j,A,B,C,D,top,err in cells[i]:
        c,d = F(C,2**17),F(D,2**17)
        if (a,b) != (F(A,2**31),F(B,2**31)):
            raise ValueError((i,j))
        sd,yd = map(ar,line(budget.profile,c,d))
        ss,ys = map(ar,line(budget.profile,a*c,b*d))
        goal = ar(F(err-top,2**100))
        # Every tensor contains these four corners. Discard impossible
        # degrees before evaluating any inner nodes.
        corners = [r.value(x)-sd*x-yd-r.t**6*(ss*r.t*x+ys)
                   for r in (left,right) for x in (ar(c),ar(d))]
        available = goal-max(x.lower() for x in corners)
        ru = max(r0,c/2)
        M = base+slope*ar(d+ru)
        codes = []
        for n in DEGREES:
            # Cauchy + Lobatto node product, time operator norm <= 6.
            loss = M*(4*ar((b-a)/(2*a))**(n+1) + 24*ar((d-c)/(4*ru))**(n+1))
            mask = 0
            if not available < loss:
                nodes,T,R = tables[n]
                xs = [ar(c)+ar(d-c)*x for x in nodes]
                grid = arb_mat([[radial((n,k)).value(x) for x in xs] for k in range(n+1)])
                controls = T*grid*R
                upper = max((controls[k,h]-(yd+ys*ts[0][k])-
                             (sd+ss*ts[1][k])*ar(c+(d-c)*h/n)).upper()
                            for k in range(17) for h in range(n+1))
                for k,bits in enumerate(BITS):
                    rounded = (upper*2**bits).upper().ceil()/2**bits
                    if rounded+loss <= goal:
                        mask |= 1<<k
            codes.append(mask)
        rows.append((i,j,float(available.upper()),*codes))
    return rows


def main():
    global budget,kernel,records,cells,tables
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('--output',type=Path,default=Path('build/stage7c8'))
    parser.add_argument('-j',type=int,default=3,choices=range(1,25))
    args=parser.parse_args()
    sys.path.insert(0,str(args.archive.resolve()))
    from panel import Budget,Kernel,strict
    from replay import data_cs
    inventory(args.output)
    cert = strict(args.archive/'unpol7_cert.json')
    data = strict(args.archive/'unpol7_stage7.json')
    if (data_cs(cert) != data['cs'] or cert['alpha'] != data['s']['alpha']
            or cert['knots'] != data['h']['knots'] or cert['h'] != data['h']['values']):
        raise ValueError('inconsistent certificate')
    records=data['s']['bands']
    budget,kernel=Budget(cert),Kernel(cert)
    cells=defaultdict(list)
    for row in (args.output/'remaining_7c7.tsv').read_text().splitlines()[1:]:
        z=tuple(map(int,row.split()))
        cells[z[0]].append(z)
    tables={n:(*transform(n,16),transform(n,n)[1].transpose()) for n in DEGREES}
    counts,complete=Counter(),Counter()
    with get_context('fork').Pool(args.j) as pool, (args.output/'degrees.tsv').open('w') as f:
        print('band','box','corner_slack',*DEGREES,sep='\t',file=f)
        for rows in pool.imap(band,sorted(cells)):
            for row in rows:
                print(*row,sep='\t',file=f)
            f.flush()
            for k,n in enumerate(DEGREES):
                for h,bits in enumerate(BITS):
                    p=sum((row[3+k]>>h)&1 for row in rows)
                    counts[n,bits]+=p
                    complete[n,bits]+=int(p==len(rows))
    for n in DEGREES:
        print(n,*(f'{b}b={counts[n,b]}/{complete[n,b]}' for b in BITS))


if __name__=='__main__':
    main()
