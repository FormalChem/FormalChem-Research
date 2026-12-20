"""Exact signed occupation forms on ordered edge and diagonal charts."""
from collections import Counter,defaultdict
from itertools import permutations
from functools import cache
from quintic import EDGES,SLOTS,walks,primitive
from affine import rows,source,finite,uniform
import json
from math import gcd
from pathlib import Path

HERE=Path(__file__).resolve().parent
def uniform_diagonal(k=2):
    result=set()
    # z_i = k max_e |B_e| + s. A common diagonal, arbitrary edges and phases.
    ds=(tuple([k,k,k,1]),)*3
    for perm in permutations(range(3)):
        es=[tuple(int(j>=idx and j<3) for j in range(4)) for idx in perm]
        cell=defaultdict(Counter)
        for (slot,z,p,t),c in walks().items():
            if slot not in SLOTS:
                continue
            terms={tuple([0]*4):(-1)**t*c}
            for ell,power in zip(ds+tuple(es),z+tuple(2*e+t for e in p)):
                for _ in range(power):
                    n=Counter()
                    for a,coeff in terms.items():
                        for i,b in enumerate(ell):
                            if b:
                                ex=list(a);ex[i]+=1
                                n[tuple(ex)]+=b*coeff
                    terms=n
            for ex,coeff in terms.items():
                cell[ex][slot]+=coeff
        for row in cell.values():
            r=tuple(row[s] for s in SLOTS)
            if min(r)<0:
                result.add(primitive(r))
    return sorted(result)

def minimal(rows):
    # Keep rows not exactly dominated by a nonnegative combination of others.
    import numpy as np
    from fractions import Fraction as Q
    from scipy.optimize import linprog
    keep=list(rows)
    for row in rows:
        other=[r for r in keep if r!=row]
        if not other:
            continue
        a=np.array(other).T
        sol=linprog(np.ones(len(other)),A_ub=a,b_ub=row,bounds=(0,None),method='highs',options={'threads':1})
        if not sol.success:
            continue
        c=[Q(float(v)).limit_denominator(1000000) for v in sol.x]
        if min(c)>=0 and all(sum(v*b for v,b in zip(c,col))<=w for col,w in zip(zip(*other),row)):
            keep.remove(row)
    return keep

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('k',type=int)
    opts=ap.parse_args()
    rs=uniform_diagonal(opts.k)
    keep=minimal(rs)
    print(json.dumps(dict(k=opts.k,rows=len(rs),retained=len(keep))),flush=True)
    for row in keep:
        co,den=source(row)
        signs=[finite(co,n) for n in range(1,41)]
        rec=dict(row=row,den=den,finite_negative=sum(v[2] for v in signs))
        if not rec['finite_negative']:
            rec['uniform']=uniform(co,41)
        print(json.dumps(rec,separators=(',',':')),flush=True)
