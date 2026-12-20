"""Verify the PSD cone charts by point-independent directed walks and exact arithmetic."""
from collections import Counter,defaultdict
from itertools import product,permutations
from math import comb,gcd,prod
from fractions import Fraction as F
from pathlib import Path
from functools import cache
import sys
from verify import read,report
R6 = str(Path(__file__).resolve().parent.parent / "general_m_frontier_r6")
if R6 not in sys.path:
    sys.path.insert(0, R6)
from check_affine import check,SLOTS

@cache
def simplex():
    out=defaultdict(Counter)
    for w in product(range(3),repeat=5):
        slot=tuple(w.count(i) for i in range(3))
        if max(slot)==5:continue
        # Each off-diagonal entry of T I - s s^T contributes a minus and
        # one half exponent at either endpoint; diagonal loops sum t_j, j!=i.
        e=[0,0,0,0];opt=[];sign=1
        for i,j in zip(w,w[1:]+w[:1]):
            if i==j:opt.append([k for k in range(4) if k!=i])
            else:e[i]+=1;e[j]+=1;sign=-sign
        assert all(v%2==0 for v in e)
        for a in product(*opt):
            out[tuple(v//2+a.count(k) for k,v in enumerate(e))][slot]+=sign
    return {k:tuple(row[s] for s in SLOTS) for k,row in out.items()}

@cache
def sector():
    rows=simplex()
    orderrows=set()
    for order in permutations(range(3)):
        if order.index(2)>order.index(1):continue
        # v_low=g, v_mid=g+h, v_high=g+h+j. Expand with literal choices
        # at all five visited slots, independently of the generator's binomials.
        tables=[]
        for s in SLOTS:
            opts=[((0,1,2) if i==order[0] else (0,1) if i==order[1] else (0,)) for i in range(3) for _ in range(s[i])]
            tables.append(Counter((v.count(0),v.count(1),v.count(2)) for v in product(*opts)))
        for r in rows.values():
            for ex in set().union(*(t.keys() for t in tables)):
                v=tuple(x*t[ex] for x,t in zip(r,tables))
                if min(v)<0:
                    g=gcd(*v);orderrows.add(tuple(x//g for x in v))
    return orderrows

def affine_sector():
    rec=read('sector_rows.json');rs=list(map(tuple,rec['rows']))
    assert set(rs)==sector() and len(rs)==len(set(rs))
    keep=set(map(tuple,rec['retained']));known=set(keep)
    # Generation eliminates earlier rows in favor of later rows. Check the
    # exact inequalities in reverse order to exclude circular dependencies.
    for v in reversed(rec['domination']):
        i=v['row'];ls=[(rs[j],F(q)) for j,q in v['donors']]
        assert all(r in known and q>=0 for r,q in ls)
        assert all(sum(r[j]*q for r,q in ls)<=z for j,z in enumerate(rs[i]))
        known.add(rs[i])
    assert known==sector()
    total=0
    for i,r in enumerate(rec['retained']):
        z=check(r,41,(0,0))
        total+=z['integer_coefficients']
        report(check='affine_sector_row',row=i,**z)
    report(check='quintic_psd_cone',simplex_monomials=len(simplex()),signed_primitive_rows=len(rs),dominated=len(rs)-len(keep),certified_rows=len(keep),tail_integer_coefficients=total,finite_orders_per_row=40,tail_start=41,negative=0)

def independent_weights(n):
    # Multiply the five geometric-series factors, retaining powers of
    # formal X,Y with fifth roots a=(1,X,XY). Then use finite differences
    # of monomials, i.e. coefficients of X=1+x and Y=1+y.
    result=[]
    for s in SLOTS:
        h=[Counter({(0,0):1})]+[Counter() for i in range(n)]
        for i,v in enumerate(s):
            a,b=((0,0),(5,0),(5,5))[i]
            for _ in range(v):
                for j in range(1,n+1):
                    for (u,k),c in h[j-1].items():h[j][u+a,k+b]+=c
        h[n][n*(5-s[0]),n*s[2]]-=comb(n+4,4)
        q={(i,j):sum(c*comb(u,i)*comb(v,j) for (u,v),c in h[n].items() if u>=i and v>=j) for i in range(5*n+1) for j in range(5*n+1)}
        result.append(q)
    return [tuple(w[key] for w in result) for key in product(range(5*n+1),repeat=2)]

def witnesses():
    records=read('root_coefficient_witnesses.json')
    for rec in records:
        n=rec['n'];u=rec['u'];t=rec['t'];a,b=rec['powers']
        weights=independent_weights(n)
        assert all(min(w)>=0 for w in weights)
        W=weights[a*(5*n+1)+b]
        rows=simplex()
        value=sum(prod(x**p for x,p in zip(t,k))*sum(c*z*prod(x**p for x,p in zip(u,s)) for c,z,s in zip(r,W,SLOTS)) for k,r in rows.items())
        assert value==rec['coefficient']<0 and min(t[:3])>0 and t[3]==0 and min(u)>0
        ratios=[]
        for r in rows.values():
            if min(r)>=0:continue
            for w in weights:
                pos=sum(max(c,0)*z for c,z in zip(r,w));neg=sum(max(-c,0)*z for c,z in zip(r,w))
                if neg:ratios.append(F(pos,neg))
        ratio=min(ratios)
        assert ratio>1
        report(check='ordered_root_coefficient_and_congruence',n=n,powers=[a,b],rank=2,coefficient=value,min_positive_to_adverse_ratio=str(ratio))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('exact assertions required')
    for k in sys.argv[1:]:
        {'all_n':affine_sector,'witnesses':witnesses}[k]()
