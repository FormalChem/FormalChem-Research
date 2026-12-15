"""Directed decimal enclosures of spectral weights and simplicial charts of the quintic."""
from collections import Counter
from decimal import Context, Decimal, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
import argparse
import json
import sys

base = Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'general_m_frontier_r2'))
from quartic import EDGES, Poly, quintic

F, U, N = [Context(prec=160, rounding=r, Emin=-9999999, Emax=9999999)
           for r in (ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN)]


class Interval:
    def __init__(self, lo, hi=None):
        self.lo=Decimal(lo)
        self.hi=Decimal(hi) if hi is not None else self.lo

    def __add__(self,b):
        if not isinstance(b,Interval): b=Interval(b)
        return Interval(F.add(self.lo,b.lo), U.add(self.hi,b.hi))
    __radd__=__add__

    def __sub__(self,b):
        if not isinstance(b,Interval): b=Interval(b)
        return Interval(F.subtract(self.lo,b.hi),U.subtract(self.hi,b.lo))
    def __rsub__(self,b):
        return Interval(b)-self

    def __mul__(self,b):
        if not isinstance(b,Interval): b=Interval(b)
        if self.lo>=0 and b.lo>=0:
            return Interval(F.multiply(self.lo,b.lo),U.multiply(self.hi,b.hi))
        pairs=list(product((self.lo,self.hi),(b.lo,b.hi)))
        return Interval(min(F.multiply(x,y) for x,y in pairs), max(U.multiply(x,y) for x,y in pairs))
    __rmul__=__mul__

    def __truediv__(self,b):
        if not isinstance(b,Interval): b=Interval(b)
        if b.lo<=0<=b.hi: raise ZeroDivisionError
        return self*Interval(F.divide(1,b.hi),U.divide(1,b.lo))

    def exp(self):
        # Decimal.exp is correctly rounded to nearest, independently of context rounding.
        return Interval(F.next_minus(N.exp(self.lo)), U.next_plus(N.exp(self.hi)))


def precision(digits):
    for c in (F,U,N):
        c.prec=digits


def rational(x):
    x=Fraction(x)
    return Interval(x.numerator)/x.denominator


def weight(h,n):
    nodes=tuple(sorted(h))
    if nodes[0]==nodes[3]:return Interval(0)
    exp=lambda x:rational(x).exp()
    if n is None:
        base=[rational(x) for x in nodes]
        vals=[exp(x) for x in nodes]
    else:
        base=[exp(x/n) for x in nodes]
        vals=[exp(x*(n+3)/n) for x in nodes]
    for k in (1,2,3):
        nxt=[]
        for i in range(4-k):
            x=nodes[i]
            if x!=nodes[i+k]:
                y=(vals[i+1]-vals[i])/(base[i+k]-base[i])
            elif n is None:
                y=exp(x)/factorial(k)
            else:
                y=comb(n+3,k)*exp(x*(n+3-k)/n)
            nxt.append(y)
        vals=nxt
    return (6*vals[0] if n is None else vals[0]/comb(n+3,3))-exp(sum(nodes)/4)


def constants(a,b,n):
    h=(0,-Fraction(a),-Fraction(a)-Fraction(b))
    @lru_cache(None)
    def entry(idx):
        nodes=tuple(Fraction(h[i]) for i in idx)
        shift=max(nodes)
        return rational(shift).exp()*weight(tuple(x-shift for x in nodes),n)
    return lambda *idx:entry(tuple(sorted(idx)))


def target(w,gamma):
    p=[Poly({tuple(int(i==j) for j in range(3)):1}) for i in range(3)]
    d=[Poly() for _ in EDGES]
    off=[]
    c=Poly()
    for e,(i,j) in enumerate(EDGES):
        d[i]+=p[e].scaled(w(i,i,i,j))
        d[j]+=p[e].scaled(w(i,j,j,j))
        a=w(i,i,j,j)/2
        off.append(p[e].scaled(a))
        c+=(p[e]*p[e]).scaled(a)
        c+=(p[(e+1)%3]*p[(e+2)%3]).scaled(w(3-i-j,3-i-j,i,j))
    det=d[0]*d[1]*d[2]+(off[0]*off[1]*off[2]).scaled(2)
    for e,(i,j) in enumerate(EDGES):
        det-=d[3-i-j]*off[e]*off[e]
    return quintic(w)-(det*c).scaled(gamma)


@lru_cache(None)
def chart(k,order):
    # p[order[0]]/s0 = x+y+z, p[order[1]]/s1 = y+z, p[order[2]]/s2 = z.
    a,b,c=(k[i] for i in order)
    terms=Counter()
    for x in range(a+1):
        for y in range(a-x+1):
            for j in range(b+1):
                terms[x,y+j,5-x-y-j]+=comb(a,x)*comb(a-x,y)*comb(b,j)
    return terms


def chart_tables(poly,axes):
    powers=[[Interval(1)] for _ in axes]
    for i,axis in enumerate(axes):
        for _ in range(5):
            powers[i].append(powers[i][-1]*axis)
    scaled={k:v*powers[0][k[0]]*powers[1][k[1]]*powers[2][k[2]] for k,v in poly.items()}
    tables=[]
    for order in permutations(range(3)):
        table={}
        for k,v in scaled.items():
            for t,factor in chart(k,order).items():
                table[t]=table.get(t,0)+v*factor
        tables.append(table)
    return tables


def signs(poly,axes):
    least=min(x.lo for table in chart_tables(poly,axes) for x in table.values())
    return least>=0,least


def one(row):
    precision(row['digits']+50)
    a,b=map(Fraction,[row['alpha'],row['beta']])
    n=None if row['n']=='infinity' else row['n']
    w=constants(a,b,n)
    axes=[Interval(row[k]).exp() for k in ('log_p12_over_p23','log_p13_over_p23')]+[Interval(1)]
    pg=target(w,Interval(0))
    qg=pg-target(w,Interval(1))
    pp=chart_tables(pg,axes)
    qq=chart_tables(qg,axes)
    ratios=[]
    for table,other in zip(pp,qq):
        for k,v in table.items():
            assert other[k].lo>0
            ratios.append((v/other[k]).lo)
    gamma=min(ratios)
    ok=gamma>0
    # Enclose the actual deficit independently at the single reported witness.
    powers=[[Interval(1)] for s in axes]
    for s,p in zip(axes,powers):
        for _ in range(5):p.append(s*p[-1])
    def value(poly):
        return sum(v*powers[0][k[0]]*powers[1][k[1]]*powers[2][k[2]] for k,v in poly.items())
    numerator=value(pg)
    denominator=value(qg)
    witness=numerator/denominator
    return dict(n=row['n'],alpha=row['alpha'],beta=row['beta'],proved=ok,
                lower_bound_on_one_minus_sup_ratio=str(Context(prec=65,rounding=ROUND_FLOOR).plus(gamma)) if ok else None,
                witness_deficit_upper=str(Context(prec=62,rounding=ROUND_CEILING).plus(witness.hi)),
                witness_deficit_lower=str(Context(prec=62,rounding=ROUND_FLOOR).plus(witness.lo)),
                chart_count=6, relative_factor=str(Context(prec=65,rounding=ROUND_FLOOR).divide(gamma,witness.hi)) if ok else None)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('files',nargs='+')
    parser.add_argument('--workers',type=int,choices=[1,2,3],default=1)
    args=parser.parse_args()
    records=[json.loads(line) for filename in args.files for line in Path(filename).read_text().splitlines()]
    if args.workers==1:
        for row in records:
            print(json.dumps(one(row)),flush=True)
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=args.workers) as workers:
            for result in workers.map(one,records,chunksize=2):
                print(json.dumps(result),flush=True)
