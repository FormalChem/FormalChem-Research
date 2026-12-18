"""Exact coefficient tests on the full PSD diagonal-minus-rank-one coordinate charts."""
from simplex import *
from itertools import permutations
from functools import cache
from math import comb,prod
@cache
def coordinates(n):
    # Roots (1,x,xy), x=1+u, y=1+v. All powers and operations are integral.
    pol=[]
    for s in SLOTS:
        rr=Counter()
        for b in range(n+1):
            for c in range(n+1-b):
                f=prod(comb(v+k-1,v) if k else int(v==0) for v,k in zip((n-b-c,b,c),s))
                rr[5*(b+c),5*c]+=f
        rr[n*(5-s[0]),n*s[2]]-=comb(n+4,4)
        yy={(i,j):sum(v*comb(b,j) for (a,b),v in rr.items() if a==i and b>=j) for i in range(5*n+1) for j in range(5*n+1)}
        pol.append([sum(yy[a,j]*comb(a,i) for a in range(i,5*n+1)) for i in range(5*n+1) for j in range(5*n+1)])
    return list(zip(*pol))
def rows_for(order,degree=0):
    h,m,l=order
    old=simplex_rows()
    for _ in range(degree):
        nxt=defaultdict(lambda:[0]*len(SLOTS))
        for k,v in old.items():
            for i in range(4):
                key=tuple(a+(i==j) for j,a in enumerate(k))
                for j,x in enumerate(v):nxt[key][j]+=x
        old=nxt
    rows=set()
    for r in old.values():
        if min(r)>=0:continue
        for i in range(6):
            for j in range(6-i):
                w=primitive(tuple(x*comb(s[h],i)*comb(s[h]+s[m]-i,j) if i<=s[h] else 0 for x,s in zip(r,SLOTS)))
                if min(w)<0:rows.add(w)
    return sorted(rows)
def assess(n,order,degree):
    forms=rows_for(order,degree)
    coeff=coordinates(n)
    bad=[]
    for r in forms:
        terms=[(j,c) for j,c in enumerate(r) if c]
        y=next((i for i,z in enumerate(coeff) if sum(z[j]*c for j,c in terms)<0),None)
        if y is not None:bad.append((r,divmod(y,5*n+1)))
    return len(forms),bad
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        for order in permutations(range(3)):
            count,bad=assess(n,order,0)
            print(n,order,count,len(bad),bad[:1],flush=True)
