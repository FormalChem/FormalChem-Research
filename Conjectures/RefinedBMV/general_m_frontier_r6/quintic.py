"""Exact closed-walk and scaled graph Laplacian reductions in three dimensions."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product,permutations,combinations
from math import comb,prod,gcd
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
EDGES=list(combinations(range(3),2))
SLOTS=sorted({tuple(w.count(i) for i in range(3)) for w in product(range(3),repeat=5) if len(set(w))>1})

def walks():
    raw=Counter()
    for w in product(range(3),repeat=5):
        count=Counter(tuple(sorted((i,j))) for i,j in zip(w,w[1:]+w[:1]))
        z=tuple(count[i,i] for i in range(3))
        p=tuple(count[e]//2 for e in EDGES)
        parity={count[e]%2 for e in EDGES}
        assert len(parity)==1
        tri=parity.pop()
        slot=tuple(w.count(i) for i in range(3))
        raw[slot,z,p,tri]+=1
    return raw

@cache
def laplacian_rows():
    # g01,g02,g12,s0,s1,s2. Each off-diagonal equals -g_ij.
    cells=defaultdict(Counter)
    for (slot,z,p,t),mult in walks().items():
        if slot not in SLOTS:
            continue
        g=[2*x+t for x in p]+[0]*3
        factors=[[j for j,e in enumerate(EDGES) if i in e]+[3+i] for i in range(3) for _ in range(z[i])]
        for picks in product(*factors):
            k=g.copy()
            for j in picks:
                k[j]+=1
            cells[tuple(k)][slot]+=mult*(-1)**t
    return cells

def primitive(row):
    g=gcd(*map(abs,row))
    return tuple(c//g for c in row) if g else tuple(row)

@cache
def charts():
    # positive vertex congruences u[hi]>=u[mid]>=u[lo]>=0
    rows=set()
    for cell in laplacian_rows().values():
        if not any(c<0 for c in cell.values()):
            continue
        for h,m,l in permutations(range(3)):
            for i in range(6):
                for j in range(6-i):
                    r=tuple(cell.get(k,0)*comb(k[h],i)*comb(k[h]+k[m]-i,j) if i<=k[h] else 0
                            for k in SLOTS)
                    if min(r)<0:
                        rows.add(primitive(r))
    return sorted(rows)

@cache
def weight(slot,n,root):
    h=[1]+[0]*n
    for i,c in enumerate(slot):
        for _ in range(c):
            for k in range(1,n+1):
                h[k]+=root[i]**5*h[k-1]
    return h[-1]-comb(n+4,4)*prod(x**(n*c) for x,c in zip(root,slot))

if __name__=='__main__':
    rows=charts()
    print('monomials',len(walks()),'laplacian cells',len(laplacian_rows()),'signed linear forms',len(rows))
    for n in (1,2,5,6,7,17,64):
        for root in [(1,2,4),(1,2,2),(1,1,2),(7,8,9)]:
            vals=[sum(c*weight(k,n,root) for c,k in zip(r,SLOTS)) for r in rows]
            print(n,root,'negative',sum(v<0 for v in vals),'of',len(rows))
    (HERE/'quintic_expansion.json').write_text(json.dumps([dict(visits=k,diagonal=z,edge_pairs=p,triangle=t,multiplicity=v)
                                        for (k,z,p,t),v in sorted(walks().items())],indent=1)+'\n')
