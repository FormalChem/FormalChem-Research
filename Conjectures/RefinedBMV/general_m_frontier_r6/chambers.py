"""Order the three graph edges and congruence parameters in the quintic reduction."""
from itertools import permutations
from collections import Counter,defaultdict
from functools import cache
from math import comb
from quintic import SLOTS, primitive,laplacian_rows,weight

def expand(k,order):
    h,m,l=order
    for i in range(k[h]+1):
        for j in range(k[h]+k[m]-i+1):
            yield (i,j,sum(k)-i-j),comb(k[h],i)*comb(k[h]+k[m]-i,j)

@cache
def forms():
    rows=set()
    for edges in permutations(range(3)):
        polys=defaultdict(Counter)
        for g,r in laplacian_rows().items():
            for e,v in expand(g[:3],edges):
                p=polys[e+g[3:]]
                for s,c in r.items():
                    p[s]+=c*v
        for p in polys.values():
            if min(p.values())>=0:
                continue
            for order in permutations(range(3)):
                rr=defaultdict(Counter)
                for s,c in p.items():
                    for k,w in expand(s,order):
                        rr[k][s]+=w*c
                for r in rr.values():
                    if min(r.values())<0:
                        rows.add(primitive(tuple(r[k] for k in SLOTS)))
    return sorted(rows)

if __name__=='__main__':
    rows=forms()
    print('rows',len(rows))
    for n in (1,5,6,7,64):
        for root in ((1,2,4),(1,1,2),(1,2,2),(7,8,9)):
            vals=[sum(c*weight(k,n,root) for c,k in zip(r,SLOTS)) for r in rows]
            print(n,root,sum(v<0 for v in vals))
