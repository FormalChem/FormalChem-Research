"""Choose constant positive edge scales and validate the exact chart decompositions."""
from cone import *
from itertools import product
from collections import Counter


def scaled(certs,a,b):
    return [(p,g,r*a**(int(g[0])-int(p[0]))*b**(int(g[1])-int(p[1]))) for p,g,r in certs]


def cover(certs,a,b):
    changed=scaled(certs,a,b)
    return {row:decompose(row,changed) for row in set(charts().values())}


def select_scale(certs):
    scales=[Q(1,2),Q(2,3),Q(3,4),Q(4,5),Q(1),Q(5,4),Q(4,3),Q(3,2),Q(2),Q(5,2),Q(3),Q(4)]
    best=0;best_ab=None
    for a,b in product(scales,repeat=2):
        count=sum(v is not None for v in cover(certs,a,b).values())
        if count>best:
            best=count;best_ab=(a,b)
        if count==88:break
    return best,best_ab


def trim(candidates,ab):
    best_count=sum(v is not None for v in cover(candidates,*ab).values())
    keep=candidates[:]
    def cost(c):
        p,g,r=c
        return sum(abs(int(a)-int(b)) for a,b in zip(p,g))+int(p[0]!=g[0])+int(p[1]!=g[1])
    for c in sorted(candidates,key=cost,reverse=True):
        nxt=[a for a in keep if a!=c]
        if sum(v is not None for v in cover(nxt,*ab).values())==best_count:keep=nxt
    return keep


if __name__=='__main__':
    import json
    from math import ceil
    rows=[json.loads(l) for l in open('ratios128.log')]
    bounds=[]
    for p,g,r in rows:
        if r is None or r[1] is not None:continue
        hi=max(1,ceil(r[0]*1.15*16))/Q(16)
        bounds.append((p,g,hi))
    best,ab=select_scale(bounds)
    print(best,ab,trim(bounds,ab))
