"""Choose small integer graph data giving genuinely negative cleared Newton pivots."""
from itertools import product
from math import prod
import json
import numpy as np
from pivot_search import coefficient_rows
from quintic import SLOTS,walks,EDGES

def rows_for_graph(g):
    d=[sum(r for r,e in zip(g,EDGES) if i in e) for i in range(3)]
    row=[0]*len(SLOTS)
    for (s,z,p,t),c in walks().items():
        if s in SLOTS:
            row[SLOTS.index(s)]+=c*prod(a**k for a,k in zip(d,z))*prod(a**(2*k+t) for a,k in zip(g,p))*(-1)**t
    return row

def find(n):
    rows,axes=coefficient_rows(n)
    coeff=np.array([[v/max(r) if max(r) else 0. for v in r] for r in rows])
    pairs=sorted(product(range(1,21),range(1,16)),key=sum)
    weights=np.array([[u**i*v**j for i,j,k in SLOTS] for u,v in pairs])
    gs=sorted(product(range(1,25),range(1,7),range(1,7)),key=lambda g:(max(g),sum(g)))
    for g in gs:
        base=rows_for_graph(g)
        targets=weights*np.array(base)[None,:]
        signs=coeff@targets.T
        ids=np.argwhere(signs< -1e-7)
        if not len(ids):
            continue
        i,j=min(ids,key=lambda ij:(sum(pairs[ij[1]]),int(ij[0])))
        u,v=pairs[j]
        z=sum(c*b*u**s[0]*v**s[1] for c,b,s in zip(rows[i],base,SLOTS))
        if z<0:
            return dict(n=n,edge_weights=g,diagonal_slack=[0,0,0],squared_congruence=[u,v,1],
                        index=divmod(int(i),len(axes[1])),value=str(z))
    raise ValueError('no smaller integer witness')

if __name__=='__main__':
    for n in (6,7):
        print(json.dumps(find(n)),flush=True)
