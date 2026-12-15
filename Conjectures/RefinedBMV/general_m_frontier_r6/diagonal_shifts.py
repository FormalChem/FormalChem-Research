"""Exact chart for equimodular edges, a common shift and independent extreme shifts."""
from collections import Counter,defaultdict
from math import comb
from affine import rows,source,finite,uniform
from quintic import SLOTS,primitive
import json

def chart():
    out=defaultdict(Counter)
    for (i,j,k),r in rows().items():
        for a in range(i+1):
            for b in range(k+1):
                weight=comb(i,a)*comb(k,b)
                rr=out[i+j+k-a-b,a,b]
                for idx,c in enumerate(r):
                    rr[idx]+=c*weight
    return {key:primitive(tuple(r[i] for i in range(len(SLOTS)))) for key,r in sorted(out.items())}

if __name__=='__main__':
    for k,r in chart().items():
        if min(r)>=0:
            continue
        co,_=source(r)
        bad=sum(finite(co,n)[2] for n in range(1,41))
        rec=dict(powers=k,row=r,finite_negative=bad)
        if not bad:
            rec['uniform']=uniform(co,41)
        print(json.dumps(rec,separators=(',',':')),flush=True)
