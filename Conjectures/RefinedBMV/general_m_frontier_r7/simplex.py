"""Occupation rows for scalar diagonal minus one PSD rank-one term."""
from collections import Counter,defaultdict
from itertools import product
from math import gcd
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
R6 = str(Path(__file__).resolve().parent.parent / "general_m_frontier_r6")
if R6 not in sys.path:
    sys.path.insert(0, R6)
from quintic import SLOTS,walks,primitive
from affine import source,finite,uniform

def simplex_rows():
    out=defaultdict(Counter)
    # t_i>=0, T=sum(t0,t1,t2,t3).  B=T I - s s^T, s_i=sqrt(t_i).
    for (slot,z,p,tri),c in walks().items():
        if slot not in SLOTS:continue
        base=[slot[i]-z[i] for i in range(3)]+[0]
        choices=[[j for j in range(4) if j!=i] for i in range(3) for _ in range(z[i])]
        for js in product(*choices):
            k=tuple(v+js.count(i) for i,v in enumerate(base))
            out[k][slot]+=c*(-1)**tri
    return {k:tuple(r[s] for s in SLOTS) for k,r in out.items()}

if __name__=='__main__':
    rows=simplex_rows()
    rec={}
    for key,r in sorted(rows.items()):
        if min(r)>=0:continue
        row=primitive(r)
        if row not in rec:
            co,_=source(row)
            bad=[n for n in range(1,41) if finite(co,n)[2]]
            summary=None if bad else uniform(co,41)
            rec[row]=(bad,summary)
        print(key,row,rec[row],flush=True)
