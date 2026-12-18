"""Pare down scalar comparisons by exact conic domination before the all-n replay."""
from cone_orders import *
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def reduce(rows):
    keep=list(rows); cert={}
    for r in rows:
        other=[s for s in keep if s!=r]
        M=np.array(other).T
        res=linprog(np.ones(len(other)),A_ub=M,b_ub=r,bounds=(0,None),method='highs',options={'threads':1})
        if not res.success:continue
        factors=[(s,F(float(x)).limit_denominator(1000000)) for s,x in zip(other,res.x) if x>1e-10]
        if all(c>=0 for s,c in factors) and all(sum(s[j]*c for s,c in factors)<=v for j,v in enumerate(r)):
            keep.remove(r);cert[r]=factors
    return keep,cert
if __name__=='__main__':
    rows=sorted(set.union(*(set(rows_for(order)) for order in [(0,2,1),(2,0,1),(2,1,0)])))
    keep,cert=reduce(rows)
    print('rows',len(rows),'undominated',len(keep),flush=True)
    base=dict(rows=rows,retained=keep,domination=[dict(row=rows.index(r),donors=[(rows.index(s),str(c)) for s,c in co]) for r,co in cert.items()])
    (HERE/'sector_rows.json').write_text(json.dumps(base,separators=(',',':'))+'\n')
    for i,r in enumerate(keep):
        co,_=source(r)
        neg=[n for n in range(1,41) if finite(co,n)[2]]
        rec=None if neg else uniform(co,41)
        print(json.dumps(dict(i=i,finite_negative_orders=neg,uniform=rec)),flush=True)
