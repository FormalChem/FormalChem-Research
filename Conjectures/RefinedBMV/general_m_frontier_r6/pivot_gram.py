"""Diagnostic for finite-order cleared Newton coefficient central-edge Grams."""
import argparse,json,sys
from itertools import product
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'assault_quartic'),str(HERE.parent/'general_m_frontier')]
from gram_solver import solve
from gauge import model
from quintic import SLOTS
from pivot_search import coefficient_rows

def assess(r,structure):
    vals={s:w for s,w in zip(SLOTS,r)}
    def weight(w):
        return vals.get(tuple(w.count(i) for i in range(3)),0)
    blocks,var,eq=structure
    # Eliminate path rows whose reflected diagonal has zero coefficient.
    # This is a search constraint (always validated by the final identities).
    new=[]
    for blk in blocks:
        keep=[i for i in range(len(blk)) if weight(var[blk[i,i]])>0]
        if keep:
            new.append(blk[np.ix_(keep,keep)])
    order=[]
    diag=[]
    for b in new:
        for i in range(len(b)):
            for j in range(i,len(b)):
                order.append(b[i,j])
                diag.append((weight(var[b[i,i]]),weight(var[b[j,j]])))
    rows=[]
    for w,counts in eq:
        v=weight(w)
        speed=v or max(r)
        row=[c*np.sqrt((a/speed)*(b/speed)) if (c:=counts.get(p,0)) else 0
             for p,(a,b) in zip(order,diag)]
        if not any(row):
            if v:
                return 'missing',0
            continue
        rows.append(row+[5*v/speed])
    pt,du,info=solve([len(b) for b in new],rows,100,tolerance=1e-9)
    return info['scaled_minimum_eigenvalue'],info['scaled_residual']

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int)
    args=p.parse_args()
    rows,(xs,ys)=coefficient_rows(args.n)
    ss=model(5,3)
    ix=[i for i,r in enumerate(rows) if any(r)]
    for i in ix[::max(1,len(ix)//36)]:
        print(json.dumps(dict(index=divmod(i,len(ys)),gram=assess(rows[i],ss))),flush=True)
