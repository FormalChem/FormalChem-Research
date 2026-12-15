"""Find orbit-wise rational rotation fractions for a whole interval of weights."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import argparse
import json
import sys

import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'general_m_frontier'))
sys.path.insert(0,str(HERE.parent/'assault_quartic'))
from gauge import model
from gram_solver import solve
from spectral_bounds import enclosure
from check_grid import verify_box

def search(m,spectra,left,right,radius,structure):
    blocks,variables,equations=structure
    values={}
    for w,counts in equations:
        slot=tuple(sorted(spectra[i] for i in w))
        lower,upper=enclosure(slot,left,right,radius)
        values[w]=float((lower+upper)/2)
    t=np.array([values[k] for k in variables])
    scales=t.copy()
    for b in blocks:
        diagonal=np.sqrt(t[b.diagonal()])
        scales[b]=diagonal[:,None]*diagonal[None,:]
    # gram_solver packs the upper triangle row by row.
    order=[int(b[i,j]) for b in blocks for i in range(len(b)) for j in range(i,len(b))]
    rows=[]
    for w,counts in equations:
        row=np.zeros(len(variables))
        for j,c in counts.items():
            row[j]=c*scales[j]/values[w]
        rows.append(np.r_[row[order],m])
    point,_,info=solve([len(b) for b in blocks],rows,100)
    if info['scaled_minimum_eigenvalue']<=0 or info['scaled_residual']>1e-6:
        raise ValueError(info)
    factor=np.empty(len(variables))
    factor[order]=point*scales[order]/t[order]
    c=[Q(round(x*10**7),10**7) for x in factor]
    for w,row in equations:
        p=max(row,key=row.get)
        c[p]+=(m-sum(k*c[j] for j,k in row.items()))/row[p]
    table=[[[str(c[j]) for j in row[:i+1]] for i,row in enumerate(b)] for b in blocks]
    box=dict(left=left,right=right,fractions=table)
    return box if verify_box(m,spectra,radius,box,strict=False) else None

def cover(m,spectra,radius):
    structure=model(m,len(spectra))
    cases=[]
    def add(l,r):
        box=search(m,spectra,l,r,radius,structure)
        if box:
            cases.append(box)
            print(m,spectra,l,r,'certified',flush=True)
            return
        if l==r:
            raise ArithmeticError((m,l,r))
        if r=='inf':
            mid=2*l
            assert mid<=16384
        else:
            mid=(l+r)//2
        add(l,mid)
        add(mid+1,r)
    add(1,'inf')
    return dict(m=m,h=spectra,radius=str(radius),boxes=cases)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('m',type=int)
    parser.add_argument('h',nargs='+',type=int)
    args=parser.parse_args()
    result=cover(args.m,args.h,Q(1,10**8))
    # Keep the same exact rotation fractions and widen the verified log box.
    radius=Q(1,10**6)
    assert all(verify_box(args.m,args.h,radius,b) for b in result['boxes'])
    result['radius']=str(radius)
    (HERE/f'grid_{args.m}_{len(args.h)}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
