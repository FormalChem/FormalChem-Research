"""Verify the finite mark/frequency/box/shape bank on its continuous exchange domain.

The rational atomic witness is admissible only for the explicitly listed tests.
No physical density matrix is associated to the witness.
"""
import json
from bisect import bisect_right
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import numpy as np
from mpmath import iv
OUT=Path(__file__).resolve().parent
def Q(x): return F(str(x))
def enclosure(x): return iv.mpf(x.numerator)/x.denominator
@lru_cache(None)
def Si(x):
    if x==0: return iv.mpf(0)
    # Entire alternating series; after 2j+1>x, the magnitudes decrease.
    z=enclosure(x);zz=z*z;term=z;ans=z
    for j in range(1000):
        term=-term*zz*(2*j+1)/((2*j+2)*(2*j+3)**2)
        if 2*j+1>x and abs(term)<iv.mpf('1e-26'):
            return ans+iv.mpf(['-1e-26','1e-26'])
        ans+=term
    raise ArithmeticError('sine integral enclosure')
def check():
    iv.dps=235
    dat=json.loads((OUT/'triangle_witness.json').read_text(),parse_float=F)
    atoms=[tuple(map(F,row)) for row in dat['atoms']]
    assert all(t>0 and u>0 and m>0 for t,u,m in atoms)
    obj=sum(t**3*m for t,u,m in atoms)
    assert obj>F('1.09243721447')
    row=sum(t**3*u*(1+t)*m for t,u,m in atoms);assert row<=1
    pi_lo=F('3.14159265358');pi_hi=F('3.14159265360')
    assert enclosure(pi_lo)<iv.pi and iv.pi<enclosure(pi_hi)
    # These are the exact binary64 box edges used to define this finite test family.
    edges=[F.from_float(float(x)) for x in np.r_[0,np.geomspace(.016,4.01,44)]]
    box=[]
    for l,h in zip(edges,edges[1:]):
        val=sum(m*(int(l<=u<h)+t**6*int(l<=t*u<h))/2 for t,u,m in atoms)
        cap=pi_lo*(h*h-l*l);box.append(float(val/cap));assert val<=cap
    labels=list(map(Q,[.14,.30,.46,.62,.92,1.55]))
    trips=list(product(range(1,6),repeat=3))
    cap=[(a**-4-b**-4)/4 for a,b in zip(labels,labels[1:])]
    min_edge=None;max_vertex=0
    for shape,shared in zip([(1,1,2),(.8,1,1.36),(1,1,1),(.7,1.15,1.61)],dat['shared_triples']):
        assert len(shared)==len(trips) and min(shared)>=0
        costs=[[F(0) for _ in range(5)] for _ in range(3)]
        for s,((i,j),ell) in enumerate(zip([(0,1),(1,2),(0,2)],map(Q,shape))):
            obs={(a,b):F(0) for a in range(1,6) for b in range(1,6)}
            for t,u,m in atoms:
                a=bisect_right(labels,u/ell);b=bisect_right(labels,t*u/ell)
                if a not in range(1,6) or b not in range(1,6):continue
                weight=m*ell**4/(4*u**6)
                obs[a,b]+=weight;obs[b,a]+=weight
            for (a,b),w in obs.items():
                used=sum(v for tri,v in zip(trips,shared) if tri[i]==a and tri[j]==b)
                margin=w/pi_hi-used
                min_edge=margin if min_edge is None else min(margin,min_edge)
                assert margin>=0,(shape,i,j,a,b,float(margin))
                costs[i][a-1]+=w/pi_lo-used
                costs[j][b-1]+=w/pi_lo-used
        for i in range(3):
            for a in range(1,6):
                used=costs[i][a-1]+sum(v for tri,v in zip(trips,shared) if tri[i]==a)
                max_vertex=max(max_vertex,float(used/cap[a-1]))
                assert used<=cap[a-1],(shape,i,a,float(used/cap[a-1]))
    marks=list(map(Q,[.10,.24,.43,.64,.90,1.24,1.85,3.1]))
    bins=list(zip(marks,marks[1:]));n=len(bins)
    diag=[1/a-1/b for a,b in bins]
    tau=F(1,1000000)
    for k in map(Q,[0,2.5,5,7.5,11,16,23,34]):
        G=[[iv.mpf(0) for _ in bins] for _ in bins]
        for t,u,m in atoms:
            c=enclosure(t**3*u*m);ku=k*u
            for i,(a,b) in enumerate(bins):
                for j,(aa,bb) in enumerate(bins):
                    l=max(1/b,t/bb);h=min(1/a,t/aa)
                    if l>=h: continue
                    integ=enclosure(h-l) if k==0 else (Si(ku*h)-Si(ku*l))/enclosure(ku)
                    G[i][j]+=c*integ
        for sign in (1,-1):
            H=[[sign*(G[i][j]+G[j][i])/2 for j in range(n)] for i in range(n)]
            for i in range(n):
                H[i][i]+=enclosure((0 if sign==1 else diag[i]/2)-tau)
            for i in range(n):
                pivot=H[i][i];assert pivot>0,(k,sign,i,str(pivot))
                for j in range(i+1,n):
                    for l in range(j,n):
                        H[j][l]-=H[i][j]*H[i][l]/pivot
    result={'objective_exact':str(obj),'objective':float(obj),'row_cap_ratio':float(row),
            'max_box_ratio_upper':max(box),'min_ordered_residual_lower':float(min_edge),
            'max_vertex_ratio_upper':max_vertex,'matrix_lower_margin':float(tau),
            'verified_matrices':16,'verified_shapes':4,'Si_enclosures':Si.cache_info().currsize}
    print(json.dumps(result,indent=2),flush=True)
    (OUT/'verified_witness.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':check()
