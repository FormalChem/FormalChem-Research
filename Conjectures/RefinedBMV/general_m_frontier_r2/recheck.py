"""High-precision checks of extremizers and near-equalities; no tolerance is used as a proof."""
from itertools import combinations
from math import factorial
from pathlib import Path
import gzip
import json

import mpmath as mp
import numpy as np

from search import matrix,spectrum
from reduced_search import weight
from quartic import EDGES


def reference(h,b,m,beta=None):
    h = [mp.mpf(float(x)) for x in h]
    b = mp.matrix(b.tolist())
    d = len(h)
    # Taylor in the truncated t polynomial ring, followed by exact block convolutions.
    H = mp.diag(h)
    scale = 2**max(0,int(mp.ceil(mp.log(max(1,mp.mnorm(H,1)+mp.mnorm(b,1)),2))))
    hsmall,bsmall = H/scale,b/scale
    terms = [mp.eye(d)]+[mp.zeros(d) for _ in range(m)]
    coeff = [v.copy() for v in terms]
    for k in range(1,145):
        terms = [(hsmall*v+(bsmall*terms[i-1] if i else mp.zeros(d)))/k for i,v in enumerate(terms)]
        coeff = [a+b for a,b in zip(coeff,terms)]
    while scale>1:
        coeff = [sum((coeff[j]*coeff[k-j] for j in range(k+1)),mp.zeros(d)) for k in range(m+1)]
        scale//=2
    tr = lambda x:sum(x[i,i] for i in range(d)).real
    a = tr(coeff[m])*factorial(m)
    if beta is None:
        D = mp.diag([mp.exp(v/(2*m)) for v in h])
        r = tr((D*b*D)**m)
    else:
        r = tr(mp.expm(H+m*mp.matrix(beta.tolist())))
    return a-r


def check_small():
    minima = {}
    for f in sorted(Path('.').glob('trials_*.log.gz')):
        for line in gzip.open(f):
            row = json.loads(line)
            for m,v in row['values'].items():
                for case,idx in [(row['case'],2)]+([('L',5)] if len(v)==6 else []):
                    key=(case,row['field'])
                    if key not in minima or v[idx]<minima[key][0]:
                        minima[key]=v[idx],row,int(m)
    for (case,field),(val,row,m) in minima.items():
        seed=row['seed']
        _,d,field_id,psd,si,fi,k = seed
        rng = np.random.default_rng(seed)
        width = (.1,1,10,50)[k%4] if k%8<4 else np.exp(rng.uniform(np.log(.1),np.log(50)))
        h=spectrum(rng,d,si,width)
        b=matrix(rng,h,row['family'],field_id,psd)
        if case=='L':
            ev,u=np.linalg.eigh(b)
            floor=10.**(-rng.uniform(3,13))
            assert floor==row['positive_floor']
            logev=np.log(np.maximum(floor,ev))
            beta=(u*logev)@u.conj().T
            # Reconstruct one exactly Hermitian beta from its floating input, then
            # form exp(beta) at the working precision so the two L terms use the same B.
            z=mp.matrix(beta.tolist())
            z=(z+z.H)/2
            b=np.array(mp.expm(z).tolist(),dtype=object)
            beta=np.array(z.tolist(),dtype=object)
        else:
            beta=None
        hp=reference(h,b,m,beta)
        print(json.dumps(dict(check='worst_random',case=case,field=field,seed=seed,m=m,
                              double=val,high_precision=mp.nstr(hp,40))),flush=True)


def check_reduced():
    for row in map(json.loads,open('reduced_search.log')):
        if row['ratio'] < 1-1e-11:
            continue
        w=weight(row['h'],row['n'])
        p=[mp.exp(mp.mpf(str(x))) for x in row['log_p']]+[mp.mpf(1)]
        d=mp.zeros(3)
        c=mp.mpf(0)
        for s,(i,j) in enumerate(EDGES):
            d[i,i]+=p[s]*w(i,i,i,j)
            d[j,j]+=p[s]*w(i,j,j,j)
            d[i,j]=d[j,i]=p[s]*w(i,i,j,j)/2
            c+=p[s]**2*w(i,i,j,j)/2
        v=mp.matrix([w(i,i,*[j for j in range(3) if i!=j]) for i in range(3)])
        c+=v[0]*p[0]*p[1]+v[1]*p[0]*p[2]+v[2]*p[1]*p[2]
        value=1-mp.fprod(p)*(v.T*mp.lu_solve(d,v))[0]/c
        print(json.dumps(dict(check='near_unit_reduced',n=row['n'],h=row['h'],log_p=row['log_p'],
                              double_gap=1-row['ratio'],high_precision_gap=mp.nstr(value,36))),flush=True)
        assert value>0


if __name__=='__main__':
    mp.mp.dps=240
    check_reduced()
    mp.mp.dps=125
    check_small()
