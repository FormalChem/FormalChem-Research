"""Exact comparison against the rank-two point on the diagonal congruence ray."""
from simplex import *
from fractions import Fraction as F
from boundary import weight
def seek():
    import numpy as np
    rng=np.random.default_rng(251)
    cases=[(1,2,3),(1,1,3),(2,3,8),(5,6,7),(1,3,3)]
    data=[(k[:3],r) for k,r in simplex_rows().items() if k[3]==1]
    for roots in cases:
        ws=[weight(6,roots,tuple(i for i,c in enumerate(s) for _ in range(c))) for s in SLOTS]
        for _ in range(15):
            a=rng.integers(1,11,(5000,3));b=rng.integers(1,11,(5000,3))
            t=a**2;u=b**2
            u*=np.where(rng.uniform(size=u.shape)<.2,100,1)
            vs=np.array([np.prod(u.astype(float)**s,axis=1)*float(w) for s,w in zip(SLOTS,ws)]).T
            y=sum(np.prod(t**k,axis=1)*(vs@np.array(r)) for k,r in data)
            neg=np.flatnonzero(y<0)
            if neg.size:
                i=neg[0];tv=list(map(int,t[i]));uv=list(map(int,u[i]))
                coeff=sum(prod(p**q for p,q in zip(tv,k))*sum(c*w*prod(p**q for p,q in zip(uv,s)) for c,w,s in zip(r,ws,SLOTS)) for k,r in data)
                if coeff<0:
                    print(roots,tv,uv,coeff,flush=True)
                    return
        print(roots,'none',flush=True)
if __name__=='__main__':seek()
