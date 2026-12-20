"""Seek true PSD witnesses against a coefficientwise ordered-root proof."""
from cone_orders import *
import numpy as np
def search(n):
    arr=coordinates(n)
    mats=np.asarray(arr,dtype=float)
    denom=np.max(mats,axis=1);denom[denom==0]=1
    mats/=denom[:,None]
    rng=np.random.default_rng(347)
    data=simplex_rows()
    for step in range(25):
        k=1000
        t=rng.integers(1,10,(k,4));t[:,3]=rng.integers(0,2,k)
        u=rng.integers(1,15,(k,3))**2
        # rationals, allow several orders of magnitude.
        u[rng.random((k,3))<.25]*=100
        co=np.zeros((k,len(SLOTS)))
        for v,r in data.items():co+=np.prod(t**np.array(v),axis=1)[:,None]*np.array(r)
        co*=np.array([np.prod(u.astype(float)**s,axis=1) for s in SLOTS]).T
        scale=(np.abs(co)@mats.T);val=(co@mats.T)/np.maximum(scale,1)
        i,j=np.unravel_index(val.argmin(),val.shape)
        if val[i,j]<-1e-7:
            uv=list(map(int,u[i]));tv=list(map(int,t[i]))
            row=arr[j]
            exact=sum(prod(a**b for a,b in zip(tv,v))*sum(c*y*prod(a**b for a,b in zip(uv,s)) for c,y,s in zip(r,row,SLOTS)) for v,r in data.items())
            assert exact<0
            print(n,divmod(j,5*n+1),uv,tv,exact,flush=True)
            return dict(n=n,powers=divmod(int(j),5*n+1),u=uv,t=tv,coefficient=exact)
    print(n,'no witness',flush=True)
if __name__=='__main__':
    records=[search(n) for n in (6,7,8)]
    (HERE/'root_coefficient_witnesses.json').write_text(json.dumps(records)+'\n')
