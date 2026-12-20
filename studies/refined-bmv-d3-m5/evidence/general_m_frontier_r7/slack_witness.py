"""Search the derivative of the physical defect at real rank-two PSD completions."""
from schur import *
import json
def coeffs(n,roots):
    out={}
    for w in {w for row in monomials().values() for w in row}:
        h=[1]+[0]*n
        for i in w:
            for j in range(1,n+1):h[j]+=roots[i]**5*h[j-1]
        out[w]=h[n]-comb(n+4,4)*prod(roots[i]**n for i in w)
    return out

def seek():
    import numpy as np
    from itertools import permutations
    rng=np.random.default_rng(234)
    for roots in [(1,2,3),(3,2,1),(2,3,1),(10,11,12),(2,5,1),(20,20,1),(1,19,20),(19,1,20)]:
        p=polynomial(coeffs(6,roots))
        neg={k[:-1]:v for k,v in p.items() if k[-1]==2}
        if not neg:continue
        x=rng.integers(1,13,(20000,5))
        x=np.concatenate((x,np.exp(rng.uniform(-3,3,(10000,5)))))
        z=sum(float(v)*np.prod(x**np.array(k),axis=1) for k,v in neg.items())
        hit=np.where(z<0)[0]
        print(roots,'hits',len(hit),flush=True)
        if len(hit):
            for i in hit[:5]:print(x[i],z[i],flush=True)
            if any(i<20000 for i in hit):
                xx=tuple(map(int,x[next(i for i in hit if i<20000)]))
                print('exact',roots,xx,sum(v*prod(a**b for a,b in zip(xx,k)) for k,v in neg.items()),flush=True)
                return
if __name__=='__main__':seek()
