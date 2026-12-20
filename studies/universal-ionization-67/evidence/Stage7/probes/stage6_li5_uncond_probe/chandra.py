"""Two symmetrized unequal-exponent pairs, radial correlation only."""
import numpy as np
from scipy.optimize import minimize
from trial import radial
from exact import record

def seed(x):
    return [[(int(i>=2),v) for i,v in enumerate(x)]]
def energy(x):
    (s,),(h,),rs=radial(seed(x))
    # The 2+2 spin block has four products with signs, symmetrized in pair ordering.
    # Project onto alternating same-spin labels on the ket only.
    from itertools import permutations,product
    R=rs[0,0,0,0,0]
    p=np.array([a+b for c,d in (([0,1],[2,3]),([2,3],[0,1]))
                for a in permutations(c) for b in permutations(d)])
    i=p[:,None,:]
    j=np.concatenate([p,p[:,[0,3,2,1]]])[None,:,:]
    sg=np.array([1]*8+[-1]*8)
    overlap=s[i,j]
    norm=overlap.prod(axis=-1)
    one=4*h[i[...,0],j[...,0]]*overlap[...,1:].prod(axis=-1)
    def two(a,b,c,d):
        return R[i[...,a],j[...,a],i[...,b],j[...,b]]*overlap[...,c]*overlap[...,d]
    pair=2*two(0,1,2,3)+2*two(0,2,1,3)+2*two(0,3,1,2)
    return ((one+pair)*sg).sum()/(norm*sg).sum()
def simple():
    r=minimize(energy,[2.3,3.2,.4,.85],bounds=[(1.5,3),(2.5,4.5),(.1,.8),(.4,1.8)],tol=1e-11)
    C=np.zeros((4,4),dtype=int);D=C.copy()
    C[0,1]=C[1,0]=D[2,3]=D[3,2]=1
    x=np.round(r.x,3).tolist()
    print(x,energy(x))
    return record(seed(x),[[[C.tolist()],[D.tolist()]]])
if __name__=='__main__':simple()
