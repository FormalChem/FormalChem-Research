"""Pair weak-image least squares using exact polynomial templates."""
from pairs import *
from flint import arb,arb_mat,ctx
from collections import defaultdict
from math import isqrt

def weak(p,a):
    return hy.add(hy.image(p,a),hy.mul({(1,0,1):-4},p))

@cache
def mono2(key,a):
    return hy.combine(hy.square_terms({key:Q(1)},a))

def fit(d=8,a=Q(3)):
    ctx.prec=256
    z=-Q(72799134,10**7)
    indices=[(i,j,k) for i,j,k in product(range(d+1),repeat=3) if i+j+k<=d and j%2==0]
    X=[{m:Q(1)} for m in indices]; B=[hy.mul(hy.D,x) for x in X]
    R=[hy.add(weak(x,a),hy.scale(y,-z)) for x,y in zip(X,B)]
    n=len(X)
    M=arb_mat(n,n)
    for i in range(n):
        for j in range(i+1):
            M[i,j]=M[j,i]=sum(hy.ball(c)*mono2(t,a) for t,c in hy.mul(R[i],R[j]).items())
    y=M.solve(arb_mat([[int(i==0)] for i in range(n)]))
    p={t:Q(int((y[i,0]/y[0,0]*10**18).mid().floor().unique_fmpz()),10**18) for i,t in enumerate(indices)}
    return p

def info(p,a):
    v=hy.mul(hy.D,p); h=weak(p,a)
    N=hy.integrate(hy.mul(v,p),a);E=hy.integrate(hy.mul(p,h),a)/N
    r=hy.add(h,hy.scale(v,-E))
    var=hy.enclosure(hy.combine(hy.square_terms(hy.mul(r,r),a))/hy.ball(N),18)[1]
    return E,var,N

if __name__=='__main__':
    for d in (5,7,9,10):
        p=fit(d);E,v,N=info(p,Q(3))
        print(len(p),float(E),float(v),flush=True)
