"""Full-space H-image norm for an all-s STO configuration interaction trial.
Three normalized angular measures give common factors which cancel.
A product of two distinct Coulomb edges averages to a product of two
monopoles (condition on their common vertex). A repeated edge gives
log((r+s)/|r-s|)/(2rs). No intermediate projection of the weak image.
"""
from functools import cache
from itertools import combinations, permutations, product
from math import factorial as fac, comb, prod
import numpy as np
from scipy.linalg import eigh
from flint import arb, ctx
from pairs import Q, hy, triangle, TARGET

EDGES=list(combinations(range(3),2))

@cache
def square(i,a,j,b):
    # Powers i,j include the two radial Jacobians. Put u=r+s,t=|r-s|/u.
    # (a+b +/- (a-b)t)^(-k) by binomial series, int t^n log(1/t)=1/(n+1)^2.
    k=i+j
    h=(a-b)/(a+b)
    total=arb(0)
    for sign in (1,-1):
        poly=[0]*(k-1)
        for x,y in product(range(i),range(j)):
            poly[x+y]+=comb(i-1,x)*comb(j-1,y)*sign**(x+y)*(-1)**y
        t=arb(1)
        for n in range(1000):
            total+=t*sum(arb(c)/(n+l+1)**2 for l,c in enumerate(poly))
            t*=arb(str(-sign*h*(k+n)/(n+1)))
            rho=abs(h)*(k+n+1)/(n+2)
            if rho<1 and abs(t)<arb('1e-47'):
                total+=arb(0,(abs(t)*sum(map(abs,poly))/arb(str(1-rho))).upper())
                break
        else: raise ArithmeticError('binomial tail')
    return total*fac(k-1)/arb(str((a+b)**k))

@cache
def ordered(i,a,j,b,k,c):
    return sum(comb(i,l)*fac(l)/a**(l+1)*triangle(i+j-l,a+b,k,c) for l in range(i+1))

@cache
def integral(p,z,edges):
    def free(x):return fac(p[x])/z[x]**(p[x]+1)
    if not edges:return prod(free(i) for i in range(3))
    i,j=edges[0]; k=3-i-j
    if len(edges)==1:
        return free(k)*(triangle(p[i]-1,z[i],p[j],z[j])+triangle(p[j]-1,z[j],p[i],z[i]))
    if edges[0]==edges[1]:
        return arb(str(free(k)))*square(p[i],z[i],p[j],z[j])
    v=Q(0)
    for order in permutations(range(3)):
        p1=list(p)
        for e in edges:p1[min(e,key=order.index)]-=1
        v+=ordered(*(u for i in order for u in (p1[i],z[i])))
    return v

def primitive(basis,det):
    for d,sg in [(det,1),(det[::-1],-1)]:
        r,z=zip(*(basis[i] for i in d))
        yield r,z,sg,()

def image(terms):
    for r,z,c,_ in terms:
        yield r,z,c*(15-sum(t*t for t in z))/2,()
        for i,(p,a) in enumerate(zip(r,z)):
            s=list(r);s[i]-=1
            yield tuple(s),z,c*((p+1)*a-3),()
            if p:
                s[i]-=1
                yield tuple(s),z,-Q(c*p*(p+1),2),()
        for e in EDGES:yield r,z,c,(e,)

def inner(x,y):
    v=Q(0); w=arb(0)
    for (i,a,c,e),(j,b,d,f) in product(x,y):
        p=tuple(r+s+2 for r,s in zip(i,j))
        z=tuple(r+s for r,s in zip(a,b))
        r=integral(p,z,tuple(sorted(e+f)))
        if isinstance(r,arb):w+=r*arb(str(c*d))
        else:v+=r*c*d
    return v,w

def run():
    ctx.prec=192
    basis=[(0,Q(11,4)),(0,Q(5)),(1,Q(4,5)),(0,Q(3,5))]
    dets=[(i,j,k) for i,k in combinations(range(len(basis)),2) for j in range(len(basis))]
    X=[list(primitive(basis,d)) for d in dets];Y=[list(image(x)) for x in X]
    M,A,D=[np.empty((len(X),len(X)),dtype=object) for _ in range(3)]
    for i in range(len(X)):
        for j in range(i+1):
            m,_=inner(X[i],X[j]);a,_=inner(X[i],Y[j])
            d,w=inner(Y[i],Y[j])
            M[i,j]=M[j,i]=m; A[i,j]=A[j,i]=a
            D[i,j]=D[j,i]=arb(str(d))+w
    def record(v):
        x=np.array([Q(round(t*10**10/max(abs(v))),10**10) for t in v],dtype=object)
        mass=x@M@x
        assert mass>0
        mean=x@A@x/mass
        q=np.array([arb(str(t)) for t in x],dtype=object)
        var=q@D@q/arb(str(mass))-arb(str(mean**2))
        lo,hi=hy.enclosure(var,15)
        assert lo>0
        return dict(coefficients=list(x),mass=mass,energy=mean-Q(15,2),variance_Ha2=[lo,hi])
    def solve(W):
        return record(eigh(W.astype(float),M.astype(float))[1][:,0])
    pure=record(np.array([int(x==(0,0,2)) for x in dets]))
    ritz=solve(A)
    second=solve(D)
    caps={str(b):(b-TARGET)**2/4 for b in [-Q(149,20),-Q(741,100)]}
    return dict(basis=basis,configurations=dets,single=pure,ritz=ritz,
                minimize_shifted_second_moment=second,
                temple_max_variance_for_any_mean=caps,separator_proved=False)

if __name__=='__main__':
    d=run()
    for v in ('single','ritz','minimize_shifted_second_moment'):
        print(v,float(d[v]['energy']),float(d[v]['variance_Ha2'][0]))
