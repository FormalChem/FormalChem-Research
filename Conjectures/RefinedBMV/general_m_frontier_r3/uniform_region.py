"""Uniform spectral rectangles, using positivity of all nested scalar moments."""
import json
from collections import Counter
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from functools import lru_cache
from certify import Interval,constants,precision,rational,signs,EDGES,Poly

slots=[s for s in combinations_with_replacement(range(3),4) if len(set(s))>=2]
@lru_cache(maxsize=12000)
def corner(a,b,n):
    w=constants(a,b,n)
    return {s:w(*s) for s in slots}


def box(a,b,c,d,first,last):
    lower=corner(a,c,last)
    upper=corner(b,d,first)
    # Each tuple has min log h_j at j=max(idx); e^(-h_j)*W increases
    # separately in both positive gaps. Restore the extreme min-log factors.
    steps=(Q(0),b-a,b-a+d-c)
    up=[rational(s).exp() for s in steps]
    down=[rational(-s).exp() for s in steps]
    weights={s:Interval((lower[s]*down[max(s)]).lo,(upper[s]*up[max(s)]).hi) for s in slots}
    w=lambda *ids:weights[tuple(sorted(ids))]
    # The axes are arbitrary positive numbers. Only their rigorously rounded
    # values enter each chart; the six order regions cover the whole orthant.
    ha,hb=(a+b)/2,(c+d)/2
    h=(Q(0),-ha,-ha-hb)
    axes=[Interval(1)/(rational(h[i]/2).exp()-rational(h[j]/2).exp()) for i,j in EDGES]
    return signs(robust_quintic(w),axes)[0]


def robust_quintic(w):
    # Lower the full quadratic form before expanding its determinant.
    # This pays each uncertain off-diagonal entry only once.
    lo=lambda x:Interval(x.lo)
    hi=lambda x:Interval(x.hi)
    mid=lambda x:(lo(x)+hi(x))/2
    half=lambda x:(hi(x)-lo(x))/2
    v=[w(i,i,*[j for j in range(3) if j!=i]) for i in range(3)]
    p=[Poly({tuple(int(i==j) for j in range(3)):1}) for i in range(3)]
    d=[Poly() for _ in EDGES]
    off=[]
    c=Poly()
    for e,(i,j) in enumerate(EDGES):
        k=3-i-j
        h=w(i,i,j,j)/2
        a=lo(w(i,i,i,j))-half(h)-half(v[i])/2
        b=lo(w(i,j,j,j))-half(h)-half(v[j])/2
        d[i]+=p[e].scaled(a)
        d[j]+=p[e].scaled(b)
        off.append(p[e].scaled(mid(h)))
        if min(a.lo,b.lo)<=0 or (a*b-mid(h)*mid(h)).lo<=0:
            return Poly({(0,0,5):Interval(-1)})
        c+=(p[e]*p[e]).scaled(lo(h))
        c+=(p[(e+1)%3]*p[(e+2)%3]).scaled(lo(v[k])-(half(v[i])+half(v[j]))/2)
    det=d[0]*d[1]*d[2]+(off[0]*off[1]*off[2]).scaled(2)
    adj=Poly()
    for e,(i,j) in enumerate(EDGES):
        k=3-i-j
        det-=d[k]*off[e]*off[e]
        adj+=(d[i]*d[j]-off[e]*off[e]).scaled(mid(v[k])*mid(v[k]))
        adj+=(off[(e+1)%3]*off[(e+2)%3]-off[e]*d[k]).scaled(2*mid(v[i])*mid(v[j]))
    return det*c-p[0]*p[1]*p[2]*adj


def run():
    precision(65)
    # A finite prefix is already certified over the full spectral orthant.
    # For n>=13 bound the weights between the last and first moments of each band.
    for first,last in ((13,15),(16,20),(21,30),(31,50),(51,100),(101,None)):
        stack=[(Q(1),Q(3,2),Q(1),Q(3,2),0)]
        certified=Counter()
        while stack:
            a,b,c,d,depth=stack.pop()
            if box(a,b,c,d,first,last):
                certified[depth]+=1
                continue
            if depth>=18:raise ArithmeticError((first,last,a,b,c,d))
            if b-a>=d-c:
                mid=(a+b)/2
                stack.extend([(a,mid,c,d,depth+1),(mid,b,c,d,depth+1)])
            else:
                mid=(c+d)/2
                stack.extend([(a,b,c,mid,depth+1),(a,b,mid,d,depth+1)])
        assert sum(Q(n,2**k) for k,n in certified.items())==1
        print(json.dumps(dict(first_n=first,last_n=last or 'infinity',gaps=['1','3/2'],
                              certified_by_bisection_depth=certified,area_fraction='1')),flush=True)

if __name__=='__main__':
    run()
