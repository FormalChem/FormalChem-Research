"""Rigorous elementary bounds for uniform composition and simplex exponential means."""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial

DEN=10**23

def ceil(q):
    return -((-q.numerator)//q.denominator)

@cache
def exp_bounds(x):
    assert 0<=x<=8
    term=Q(1)
    s=term
    for j in range(1,64):
        term*=x/j
        s+=term
    remainder=term*x/64/(1-x/65)
    return s*DEN//1,ceil((s+remainder)*DEN)

@cache
def endpoint(slot,n):
    m=len(slot)
    h=tuple(map(Q,slot))
    lo,hi=exp_bounds(sum(h)/m)
    if len(set(h))==1:
        return Q(0),Q(0)
    if n=='inf':
        # Homogeneous expansion of E exp(S.h). Positive tail bounded by
        # the tail of exp(max h), since S.h <= max h.
        v=[Q(1)]+[Q(0)]*63
        for x in h:
            for j in range(1,len(v)):
                v[j]+=x*v[j-1]
        s=sum(c*factorial(m-1)/factorial(m-1+j) for j,c in enumerate(v))
        x=max(h)
        err=x**64/factorial(64)/(1-x/65)
        return Q(s*DEN//1-hi,DEN),Q(ceil((s+err)*DEN)-lo,DEN)
    a=[DEN]+[0]*n
    b=a.copy()
    for x in h:
        p,q=exp_bounds(x/n)
        for j in range(1,n+1):
            a[j]+=a[j-1]*p//DEN
            b[j]+=(b[j-1]*q+DEN-1)//DEN
    norm=comb(n+m-1,m-1)
    return Q(a[n]-hi*norm,DEN*norm),Q(b[n]-lo*norm,DEN*norm)

def enclosure(slot,left,right,radius):
    if len(set(slot))==1:
        return Q(0),Q(0)
    lower=endpoint(slot,right)[0]
    upper=endpoint(slot,left)[1]
    # Move each distinct spectral label by at most radius. All laws here
    # have total mass one and all simplex/empirical coordinates sum to one.
    extra=2*radius*3**(1+ceil(max(slot)))
    assert radius<=1
    return lower-extra,upper+extra
