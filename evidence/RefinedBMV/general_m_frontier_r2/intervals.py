"""Outward-rounded dyadic intervals; elementary rational exponential enclosures."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, comb

UNIT = 1 << 200


def ceil(a,b):
    return -((-a)//b)


class I:
    __slots__ = ('lo','hi')

    def __init__(self,lo,hi):
        self.lo,self.hi = lo,hi

    @classmethod
    def point(cls,v):
        x = Q(v)*UNIT
        return cls(x.numerator//x.denominator,ceil(x.numerator,x.denominator))

    def __add__(self,b):
        return I(self.lo+b.lo,self.hi+b.hi)

    def __sub__(self,b):
        return I(self.lo-b.hi,self.hi-b.lo)

    def __mul__(self,b):
        ends = [i*j for i in (self.lo,self.hi) for j in (b.lo,b.hi)]
        return I(min(ends)//UNIT,ceil(max(ends),UNIT))

    def __truediv__(self,b):
        if b.lo<=0<=b.hi:
            raise ZeroDivisionError('interval contains zero')
        return self*I(UNIT**2//b.hi,ceil(UNIT**2,b.lo))

    def bounds(self):
        return Q(self.lo,UNIT),Q(self.hi,UNIT)


@lru_cache(None)
def exponential(q):
    q = Q(q)
    if q<0:
        return I.point(1)/exponential(-q)
    scale = 0
    while q>1:
        q /= 2
        scale += 1
    term = result = Q(1)
    for j in range(1,51):
        term *= q/j
        result += term
    # For q<=1 the residual is at most 2/51!.
    out = I(I.point(result).lo,I.point(result+Q(2,factorial(51))).hi)
    for _ in range(scale):
        out = out*out
    return out


@lru_cache(None)
def quartic_weight(h,n):
    h = tuple(map(Q,sorted(h)))
    if h[0]==h[-1]:
        return I.point(0)
    if n is None:
        base = [I.point(x) for x in h]
        values = [exponential(x) for x in h]
    else:
        base = [exponential(x/n) for x in h]
        values = [exponential(x*(n+3)/n) for x in h]
    for j in range(1,4):
        rows = []
        for i in range(4-j):
            x = h[i]
            if x!=h[i+j]:
                v = (values[i+1]-values[i])/(base[i+j]-base[i])
            elif n is None:
                v = exponential(x)/I.point(factorial(j))
            else:
                v = I.point(comb(n+3,j))*exponential(x*(n+3-j)/n)
            rows.append(v)
        values = rows
    mean = (values[0]*I.point(6) if n is None else values[0]/I.point(comb(n+3,3)))
    return mean-exponential(sum(h)/4)

