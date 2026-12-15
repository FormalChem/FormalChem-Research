"""Exact fixed-order sufficient donor ratios on a shared rectangular knot system."""
from fractions import Fraction as Q
from affine import charts, coefficients, expansion
from mixed import axes_of,transform
from cone import BAD,POS,power
from math import inf
import json


def ratios(p,g,n=128,step=4):
    # Signed digits separate the two numerators after the same common factors.
    base=1<<384
    co,_,_=expansion(n,((power(p),base),(power(g),1)),step)
    axes=axes_of(co)
    if any(any((b[0]-a[0])*n+b[1]-a[1]<=0 for a,b in zip(ax,ax[1:])) for ax in axes):raise ValueError(n)
    a={};b={}
    for k,v in co.items():
        vb,va=coefficients(v,base,1)
        if va:a[k]=va
        if vb:b[k]=vb
    aa=transform(a,axes,n,values=True)
    bb=transform(b,axes,n,values=True)
    lo=Q(0);hi=None
    for ra,rb in zip(aa,bb):
        for x,y in zip(ra,rb):
            if y==0:
                if x<0:return None
            elif y>0:
                if x*lo.denominator+y*lo.numerator<0:lo=Q(-x,y)
            elif hi is None or x*hi.denominator+y*hi.numerator<0:
                hi=Q(-x,y)
    if hi is not None and hi<lo:return None
    return float(lo),None if hi is None else float(hi)


if __name__=='__main__':
    import sys
    step=int(sys.argv[1])
    for p in BAD:
        for g in ('212','221','023','032','014','041','203','230'):
            print(json.dumps([p,g,ratios(p,g,step=step)]),flush=True)
