"""Exact coefficient-wise checks against the canonical strip controls.

For x = 22 epsilon use homogeneous coordinates (T,1), x = T/(1+T).
Multiplying the fixed-axis moment by x^D clears every geometric-gap
denominator. All factors in the resulting polynomial have integral
coefficients after the common normalization recorded below.
"""
from collections import defaultdict
from functools import cache
from math import comb
import argparse
import json
import time
from generate_terms import BASE, interior_square, q_chart
from generate_strips import rows
from flint import fmpz

D = 18
E = 14
N = 22
P = 2**192

def kernels(poly, reverse):
    grouped=defaultdict(lambda:defaultdict(int))
    total=0
    for (m,r,u,v,_,y,z,e),weight in poly.items():
        if reverse:
            m,r,u,v,y,z=r,m,v,u,z,y
        c = weight*5184
        assert c.denominator==1
        for i in range(y+1):
            grouped[(r,v,z)][m,u+i,e-y] += int(c)*(-1)**i*comb(y,i)
        total+=abs(c)*2**y
    return {a:{k:v for k,v in terms.items() if v} for a,terms in grouped.items()},int(total)

def certify(k,shift,table,mass,lower,domain):
    maxrate=max(m for terms in table.values() for m,u,h in terms)+3*shift
    # Kernel mass bound applies separately in every homogeneous coordinate.
    maxalpha=N*maxrate
    maxend=max(abs(N*(3*shift+m)-3*u) for terms in table.values() for m,u,h in terms)
    actual=mass*(2*N)**(D+E)*(maxalpha+maxend)**k*P
    bigcontrol=max(max(map(abs,v)) for v in lower.values())
    top=max(k+E,max(map(len,lower.values()))-1)
    actual*=2**(top-k-E)
    model=bigcontrol*2**(D+top)*2*maxalpha**k
    bits=((actual+model).bit_length()+9)//8*8
    B=fmpz(1)<<bits
    mask=B-1
    @cache
    def bp(m,u):
        a=N*(3*shift+m)
        return (a+(a-3*u)*B)**k
    @cache
    def tweight(h):
        return (fmpz(N)*(1+B))**(E-h) << (bits*(D+h))
    scale=2*fmpz(maxalpha)**k
    tim=time.monotonic()
    for axis in domain:
        packedweights=defaultdict(fmpz)
        for (m,u,h),c in table[axis].items():
            packedweights[m,u]+=c*tweight(h)
        actual=sum((w*bp(*p) for p,w in packedweights.items()),fmpz(0))*P
        control=lower.get(axis,[0])
        d=len(control)-1
        # When the control degree exceeds k+E, elevate the exact polynomial.
        common=max(k+E,d)
        actual*= (1+B)**(common-k-E)
        polynomial=sum((fmpz(c*comb(d,j))<<(bits*j) for j,c in enumerate(control)),fmpz(0))
        model=(scale*polynomial*(1+B)**(common-d))<<(bits*D)
        difference=actual-model
        final_degree=common+D
        final_stride=((fmpz(1)<<(bits*(final_degree+1)))-1)//mask
        sign_mask=(B//2)*final_stride
        # With the proved two-sided digit bound, all biased high bits must be one.
        if ((difference+sign_mask)&sign_mask)!=sign_mask:
            bad=[j for j in range(final_degree+1) if not ((difference+sign_mask)>>(bits*j+bits-1))&1]
            raise ArithmeticError((k,axis,bad[:15],maxrate))
    print('fixed',k,'axes',len(domain),'radix bits',bits,'distinct powers',bp.cache_info().currsize,
          'seconds',round(time.monotonic()-tim,3),flush=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('direction',choices=('beta','q'))
    parser.add_argument('order',type=int)
    parser.add_argument('--axes',type=int,default=1)
    parser.add_argument('--through',type=int)
    arg=parser.parse_args()
    rev=arg.direction=='q'
    poly=interior_square()
    if not rev: poly=q_chart(poly)
    table,mass=kernels(poly,rev)
    a=(-2,0,8) if rev else (0,0,6)
    fixed,tail=(4,20) if rev else (20,4)
    data=json.loads((BASE/'phase4a_design/certificate_tight_strips.json').read_text())
    print('kernel entries',sum(map(len,table.values())),'groups',len(table),'l1',mass,flush=True)
    domain=[a]+[ax for ax in sorted(table) if ax!=a]
    last=arg.through if arg.through is not None else arg.order
    for start in range(arg.order,last+1,8):
        selected=range(start,min(start+8,last+1))
        for k,cut,leader,costs in rows(poly,fixed,tail,a,N,selected,data['q_strip' if rev else 'beta_strip'],rev):
            lower={ax:[-x for x in cs] for ax,_,cs in costs}
            lower[a]=leader
            certify(k,fixed,table,mass,lower,domain[:arg.axes])

if __name__=='__main__': main()
