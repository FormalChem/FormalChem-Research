"""Exact unrestricted spectral certificates by integer polynomial coefficient signs."""
import argparse
import json
from functools import lru_cache
from fractions import Fraction
from itertools import permutations, product
from math import comb, prod
from pathlib import Path
import sys
from time import monotonic

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'general_m_frontier_r2'))
from quartic import Poly, EDGES, finite_weight, quintic
from certify import chart


def integer_quintic(roots,n):
    c0=comb(n+3,3)
    @lru_cache(None)
    def w(idx):
        h=[1]+[0]*n
        for i in idx:
            x=roots[i]**4
            for j in range(1,n+1):h[j]+=x*h[j-1]
        return h[n]-c0*prod(roots[i] for i in idx)**n
    W=lambda *idx:w(tuple(sorted(idx)))
    p=[Poly({tuple(int(i==j) for j in range(3)):1}) for i in range(3)]
    d=[Poly() for _ in EDGES]
    off=[]
    c=Poly()
    v=[2*W(i,i,*[j for j in range(3) if j!=i]) for i in range(3)]
    for e,(i,j) in enumerate(EDGES):
        d[i]+=p[e].scaled(2*W(i,i,i,j))
        d[j]+=p[e].scaled(2*W(i,j,j,j))
        off.append(p[e].scaled(W(i,i,j,j)))
        c+=p[e]*off[e]+(p[(e+1)%3]*p[(e+2)%3]).scaled(v[3-i-j])
    det=d[0]*d[1]*d[2]+(off[0]*off[1]*off[2]).scaled(2)
    adj=Poly()
    for e,(i,j) in enumerate(EDGES):
        k=3-i-j
        det-=d[k]*off[e]*off[e]
        adj+=(d[i]*d[j]-off[e]*off[e]).scaled(v[k]*v[k])
        adj+=(off[(e+1)%3]*off[(e+2)%3]-off[e]*d[k]).scaled(2*v[i]*v[j])
    return det*c-p[0]*p[1]*p[2]*adj


def coefficients(value,byte_width,stride):
    # Signed base-2^(8L) coefficients, exact with the l1 bound supplied below.
    negative=value<0
    size=max(1,(abs(value).bit_length()+8*byte_width-1)//(8*byte_width))+1
    raw=value.to_bytes(size*byte_width,'little',signed=True)
    carry=0
    mask=1<<(8*byte_width)
    for i in range(size):
        digit=int.from_bytes(raw[i*byte_width:(i+1)*byte_width],'little')+carry
        carry=int(2*digit>=mask)
        yield i%stride,i//stride,digit-carry*mask
    assert carry==int(negative)


def certify(n,spectral_chart,choice,accelerated=False):
    # Fourth roots at scaled variables. Charts also cover the two gap orderings.
    # max root when u=v=1 is at most 4 in every chart below.
    degree=30*n
    stride=degree+1
    c0=comb(n+3,3)
    # An l1 majorant for every final coefficient. A doubled matrix entry contributes at
    # most 4*W0 (two incident edges), doubled c at most 9*W0, |2v|<=2*W0,
    # where W0=2*C0*4^(4n). The determinant has 6 terms and adjugate 18 products.
    # The cleared seven factors g and the p-chart coefficients add 4^(14n)*3^5.
    bound=10**6*3**5*(2*c0)**5*4**degree
    byte_width=(bound.bit_length()+8)//8
    u=1<<(byte_width*8)
    v=1<<(byte_width*8*stride)
    if accelerated:
        from integers import Integer
        u,v=Integer(u),Integer(v)
    if spectral_chart=='plain':gaps=(u,v)
    elif spectral_chart=='first':gaps=(u,u+v)
    else:gaps=(u+v,v)
    roots=(1,1+gaps[0],1+gaps[0]+gaps[1])
    P=integer_quintic(roots,n)
    max_exp=4
    assert all(max(k)<=max_exp for k in P)
    if choice=='upper':
        g=[(roots[j]-roots[i])*roots[j]**(2*n-1) for i,j in EDGES]
    elif choice=='power':
        g=[roots[j]**(2*n)-roots[i]**(2*n) for i,j in EDGES]
    else:raise ValueError(choice)
    gp=[[x**k for k in range(5)] for x in g]
    scaled={k:p*prod(gp[i][max_exp-z] for i,z in enumerate(k)) for k,p in P.items()}
    digit_bits=8*byte_width
    # Each exact spectral coefficient has magnitude below half the base.
    # When every sign bit vanishes the balanced expansion is already unsigned.
    digits=1+degree*stride
    ones=((1<<(digit_bits*digits))-1)//((1<<digit_bits)-1)
    signs=ones<<(digit_bits-1)
    zero_offset=signs-ones
    worst=None
    positive=negative=zero=0
    for order in permutations(range(3)):
        eq={}
        for k,value in scaled.items():
            for t,f in chart(k,order).items():
                eq[t]=eq.get(t,0)+f*value
        for t,poly in eq.items():
            number=int(poly)
            if accelerated and number>=0 and number.bit_length()<=digit_bits*digits and not (number&signs):
                positive+=((number+zero_offset)&signs).bit_count()
                continue
            for i,j,val in coefficients(number,byte_width,stride):
                assert abs(val)<=bound
                if val:
                    assert i+j<=degree
                    if val>0:positive+=1
                    else:
                        negative+=1
                        if worst is None or val<worst[0]:
                            worst=(val,order,t,(i,j))
                else:zero+=1
    return dict(n=n,root_chart=spectral_chart,edge_scale=choice,p_charts=6,positive=positive,negative=negative,
                exact=True,proved=negative==0,degree_bound=degree,coefficient_bound=str(bound),
                radix_bytes=byte_width,negative_witness=worst)


if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('n',nargs='+',type=int)
    args.add_argument('--charts',nargs='+',default=['plain'],choices=['plain','first','second'])
    args.add_argument('--scale',default='upper',choices=['upper','power'])
    args.add_argument("--gmp",action="store_true")
    a=args.parse_args()
    for n in a.n:
        trial=integer_quintic((1,3,4),n)
        reference=quintic(finite_weight((1,3,4),n))
        assert all(trial[k]==16*comb(n+3,3)**4*x for k,x in reference.items())
        for ch in a.charts:
            start=monotonic()
            row=certify(n,ch,a.scale,a.gmp)
            print(json.dumps(dict(**row,backend="GMP" if a.gmp else "Python",seconds=monotonic()-start)),flush=True)
