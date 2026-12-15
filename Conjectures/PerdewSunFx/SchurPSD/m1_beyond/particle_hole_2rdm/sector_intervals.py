"""Verify the sector Coulomb energies with rational moments and interval arithmetic."""
import json
from fractions import Fraction as F
from math import factorial, floor, ceil, nextafter, inf
from pathlib import Path

from mpmath import iv

OUT=Path(__file__).resolve().parent
iv.dps=45


def val(x):
    if isinstance(x,F):
        return iv.mpf(x.numerator)/x.denominator
    return iv.mpf(x)


def angular_contributions(L):
    # Integrate the associated Legendre polynomial term by term. For odd m,
    # I(p,m)=int_0^1 x^(2p)(1-x²)^(m/2)dx carries one factor pi, removed here.
    jacobi={}
    base={0:F(1),1:F(1,4)}
    for m in range(L+1):
        if m>1:
            base[m]=base[m-2]*F(m,m+1)
        v=base[m]
        for p in range((L-m)//2+1):
            jacobi[p,m]=v
            v*=F(2*p+1,2*p+m+3)
    facts=[factorial(i) for i in range(2*L+1)]
    entries=[]
    for ell in range(1,L+1):
        for m in range(1+(ell%2==0),ell+1,2):
            amplitude=F()
            for j in range((ell-m)//2+1):
                degree=ell-2*j-m
                fac=F((-1)**j*facts[2*ell-2*j],
                      (2**ell)*facts[j]*facts[ell-j]*facts[degree])
                amplitude+=fac*jacobi[degree//2,m]
            # Factor 2 for the two signs of m, times 1/2 from sin²=(1-cos)/2.
            strength=(amplitude*amplitude*F(facts[ell-m],facts[ell+m]*m*m))
            entries.append((ell,m,strength))
    return entries


def enclose(k,L,entries):
    sqrt2=iv.sqrt(2)
    coslist={2:[1,-1],3:[1,F(-1,2),F(-1,2)],4:[1,0,-1,0],
             8:[1,sqrt2/2,0,-sqrt2/2,-1,-sqrt2/2,0,sqrt2/2]}[k]
    # Combine rational terms by residue to reduce interval operations.
    totals={}
    for ell,m,strength in entries:
        key=(m%k,m%2)
        if key not in totals:
            totals[key]=[F(),F()]
        totals[key][0]+=strength*F(18,5*(ell+3))
        totals[key][1]+=strength*(2*ell+1)
    ws=[val(F(6,5)),val(F(6,5))]
    parseval=val(1)
    for (res,odd),(r,p) in totals.items():
        c=coslist[res]
        if isinstance(c,(int,F)):
            c=val(c)
        factor=k*k*(1-c)
        if not odd:
            factor/=iv.pi**2
        ws[0]+=factor*val(r)
        ws[1]+=factor*val(r)*c
        parseval+=factor*val(p)
    # Parseval on the sphere gives sum_(ell>=0)(2ell+1)c_ell(0)=k.
    # |c_ell(j)|<=c_ell(0), and the positive radial moments decrease with ell.
    tail=(k-parseval)*val(F(18,5*(L+4)*(2*L+3)))
    s=val(F(1,4) if k==3 else F(k,8))
    value=k*ws[0]/8+s*ws[1]
    err=(val(F(k,8))+s)*tail
    I=val(F(k,2))**(val(F(4,3)))/(4*iv.pi/3)**(val(F(1,3)))
    # For each m the objective multiplies a nonnegative coefficient by
    # k/8+s*cos(2*pi*m/k)>=0. For k=2 the two hemispheres give the full ball.
    if k==2:
        value,err=val(F(3,5)),val(0)
    low=value/I
    high=(value+err)/I
    base=10**10
    lower=floor(nextafter(float(low.a),-inf)*base)-1
    upper=ceil(nextafter(float(high.b),inf)*base)+1
    return dict(X_over_I_lower=format(lower/base,'.10f'),X_over_I_upper=format(upper/base,'.10f'))


def main():
    L=192
    entries=angular_contributions(L)
    records={'cutoff':L,'interval_decimal_precision':iv.dps}
    for k in [2,3,4,8]:
        records[str(k)]=enclose(k,L,entries)
        print(k,records[str(k)],flush=True)
    (OUT/'sector_intervals.json').write_text(json.dumps(records,indent=2)+'\n')
if __name__=='__main__':
    main()
