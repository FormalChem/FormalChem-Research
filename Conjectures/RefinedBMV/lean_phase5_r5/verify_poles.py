#!/usr/bin/env python3
"""Exact multivariate identity check from divided differences, independent of pole_data."""
from pathlib import Path
from time import monotonic
import re
from flint import fmpz_mpoly_ctx
from generate_r5 import r5

HERE = Path(__file__).resolve().parent
ctx = fmpz_mpoly_ctx.get(('M','b','d','X','Y'))
M,b,d,X,Y = ctx.gens()
one = ctx.constant(1)
c = b*d
T = (M+2)*(M+3)*(M+4)
roots = (one,b,c)
high = (one,X**4,(X*Y)**4)
gaps = (b-1,c-1,d-1)


def confluent(i,j,side):
    a,z = roots[i], roots[j]
    u,v = high[i], high[j]
    f = v*z**3 - u*a**3
    if side == 0:
        return f - (M+4)*u*a**2*(z-a)
    return (M+4)*v*z**2*(z-a) - f


def weights():
    result = {}
    for i,j in ((0,1),(0,2),(1,2)):
        a,z = roots[i],roots[j]
        u,v = high[i], high[j]
        h = z-a
        f = 6*(v*z**3 - u*a**3)
        forms = [f-6*h*(M+4)*u*a**2-3*h**2*(M+4)*(M+3)*u*a,
                 6*h*(M+4)*(v*z**2+u*a**2)-2*f,
                 f-6*h*(M+4)*v*z**2+3*h**2*(M+4)*(M+3)*v*z]
        for l, form in enumerate(forms,1):
            result[(i,)*(4-l)+(j,)*l] = (form,h**3)
    result[0,0,1,2]=(6*(confluent(0,2,0)*(b-1)**2-confluent(0,1,0)*(c-1)**2),
                     (c-b)*(c-1)**2*(b-1)**2)
    result[0,1,1,2]=(6*(confluent(1,2,0)*(b-1)**2-confluent(0,1,1)*(c-b)**2),
                     (c-1)*(c-b)**2*(b-1)**2)
    result[0,1,2,2]=(6*(confluent(1,2,1)*(c-1)**2-confluent(0,2,1)*(c-b)**2),
                     (b-1)*(c-b)**2*(c-1)**2)
    return {s: (p-T*X**(4-s.count(0))*Y**s.count(2)*q,q) for s,(p,q) in result.items()}


def literal(tag):
    src=(HERE/('AffineRow'+tag+'.lean')).read_text()
    w=int(re.search(r'width := (\d+)',src)[1])
    xs=[tuple(map(int,k)) for k in re.findall(r'⟨(\d+),(-?\d+)⟩',src)]
    entries={}
    for j,q,v in re.findall(r'⟨(\d+),(-?\d+),digits "([0-9a-f]+)"⟩',src):
        v=int(v,16)
        for i,p in xs:
            if p%4 or int(q)%4:
                raise ValueError('non-integral Laurent power')
            for r in range(13):
                v,t=divmod(v,2**w)
                z=t-2**(w-1)
                if z:
                    key=(r,1+p//4,1+int(q)//4,i,int(j))
                    if key in entries:
                        raise ValueError('duplicate coefficient')
                    entries[key]=z
        if v:
            raise ValueError('data outside the table')
    return ctx.from_dict(entries)


def main():
    W=weights()
    factors=(X**2*(b-1)*d,(X*Y)**2*(c-1),b*(X*Y)**2*(d-1))
    source=(HERE/'SourceIdentity.lean').read_text()
    rows = dict(re.findall(r'row([\d_]+)\.value M t u = D (\d+ \d+ \d+) ', source))
    if len(rows)!=9:
        raise ValueError('expected nine denominator triples')
    for label,chart in r5.certificate_rows():
        tic=monotonic()
        tag=''.join(k if k.isdigit() else '_' for k in label)
        n1,n2,n3=map(int,rows[tag].split())
        den=gaps[0]**n1*gaps[1]**n2*gaps[2]**n3
        # Every weight denominator divides b^3 times the recorded gap factors.
        extra=b**12
        common=extra*den
        total=ctx.constant(0)
        hi=tuple(max(col) for col in zip(*(p for p,_ in chart)))
        for p,k in chart:
            gain=one
            for a,t,f in zip(hi,p,factors):
                gain*=f**(a-t)
            if len(chart)==1:
                gain=b*d
            groups={}
            for (q,slots),coeff in r5.border().items():
                if p!=q:
                    continue
                u,v=one,one
                for t in slots:
                    r,s=W[t]
                    u*=r
                    v*=s
                e,rem=divmod(common,v)
                if rem:
                    raise ArithmeticError('pole denominator does not divide common scale')
                total+=k*coeff*gain*u*e
        payload=literal(tag)
        if total!=extra*payload:
            raise ArithmeticError(f'{tag} identity mismatch')
        print(label,'coefficient_count',len(payload),'residual',0,'wall_s',round(monotonic()-tic,2),flush=True)


if __name__=='__main__':
    main()
