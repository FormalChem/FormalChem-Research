"""Offline verification in Hartree units. The trial is exp(-a s) times P(s,t,u).
D=u(s²-t²) is the volume factor, up to a common constant. Compute D H exactly
before squaring. No action of H twice, and no quadrature of Coulomb singularities.
"""
from collections import defaultdict
from functools import cache
from math import factorial
from pathlib import Path
import json
from gmpy2 import mpq as Q
from flint import arb, ctx

ctx.prec = 256
beta = -Q(35,16)
target = -Q(14518737,5000000)
old = {(0,0,0):10000,(0,0,1):3221,(0,0,2):-542,(1,0,0):-982,
       (1,0,1):404,(0,2,0):1329,(2,0,0):133,(0,2,1):-46}
D = {(2,0,1):1,(0,2,1):-1}
def add(*ps):
    out=defaultdict(int)
    for p in ps:
        for m,c in p.items(): out[m]+=c
    return {m:c for m,c in out.items() if c}

def mul(p,q):
    out=defaultdict(int)
    for (i,j,k),c in p.items():
        for (l,m,n),d in q.items():
            out[i+l,j+m,k+n]+=c*d
    return {m:c for m,c in out.items() if c}

def scale(p,a):
    return {m:c*a for m,c in p.items() if a*c}

def image(p,a):
    def deriv(q,l):
        out={}
        for m,c in q.items():
            if m[l]:
                r=list(m)
                r[l]-=1
                out[tuple(r)]=c*m[l]
        return add(out,scale(q,-a)) if l==0 else out
    s,t,u=[deriv(p,l) for l in range(3)]
    lap=add(deriv(s,0),deriv(t,1),deriv(u,2))
    return add(mul(D,scale(lap,-1)),mul({(1,0,1):-4},s),mul({(0,1,1):4},t),
               mul({(2,0,0):-2,(0,2,0):2},u),
               mul({(1,0,2):-2,(1,2,0):2},deriv(s,2)),
               mul({(2,1,0):-2,(0,1,2):2},deriv(t,2)),
               mul({(2,0,0):1,(0,2,0):-1,(1,0,1):-8},p))

# For ordinary monomials first integrate t in [-u,u], then u in [0,s].
@cache
def mono(i,j,k,a):
    return Q(2*factorial(i+j+k+2),(j+1)*(j+k+2))/(2*a)**(i+j+k+3) if j%2==0 else Q(0)

def integrate(p,a):
    return sum(c*mono(*m,a) for m,c in p.items())

# For the squared image divide the density by D. x=t/s, y=u/s give
# 2 int_{0<x<y<1} x^j y^(k-1)/(1-x²) dx dy
# =2 sum_{n>=0} 1/[(j+1+2n)(j+k+1+2n)]. Separate 1,log(2),pi².
@cache
def angle(j,k):
    assert j>=0 and j%2==0 and j+k>=0
    if k<0:
        if k%2==0: return angle(j+k,-k)
        return (Q(2,k)*(sum((Q(1,l) for l in range(2,j+k,2)),Q(0))-sum((Q(1,l) for l in range(1,j,2)),Q(0))),Q(2,k),Q(0))
    if k==0:
        return -2*sum((Q(1,l*l) for l in range(1,j,2)),Q(0)),Q(0),Q(1,4)
    if k%2==0:
        return Q(2,k)*sum(Q(1,l) for l in range(j+1,j+k,2)),Q(0),Q(0)
    return (Q(2,k)*(sum((Q(1,l) for l in range(2,j+k,2)),Q(0))-
                   sum((Q(1,l) for l in range(1,j,2)),Q(0))),Q(2,k),Q(0))

def square_terms(p,a):
    acc=[Q(0)]*3
    for (i,j,k),c in p.items():
        n=i+j+k
        assert n>0
        w=c*factorial(n-1)/(2*a)**n
        for l,z in enumerate(angle(j,k)): acc[l]+=w*z
    return acc

def ball(x):
    return arb(str(x))
def combine(z):
    x,y,w=map(ball,z)
    return x+y*arb.const_log2()+w*arb.pi()**2
def enclosure(x,n=16):
    m=10**n
    return Q(int((x*m).lower().floor().unique_fmpz()),m), Q(int((x*m).upper().ceil().unique_fmpz()),m)

def verify(p,a):
    p={k:Q(v) for k,v in p.items() if v}
    a=Q(a)
    j=mul(p,D)
    h=image(p,a)
    den=integrate(mul(j,p),a)
    mean=integrate(mul(p,h),a)/den
    res=add(h,scale(j,-mean))
    v=[x/den for x in square_terms(mul(res,res),a)]
    var=combine(v)
    lo,hi=enclosure(var,19)
    floor=mean-hi/(beta-mean)
    assert den>0 and mean<beta and lo>0
    mom={(2,0,0):1,(0,2,0):1,(0,0,2):-1}
    dip=mul(mul(j,p),mom)
    return dict(a=a,terms=[[*k,v] for k,v in sorted(p.items())],norm_squared_reduced=den,
                energy=mean,energy_interval=enclosure(ball(mean)),variance_coefficients=v,
                variance_interval=(lo,hi),residual_norm_interval=enclosure(var.sqrt()),
                variance_capacity=(mean-target)*(beta-mean),temple_lower=floor,
                temple_interval=enclosure(ball(mean)-var/ball(beta-mean)),
                pass_energy=bool(mean<=-Q(29036,10000)),pass_floor=bool(floor>=target),
                dipole2=integrate(dip,a)/(3*den),dipole4=integrate(mul(dip,mom),a)/(5*den))

def verify_multi(terms):
    # terms = (s power,t power,u power,exponent,coefficient).
    ps=[{(i,j,k):Q(c)} for i,j,k,a,c in terms]
    ex=[Q(a) for i,j,k,a,c in terms]
    js=[mul(p,D) for p in ps]
    hs=[image(p,a) for p,a in zip(ps,ex)]
    pairs=[(i,j,(a+b)/2) for i,a in enumerate(ex) for j,b in enumerate(ex)]
    def form(left,right):
        return sum(integrate(mul(left[i],right[j]),a) for i,j,a in pairs)
    for i,j,a in pairs:
        assert integrate(mul(hs[i],ps[j]),a)==integrate(mul(ps[i],hs[j]),a)
    den=form(js,ps)
    mean=form(hs,ps)/den
    z=[square_terms(mul(hs[i],hs[j]),a) for i,j,a in pairs]
    v=[sum(c)/den for c in zip(*z)]
    v[0]-=mean**2
    var=combine(v)
    lo,hi=enclosure(var,19)
    floor=mean-hi/(beta-mean)
    assert den>0 and mean<beta and lo>0
    mom={(2,0,0):1,(0,2,0):1,(0,0,2):-1}
    dip=[mul(j,mom) for j in js]
    return dict(terms=terms,norm_squared_reduced=den,energy=mean,energy_interval=enclosure(ball(mean)),
                variance_coefficients=v,variance_interval=(lo,hi),residual_norm_interval=enclosure(var.sqrt()),
                variance_capacity=(mean-target)*(beta-mean),temple_lower=floor,
                temple_interval=enclosure(ball(mean)-var/ball(beta-mean)),
                pass_energy=bool(mean<=-Q(29036,10000)),pass_floor=bool(floor>=target),
                dipole2=form(dip,ps)/(3*den),dipole4=form(dip,[mul(p,mom) for p in ps])/(5*den))

def independent_image(terms):
    """Cross-check via the two radii and their cosine laws, polynomial by polynomial."""
    from flint import fmpq_mpoly_ctx,fmpq
    r,b,u=fmpq_mpoly_ctx.get(["r","b","u"]).gens()
    for i,j,k,a,c in terms:
        p=(r+b)**i*(r-b)**j*u**k
        def dr(z,l): return z.derivative(l)-fmpq(str(a))*z
        x,y,z=dr(p,0),dr(p,1),p.derivative(2)
        # Multiply by 4*r*b*u before collecting terms.
        out=-2*r*b*u*(dr(x,0)+dr(y,1)+2*z.derivative(2))
        out-=4*b*u*x+4*r*u*y+8*r*b*z
        out-=2*b*(r*r+u*u-b*b)*x.derivative(2)+2*r*(b*b+u*u-r*r)*y.derivative(2)
        out+=(4*r*b-8*(r+b)*u)*p
        h=image({(i,j,k):Q(1)},a)
        assert out==sum(fmpq(str(v))*(r+b)**l*(r-b)**m*u**n for (l,m,n),v in h.items())
    return len(terms)

def rational_replay(v):
    # Finite alternating arctan bounds, Machin identity and atanh(1/3).
    def atan(n):
        p=sum(Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(24))
        return p,p+Q(1,49*n**49)
    a,b=atan(5),atan(239)
    pi=(16*a[0]-4*b[1],16*a[1]-4*b[0])
    ln=sum(Q(2,(2*j+1)*3**(2*j+1)) for j in range(36))
    log2=(ln,ln+Q(9,4*73*3**73))
    p,q,r=v["variance_coefficients"]
    assert q<0<r
    lo=p+q*log2[1]+r*pi[0]**2
    hi=p+q*log2[0]+r*pi[1]**2
    assert v["variance_interval"][0]<=lo<=hi<=v["variance_interval"][1]
    assert v["energy"]-hi/(-Q(5,2)-v["energy"])>=-Q(1451869,500000)
    return dict(pi=pi,log2=log2,variance_inside_arb_endpoints=True,
                bare_temple_floor=-Q(1451869,500000))
