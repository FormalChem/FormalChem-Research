"""Unrestricted quadratic-form floors. Distances use normalized sphere measure.

For h=-Delta/2-3/r let B=h1+h2+lambda/d. In the low space of h1+h2,
d^-1 >= P(PdP)^-1 P by weighted Schwarz. A target b below the omitted
levels requires PdP <= lambda/(b-h1-h2) there. Drop only 1s^2 to
obtain a codimension-one separator. Singlet and triplet pair symmetries
are both included. No one-electron basis truncation in the resulting floor.

For lambda=2 sum B over pairs and divide by two. The sum of projections
onto a normalized singlet two-electron ground state has norm <= 1 on
wedge^3: its contraction C satisfies CC* = I - gamma (trace gamma = 2)
on wedge^1 by CAR. The singlet/triplet projector sums are (3/2,3/2)
or (0,3) by S^2. Thus one ground pair at most, not 3/2.
"""
from functools import cache
from itertools import product
from math import comb, factorial
from pathlib import Path
import sys
from gmpy2 import mpq as Q
import numpy as np
from scipy.linalg import eigh

PROBES = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROBES / 'stage5_he3_verify_probe'))
import verify as hy

TARGET = -Q(374851,50000)

@cache
def radial(n, l):
    z=Q(3,n)
    return [(i+l,z,(-2*z)**i*comb(n+l,n-l-1-i)/factorial(i)) for i in range(n-l)]

@cache
def density(n,l,m,k):
    return tuple((i+j,a+b,x*y) for i,a,x in radial(n,l) for j,b,y in radial(m,k))

def norm(n,l):
    return sum(x*factorial(i+2)/a**(i+3) for i,a,x in density(n,l,n,l))

@cache
def triangle(i,a,j,b):
    # r>s>0
    return sum(comb(i,k)*factorial(k)*factorial(i+j-k)/a**(k+1)/(a+b)**(i+j-k+1)
               for k in range(i+1))

@cache
def distance(x,y,l):
    # Integrate P_l(cos theta) d12 dcos(theta)/2.
    def half(i,a,j,b):
        return (triangle(i+3-l,a,j+2+l,b)/(1-2*l)+
                triangle(i+1-l,a,j+4+l,b)/(3+2*l))/(2*l+1)
    return sum(u*v*(half(i,a,j,b)+half(j,b,i,a)) for i,a,u in x for j,b,v in y)

def gram(n,m,l,sign):
    return (distance(density(1,0,1,0),density(n,l,m,l),0)
            +sign*distance(density(1,0,m,l),density(n,l,1,0),l))

def bf(block_max,sign,b,lam):
    # Unnormalized (1 + sign*swap)/sqrt(2) on (1s,nl), n>=2.
    assert -Q(9,2)*(1+Q(1,(block_max+1)**2)) >= b
    out=[]
    for l in range(block_max):
        ids=[n for n in range(max(2,l+1),block_max+1) if b > -Q(9,2)*(1+Q(1,n*n))]
        if not ids: continue
        M=[[-gram(n,m,l,sign) for m in ids] for n in ids]
        piv=[]
        for i,n in enumerate(ids):
            mass=norm(1,0)*norm(n,l)
            M[i][i]+=lam*mass/(b+Q(9,2)*(1+Q(1,n*n)))
            t=M[i][i]
            if t<=0: return None
            piv.append(t/mass)
            for j in range(i+1,len(ids)):
                for k in range(i+1,len(ids)):
                    M[j][k]-=M[j][i]*M[i][k]/t
        out.append(dict(l=l,n=ids,pivots=piv))
    return out

def separator(sign,lam=2,M=6):
    lo,hi=-5625000,-4500000-((4500000+(M+1)**2-1)//(M+1)**2)
    while hi-lo>1:
        m=(hi+lo)//2
        if bf(M,sign,Q(m,10**6),lam) is None: hi=m
        else: lo=m
    b=Q(lo,10**6)
    return dict(floor=b,channels=bf(M,sign,b,lam),last_shell=M)

def core(lam,b,degree,a,subset=None):
    # D=u(s^2-t^2), h2 in the shared formula uses Z=2, lambda=1.
    terms=subset or [(i,j,k) for i,j,k in product(range(degree+1),repeat=3)
                     if i+j+k<=degree and j%2==0]
    def image(p):
        return hy.add(hy.image(p,a),hy.mul({(1,0,1):-4,(2,0,0):lam-1,(0,2,0):1-lam},p))
    polys=[{m:Q(1)} for m in terms]
    A,B=[np.array([[float(hy.integrate(hy.mul(f,g),a)) for f in polys] for g in maps])
         for maps in [[image(f) for f in polys],[hy.mul(hy.D,f) for f in polys]]]
    assert np.array_equal(A,A.T)
    v=eigh(A,B)[1][:,0]
    p={k:Q(round(10**12*x/v[0]),10**12) for k,x in zip(terms,v)}
    psi=hy.mul(p,hy.D)
    norm2=hy.integrate(hy.mul(p,psi),a)
    E=hy.integrate(hy.mul(p,image(p)),a)/norm2
    residual=hy.add(image(p),hy.scale(psi,-E))
    vc=[v/norm2 for v in hy.square_terms(hy.mul(residual,residual),a)]
    vlo,vhi=hy.enclosure(hy.combine(vc),18)
    assert norm2>0 and 0<vlo<=vhi and E < b
    # overlap with bare 1s^2, unnormalized norms use the same Jacobian
    g=hy.integrate(psi,(a+3)/2)
    pp=g*g/(norm2*hy.integrate(hy.D,Q(3)))
    return dict(lambda_ee=lam,a=a,coefficients=[[*k,x] for k,x in p.items()],
                norm=norm2,mean=E,variance_coeffs=vc,variance=[vlo,vhi],separator=b,
                lower=E-vhi/(b-E),bare_core_overlap_squared=pp)

def run():
    small=[(0,0,0),(0,0,1),(1,0,0),(0,2,0),(0,0,2)]
    one=core(1,-Q(45,8),0,Q(3))
    two=core(1,-Q(45,8),1,Q(11,4),small[:2])
    five=core(1,-Q(45,8),2,Q(11,4),small)
    li=core(1,-Q(45,8),7,Q(29,10))
    s=separator(1); t=separator(-1)
    pair=core(2,s['floor'],7,Q(5,2))
    raw=Q(3,4)*(pair['lower']+t['floor'])
    occ=(pair['lower']+s['floor']/2+3*t['floor']/2)/2
    quartet=-Q(27,4)
    assert quartet>occ and occ>raw
    d=distance(density(1,0,1,0),density(1,0,1,0),0)/norm(1,0)**2
    assert d==Q(35,48)
    return dict(li_plus=[one,two,five,li],singlet_separator=s,triplet=t,
                doubled_repulsion=pair,spin_only=raw,with_occupation=occ,
                quartet_bare=quartet,margin_mHa=1000*(occ-TARGET),
                direct_BF=-Q(81,8)+1/d,bare_mean_distance=d)

if __name__=='__main__':
    rec=run()
    for t in rec['li_plus']+[rec['doubled_repulsion']]:
        print(len(t['coefficients']),float(t['mean']),float(t['variance'][1]),float(t['lower']))
    print([float(rec[k]['floor']) for k in ['singlet_separator','triplet']])
    print(float(rec['spin_only']),float(rec['with_occupation']))
