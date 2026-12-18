"""Stdlib-only integer replay for the saved Li- geminal trial. No optimizer or NumPy.
The output reduces to the four quantities in exact.py times a common D^4.
No calculation relies on the floating-point fields in results.json.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb,factorial,lcm
from pathlib import Path
import json

def mul(A,B):
    return [[sum(u*v for u,v in zip(row,col)) for col in zip(*B)] for row in A]

def sandwich(A,S,B):
    return [mul(mul(a,s),b) for a,s,b in zip(A,S,B)]

def trace(A,B):
    return sum((2*l+1)*a[i][j]*b[j][i] for l,(a,b) in enumerate(zip(A,B))
               for i,j in product(range(len(a)),repeat=2))

def moment(n,x):
    return factorial(n)/x**(n+1)

def triangular(i,j,x,y):
    # r > t, (r-t)^k t^(i-k+j)
    return sum(comb(i,k)*moment(k,x)*moment(i+j-k,x+y) for k in range(i+1))

def density(u,v):
    return u[0]+v[0],u[1]+v[1]

# Coefficients of P_a * P_b. The angular convolution against P_L
# uses coefficient/(2L+1).
products={(0,0):{0:1},(0,1):{1:1},(0,2):{2:1},
          (1,1):{0:Q(1,3),2:Q(2,3)},(1,2):{1:Q(2,5),3:Q(3,5)},
          (2,2):{0:Q(1,5),2:Q(2,7),4:Q(18,35)}}

def replay(rec):
    basis=[[(n,Q(z)) for n,z in group] for group in rec['basis']]
    pairs=[p for c,d in rec['integer_geminals'] for p in [(c,d),(d,c)]]
    @cache
    def kernel(L,t,u):
        n,x=t;m,y=u
        return triangular(n+1-L,m+2+L,x,y)+triangular(m+1-L,n+2+L,y,x)
    def coulomb(L,t,u):
        return kernel(L,*sorted((t,u)))
    def single(a,u,v):
        n,x=u;m,y=v
        # Apply the radial Laplacian on the ket, in contrast to the gradient form.
        return ((a*(a+1)-m*(m+1))*moment(n+m,x+y)
                +(2*(m+1)*y-6)*moment(n+m+1,x+y)-y*y*moment(n+m+2,x+y))/2
    S=[[[moment(n+m+2,x+y) for m,y in g] for n,x in g] for g in basis]
    H=[[[single(a,u,v) for v in g] for u in g] for a,g in enumerate(basis)]
    W=[];J=[]
    for a,g in enumerate(basis):
        for b,h in enumerate(basis):
            f=(2*a+1)*(2*b+1)
            terms=products[min(a,b),max(a,b)]
            for i,j in product(range(len(g)),repeat=2):
                for k,m in product(range(len(h)),repeat=2):
                    u,v=density(g[i],h[k]),density(g[j],h[m])
                    w=f*sum(Q(c,2*L+1)*coulomb(L,u,v) for L,c in terms.items())
                    z=f*coulomb(0,density(g[i],g[j]),density(h[k],h[m]))
                    W.append((a,i,j,b,k,m,w))
                    J.append((a,i,j,b,k,m,z))
    D=lcm(*(v.denominator for M in (S,H) for A in M for row in A for v in row),
          *(v.denominator for B in (W,J) for *_,v in B))
    def integer(q):
        return q.numerator*(D//q.denominator)
    S,H=([[[integer(v) for v in row] for row in M] for M in B] for B in (S,H))
    W,J=([(a,i,j,b,k,m,integer(w)) for a,i,j,b,k,m,w in B] for B in (W,J))
    def op(V,A,B):
        return sum(v*A[a][i][j]*B[b][k][m] for a,i,j,b,k,m,v in V)
    mass=one=within=between=0
    for (C,E),(F,G) in product(pairs,repeat=2):
        CF=sandwich(C,S,F);EG=sandwich(E,S,G)
        CG=sandwich(C,S,G);FE=sandwich(F,S,E)
        FEG=sandwich(FE,S,G)
        CGEF=sandwich(CG,S,sandwich(E,S,F))
        m=trace(EG,S)
        mass+=trace(CF,S)*m-trace(CGEF,S)
        one+=4*(trace(CF,H)*m-trace(CGEF,H))
        within+=D*(2*op(W,C,F)*m-4*op(W,C,FEG))
        between+=D*(4*op(J,CF,EG)-2*op(W,CG,FE))
    numerator=one+within+between
    e=Q(numerator,mass)
    return dict(common_denominator=str(D),D_bits=D.bit_length(),mass_times_D4=str(mass),
                numerator_times_D4=str(numerator),unique_radial_kernels=kernel.cache_info().currsize,
                target_cross_product=str(-374851*mass-50000*numerator),energy=str(e),
                positive_mass=mass>0,passes=mass>0 and -374851*mass>=50000*numerator,
                agrees_fraction=(str(e)==rec['energy'] and all(Q(v,D**4)==Q(rec[name]) for name,v in zip(
                    ['mass','one_body','coulomb_within_minus_cycle_edges','coulomb_between_minus_cycle_diagonals'],
                    [mass,one,within,between]))))

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('results.json').read_text())
    for name,rec in data['trials'].items():
        rep=replay(rec)
        print(name,'D_bits',rep['D_bits'],'kernels',rep['unique_radial_kernels'],
              'agrees_fraction',rep['agrees_fraction'],'passes',rep['passes'])
