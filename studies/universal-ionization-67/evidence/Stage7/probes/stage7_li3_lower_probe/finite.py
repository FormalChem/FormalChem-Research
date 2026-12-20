"""Finite Li PQG/T1/T2. The SDP does not bound the untruncated problem.
Use exact STO integrals, rational Gram-Schmidt, Arb normalization and
the existing integer Gram and affine certificates. Magnetic p components
are (x-iy), z, (x+iy), each normalized separately. Angular integrals are
sphere averages. All unnormalized matrix elements are rational.
"""
import sys
from functools import cache
from itertools import combinations, product
from fractions import Fraction as F
from math import factorial
from flint import arb, ctx
from pairs import Q, PROBES, triangle
sys.path.insert(0,str(PROBES / 'be2m_jastrow_2rdm'))
from rdm import Model

def build():
    ctx.prec=192
    base=[(0,Q(11,4)),(0,Q(5)),(1,Q(4,5)),(1,Q(3))]
    orbitals=[(0,0),(1,0),(2,0),(3,-1),(3,0),(3,1)]
    def dot(i,j):
        return int(i==-j)*(1+int(i!=0))
    def moment(i,j,k):
        n,x=base[i];m,y=base[j]
        return factorial(n+m+k)/(x+y)**(n+m+k+1)
    rot=[]
    for i in range(len(base)):
        v=[Q(i==j) for j in range(4)]
        for u in rot if i<3 else []:
            def inner(v,w):
                return sum(x*y*moment(a,b,2) for a,x in enumerate(v) for b,y in enumerate(w))
            c=inner(u,v)/inner(u,u)
            v=[x-c*y for x,y in zip(v,u)]
        rot.append(v)
    def transform(i):
        return [(j,x) for j,x in enumerate(rot[orbitals[i][0]]) if x]
    def ell(i):
        return int(orbitals[i][0]==3)
    def single(i,j,kin):
        l=ell(i)
        if (l,orbitals[i][1])!=(ell(j),orbitals[j][1]): return Q(0)
        f=Q(dot(-orbitals[i][1],orbitals[j][1]),3) if l else Q(1)
        def raw(a,b):
            if not kin:return moment(a,b,2)
            n,x=base[a];m,y=base[b]
            return ((n*m+2*l)*moment(a,b,0)-(n*y+m*x+6)*moment(a,b,1)+x*y*moment(a,b,2))/2
        return f*sum(v*w*raw(a,b) for a,v in transform(i) for b,w in transform(j))
    norms=[single(i,i,False) for i in range(6)]
    assert all(x>0 for x in norms) and not any(single(i,j,False) for i,j in combinations(range(6),2))
    @cache
    def kernel(i,j,k,l,L):
        (a,x),(b,y),(c,z),(d,w)=[base[r] for r in (i,j,k,l)]
        return triangle(a+b+1-L,x+y,c+d+2+L,z+w)+triangle(c+d+1-L,z+w,a+b+2+L,x+y)
    @cache
    def eri(i,j,k,l):
        def R(L):
            return sum(u*v*w*t*kernel(a,b,c,d,L) for (a,u),(b,v),(c,w),(d,t) in
                       product(*map(transform,(i,j,k,l))))
        a,b,c,d=[s*orbitals[r][1] for s,r in zip((-1,1,-1,1),(i,j,k,l))]
        if a+b+c+d:return Q(0)
        p,q,r,s=map(ell,(i,j,k,l))
        if not (p+q+r+s):return R(0)
        if p+q+r+s==2:
            if p and q:return R(0)*dot(a,b)/3
            if r and s:return R(0)*dot(c,d)/3
            return R(1)*dot(a+b,c+d)/9
        if p+q+r+s==4:
            return (R(0)*dot(a,b)*dot(c,d)/9+R(2)*
                    (3*(dot(a,c)*dot(b,d)+dot(a,d)*dot(b,c))-2*dot(a,b)*dot(c,d))/225)
        return Q(0)
    scale=10**13
    def encode(value,ids):
        y=arb(str(value))*scale
        for i in ids:y/=arb(str(norms[i//2])).sqrt()
        n=int(round(float(y)))
        assert abs(y-n)<1
        return n
    def one(i,j):
        return encode(single(i//2,j//2,True),(i,j)) if i%2==j%2 else 0
    def two(i,j,k,l):
        return eri(i//2,k//2,j//2,l//2) if i%2==k%2 and j%2==l%2 else Q(0)
    pairs=list(combinations(range(12),2))
    h=[[one(i,j) for j in range(12)] for i in range(12)]
    v=[[encode(two(i,j,k,l)-two(i,j,l,k),(i,j,k,l)) for k,l in pairs] for i,j in pairs]
    assert v==list(map(list,zip(*v))) and h==list(map(list,zip(*h)))
    return dict(h=h,v=v,scale=scale,max_entry_error=str(F(1,scale))),base

def finite():
    ints,base=build()
    out={'scope':'finite 3s + one p shell only','radial_n_zeta':base}
    model=Model(12,[0,0,0,1,1,1],[0,0,0,-1,0,1],3)
    for level in ('PQG','PQGT1','PQGT1T2'):
        rec=model.solve(ints,level)
        out[level]={k:v for k,v in rec.items() if 'proposal' not in k}
        print(level,rec['status'], rec['lower_Ha'],rec['upper_Ha'],flush=True)
    return out

if __name__=='__main__': finite()
