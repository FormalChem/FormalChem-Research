"""Numerical independent small-basis comparison with PySCF, s and p shells."""
import numpy as np
from pyscf import fci
from trial import CI,small,basis,orthogonal
from itertools import product

def reference():
    b=basis(small)
    t=CI(b)
    A,h,rs=orthogonal(b)
    orbitals=[(l,i,m) for l,g in enumerate(b) for i in range(len(g)) for m in range(2*l+1)]
    n=len(orbitals)
    H=np.zeros((n,n));eri=np.zeros((n,)*4)
    for i,(a,r,u) in enumerate(orbitals):
        for j,(b,s,v) in enumerate(orbitals):
            if a==b and u==v:H[i,j]=h[a][r,s]
            for k,(c,w,x) in enumerate(orbitals):
                for l,(d,z,y) in enumerate(orbitals):
                    if a==b and c==d and u==v and x==y:
                        eri[i,j,k,l]=(rs[a,a,c,c,0][r,s,w,z] if a<=c else rs[c,c,a,a,0][w,z,r,s])
                    if a!=b and c!=d and (u if a else v)==(x if c else y):
                        p,q=(s,r) if a else (r,s)
                        f,g=(z,w) if c else (w,z)
                        eri[i,j,k,l]=rs[0,1,0,1,1][p,q,f,g]/3
                    if a==b==c==d==1:
                        eri[i,j,k,l]+=rs[1,1,1,1,2][r,s,w,z,][()]*(3*((u==x and v==y)+(u==y and v==x))-2*(u==v and x==y))/25
    pairs=fci.cistring.gen_occslst(range(n),2)
    def expand(vec):
        T=np.zeros((n,n))
        for i,(a,r,u) in enumerate(orbitals):
            for j,(b,s,v) in enumerate(orbitals):
                if a==b and u==v:T[i,j]=vec[t.off[a]+r*t.dims[a]+s]/np.sqrt(2*a+1)
        return T
    out={}
    for rank in (1,2):
        e,cd,_=t.optimize(rank, None if rank==1 else cd)
        wave=0
        for U,V in zip(*cd):
            C,D=map(expand,(U,V))
            i,k=pairs.T[:,:,None];j,l=pairs.T[:,None,:]
            wave+=C[i,j]*D[k,l]+D[i,j]*C[k,l]-C[i,l]*D[k,j]-D[i,l]*C[k,j]
        wave/=np.linalg.norm(wave)
        energy=fci.direct_spin1.energy(H,eri,wave,n,(2,2))
        out[str(rank)]={'pair_ci':float(e),'pyscf':float(energy)}
    out['full_ci_numeric']=float(fci.direct_spin1.kernel(H,eri,n,(2,2),tol=1e-11,max_cycle=160)[0])
    return out
if __name__=='__main__':print(reference())

def reference_d():
    """Independent crossing check with d orbitals, no Gaunt table from trial.py.
    Gauss-Legendre x periodic quadrature integrates all polynomial moments to
    degree 8. Only the STO radial integrals and trial vector are shared.
    """
    from scipy.special import eval_legendre
    from numpy.polynomial.legendre import leggauss
    from trial import medium
    b=basis([small[0],small[1],[4.]])
    ci=CI(b); _,h,R=orthogonal(b)
    u,w=leggauss(6)
    t=np.arange(12)*np.pi/6
    x=(np.sqrt(1-u[:,None]**2)*np.cos(t)).ravel()
    y=(np.sqrt(1-u[:,None]**2)*np.sin(t)).ravel()
    z=u.repeat(len(t))
    W=w.repeat(len(t))/(2*len(t))
    xyz=np.array([x,y,z])
    Y=[np.ones((1,len(x))),np.sqrt(3)*xyz,
       np.sqrt(15)*np.array([x*y,y*z,x*z,(x*x-y*y)/2,(3*z*z-1)/np.sqrt(12)])]
    M=np.vstack(Y)
    levels=np.repeat(np.arange(3),[1,3,5])
    A=[(m,r) for m,a in enumerate(levels) for r in range(len(b[a]))]
    dim=len(A)
    Ypair=((M[:,None,:]*M[None,:,:])*W).reshape(len(M)**2,-1)
    V=[(Ypair@eval_legendre(k,xyz.T@xyz)@Ypair.T).reshape((len(M),)*4) for k in range(5)]
    H=np.zeros((dim,dim));eri=np.zeros((dim,)*4)
    for i,(m,r) in enumerate(A):
        for j,(n,s) in enumerate(A):
            if m==n:H[i,j]=h[levels[m]][r,s]
            for k,(p,q) in enumerate(A):
                for l,(a,d) in enumerate(A):
                    g1,g2=sorted([(levels[m],r),(levels[n],s)])
                    g3,g4=sorted([(levels[p],q),(levels[a],d)])
                    if (g1[0],g2[0])>(g3[0],g4[0]):g1,g2,g3,g4=g3,g4,g1,g2
                    for L,B in enumerate(V):
                        key=g1[0],g2[0],g3[0],g4[0],L
                        # Integrals with three or four different single-particle
                        # angular labels cannot enter this pair CI expectation.
                        if key in R:eri[i,j,k,l]+=B[m,n,p,a]*R[key][g1[1],g2[1],g3[1],g4[1]]
    e,cd,_=ci.optimize()
    pairs=fci.cistring.gen_occslst(range(dim),2)
    def expand(vec):
        out=np.zeros((dim,dim))
        for i,(m,r) in enumerate(A):
            for j,(n,s) in enumerate(A):
                a=levels[m]
                if m==n:out[i,j]=vec[ci.off[a]+r*ci.dims[a]+s]/np.sqrt(2*a+1)
        return out
    C,D=map(expand,(cd[0][0],cd[1][0]))
    i,k=pairs.T[:,:,None];j,l=pairs.T[:,None,:]
    wave=C[i,j]*D[k,l]+D[i,j]*C[k,l]-C[i,l]*D[k,j]-D[i,l]*C[k,j]
    wave/=np.linalg.norm(wave)
    return dict(pair_ci=e,pyscf=float(fci.direct_spin1.energy(H,eri,wave,dim,(2,2))))
