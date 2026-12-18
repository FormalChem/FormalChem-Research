"""Exact two-eigenvalue formulas, obstruction to all diagonal lower bounds, and Hessian limit."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sys
import sympy as sp

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"general_m_frontier_r2"))
from quartic import finite_weight


def run():
    a,b,h,x,y,z=sp.symbols('a b h x y z',positive=True)
    mat=sp.Matrix([[a*(x+y),h*x,h*y],[h*x,b*x,0],[h*y,0,b*y]])
    vec=sp.Matrix([2*h,b,b])
    const=h*(x+y)**2+b*(x+y)*z
    sol=sp.Matrix([0,1/x,1/y])
    assert (mat*sol-vec).applyfunc(sp.expand)==sp.zeros(3,1)
    assert sp.cancel(x*y*z*vec.dot(sol)/const-b*z/(h*(x+y)+b*z))==0
    print(json.dumps(dict(exact="spectral_collision",p=["x","y","z"],M_inv_v=["0","1/x","1/y"],
                          ratio="b*z/(h*(x+y)+b*z)",supremum="1")))
    for roots in ((2,1,1),(200,101,100)):
        w=finite_weight(roots,1)
        p={(0,1):1,(0,2):1,(1,2):20}
        mat=sp.zeros(3)
        vec=sp.Matrix([w(i,i,*[j for j in range(3) if j!=i]) for i in range(3)])
        c=0
        for (i,j),e in p.items():
            mat[i,i]+=e*w(i,i,i,j)
            mat[j,j]+=e*w(i,j,j,j)
            mat[i,j]=mat[j,i]=e*w(i,i,j,j)/2
            c+=e**2*w(i,i,j,j)/2+20*vec[3-i-j]/e
        inv=mat.inv()
        signed=sp.diag(-1,1,1)*vec
        r=20*vec.dot(inv*vec)/c
        obstruct=20*signed.dot(inv*signed)/c
        assert r<1<obstruct
        print(json.dumps(dict(exact="diagonal_obstruction",n=1,roots=roots,p=list(p.values()),
                              actual_ratio=str(r),lower_bound_for_every_diagonal_majorant_ratio=str(obstruct))))
    # Exact limiting equal-gap quadratic weights, up to one common positive factor.
    # W2 = sum over unordered pairs of (h_i-h_j)^2, independent of n after normalization.
    t=sp.symbols('t',positive=True)
    hvals=(-1,0,1)
    def w(*idx):
        return sum((hvals[i]-hvals[j])**2 for k,i in enumerate(idx) for j in idx[k+1:])
    mat=sp.zeros(3)
    v=sp.Matrix([w(i,i,*[j for j in range(3) if j!=i]) for i in range(3)])
    c=0
    for (i,j),e in {(0,1):1,(0,2):t,(1,2):1}.items():
        mat[i,i]+=e*w(i,i,i,j)
        mat[j,j]+=e*w(i,j,j,j)
        mat[i,j]=mat[j,i]=Q(w(i,i,j,j),2)*e
        c+=Q(w(i,i,j,j),2)*e**2+v[3-i-j]*t/e
    ratio=sp.factor(t*v.dot(mat.inv()*v)/c)
    diff=sp.fraction(sp.factor(sp.diff(ratio,t)))[0]
    print(json.dumps(dict(exact="equal_log_gaps_quadratic_limit_symmetric_slice",
                          log_spectrum=[-1,0,1],p=["1","t","1"],ratio=str(ratio),
                          stationary_numerator=str(diff),roots=[str(z) for z in sp.nroots(diff,maxsteps=120)
                                                               if z.is_real and z>0])))

if __name__=='__main__':
    run()
