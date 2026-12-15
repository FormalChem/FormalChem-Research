"""Clarabel PSD Gram kernels for finite radii, exact rational postprocessing.
G_l = radial PSD matrix. Subtract sum G_l(i,j) P_l(t), including l=0.
For powers/mixtures the discarded multipoles l>L are PSD since each
radial kernel is a positive combination of a congruence of exp(-a |x-y|)
in log radius with a>=0. For the cutoff use full Coulomb instead.
The finite support restriction is essential, including for the rational
certificates. No interpolation between different radii is claimed.
"""
import os
for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'):
    os.environ[var]='1'
from fractions import Fraction as F
from math import comb, sqrt, floor, ceil
from scipy.optimize import minimize
import numpy as np
import clarabel
from scipy import sparse as sp
from numpy.polynomial.legendre import legvander

def positive_definite(matrix):
    # Exact Schur pivots of the rounded Gram blocks.
    a=[row[:] for row in matrix]
    n=len(a)
    for i in range(n):
        if a[i][i]<=0: return False
        for j in range(i+1,n):
            for k in range(j,n):
                a[j][k]-=a[i][j]*a[i][k]/a[i][i]
    return True

def bernstein(poly):
    n=len(poly)-1
    return [sum(poly[j]*F(comb(k,j),comb(n,j)) for j in range(k+1)) for k in range(n+1)]

def leaf_count(b,depth=0):
    if min(b)>=0: return 1
    if b[0]<0 or b[-1]<0 or depth>=26: raise ArithmeticError("angle not certified")
    left=[];right=[]
    while b:
        left.append(b[0]);right.append(b[-1])
        b=[(x+y)/2 for x,y in zip(b,b[1:])]
    return leaf_count(left,depth+1)+leaf_count(right[::-1],depth+1)

def angular_proof(r,u,h,g,G,k,full):
    # x in [0,1]. For full Coulomb x parametrizes pair distance linearly,
    # so multiplying by distance gives a polynomial of degree <=2L+1.
    a=(r*h+u*g)/2
    w=(h+g)/2
    if w==0: return 0
    if full:
        distance=[abs(r-u),2*min(r,u)]
        t=[(r*r+u*u)/(2*r*u)-v/(2*r*u) if j==0 else -v/(2*r*u)
           for j,v in enumerate(np.convolve(distance,distance))]
    else: t=[F(-1),F(2)]
    leg=[[F(1)],t]
    for l in range(1,len(G)-1):
        v=[(2*l+1)*x for x in np.convolve(t,leg[l])]
        for i,x in enumerate(leg[l-1]): v[i]-=l*x
        leg.append([x/(l+1) for x in v])
    poly=[F(0)]*len(leg[-1])
    for l,m in enumerate(G):
        coeff=-m if full else a/max(r,u)*(min(r,u)/max(r,u))**l-m
        for j,x in enumerate(leg[l]): poly[j]+=coeff*x
    poly[0]-=k*w
    if full:
        poly=list(np.convolve(poly,distance))
        poly[0]+=a
    return leaf_count(bernstein(poly))

def shell_upper(r,h,full):
    if full:
        # Put almost all unweighted mass on the zero shell, opposite
        # vanishing mass on the nearest positive shell in shrinking caps.
        v=r[1]/(r[1]+r[0])
        return dict(upper=str(F(ceil(v*10**9),10**9)),type='antipodal limit')
    n=len(h)
    a=np.array(list(map(float,r)))
    b=np.array(list(map(float,h)))
    f=a*b
    K=(f[:,None]+f[None,:])/(2*np.maximum.outer(a,a))
    def objective(m):
        p=K@m
        v=(m@p)/(b@m)
        return v,(2*p-v*b)/(b@m)
    sol=minimize(objective,np.full(n,1/n),jac=True,method='SLSQP',bounds=[(0,1)]*n,
                 constraints=[dict(type='eq',fun=lambda m:m.sum()-1,jac=lambda m:np.ones(n))],
                 options=dict(ftol=1e-13,maxiter=500))
    m=[max(0,round(float(x)*10**9)) for x in sol.x]
    v=sum(m[i]*m[j]*r[i]*h[i]/max(r[i],r[j]) for i in range(n) for j in range(n))
    v/=sum(m)*sum(x*y for x,y in zip(m,h))
    return dict(upper=str(F(ceil(v*10**9),10**9)),type='uniform shells',counts=m)

def solve(mode,L):
    n=9
    r=[F(201,200)**(20*i) for i in range(n)]
    profile={'power':lambda i,x:F(201,200)**(69*i),
             'blend':lambda i,x:(x**3+x**4)/2,
             'cutoff':lambda i,x:(x-1)**2/x}
    h=[profile[mode](i,x) for i,x in enumerate(r)]
    full=mode=='cutoff'
    nodes=[i for i in range(n) if h[i]>0]
    pairs=[(i,j) for j in nodes for i in nodes if i<=j]
    stride=len(pairs)
    first={p:a for a,p in enumerate(pairs)}
    dim=stride*(L+1)+1
    # G_l = diag(sqrt(h)) X_l diag(sqrt(h)); upper triangle of X_l.
    weights=np.array([1 if i==j else sqrt(2) for i,j in pairs]*(L+1))
    X=sp.diags(-weights,0,shape=(dim-1,dim),format='csc')
    q=np.zeros(dim); q[-1]=-1
    settings=clarabel.DefaultSettings()
    settings.verbose=False
    settings.max_threads=1
    settings.tol_gap_abs=settings.tol_gap_rel=settings.tol_feas=1e-9
    # Angular constraints include all discrete extrema found by separation.
    active=[(i,j) for j in range(n) for i in range(j+1) if h[i]+h[j]>0]
    ts=np.linspace(-1,1,4001)
    phi=legvander(ts,L)
    rhs=[]; scale=[]; col=[]
    for i,j in active:
        v,w=float(r[i]),float(r[j])
        b,c=float(h[i]),float(h[j])
        factor=(v*b+w*c)/(b+c)
        if full:
            # At coincidence only, replace +infty by a large finite upper
            # constraint in the search. Rational proof uses exact distance.
            rhs.append(factor/np.sqrt(np.maximum(1e-12,(w-v)**2+2*v*w*(1-ts))))
        else: rhs.append(factor/w*(phi@(v/w)**np.arange(L+1)))
        scale.append(2*sqrt(b*c)/(b+c))
        col.append(first.get((i,j),0))
    rhs=np.array(rhs);scale=np.array(scale);col=np.array(col)
    indices=np.arange(len(active))
    ii,tt=np.meshgrid(indices,np.arange(0,len(ts),400))
    ii,tt=ii.ravel(),tt.ravel()
    for it in range(20):
        rows=np.arange(len(ii))
        A=sp.coo_matrix((np.r_[(phi[tt]*scale[ii,None]).ravel(),np.ones(len(ii))],
             (np.r_[np.repeat(rows,L+1),rows],
              np.r_[(col[ii,None]+stride*np.arange(L+1)).ravel(),np.full(len(ii),dim-1)])),
              shape=(len(ii),dim))
        cones=[clarabel.PSDTriangleConeT(len(nodes)) for _ in range(L+1)]
        cones.append(clarabel.NonnegativeConeT(len(ii)))
        s=clarabel.DefaultSolver(sp.csc_matrix((dim,dim)),q,sp.vstack((X,A),format='csc'),
               np.r_[np.zeros(dim-1),rhs[ii,tt]],cones,settings).solve()
        if str(s.status) not in ('Solved','AlmostSolved'): raise ArithmeticError(str(s.status))
        x=np.array(s.x)
        kernel=x[:-1].reshape(L+1,stride)
        gap=rhs-scale[:,None]*(kernel[:,col].T@phi.T)
        ti=gap.argmin(axis=1)
        bad=indices[gap[indices,ti]<x[-1]-2e-7]
        if not len(bad): break
        ii,tt=np.r_[ii,bad],np.r_[tt,ti[bad]]
    unit=10**12
    # Round unscaled G rationally, shift diagonal only. Check definiteness,
    # then reduce k and prove every remaining angle with exact polynomials.
    blocks=[]
    for l in range(L+1):
        a=[[F(0)]*n for _ in range(n)]
        for m,(i,j) in enumerate(pairs):
            a[i][j]=a[j][i]=F(round(kernel[l,m]*sqrt(float(h[i]*h[j]))*unit),unit)
        for i in nodes: a[i][i]+=h[i]/10**7
        if not positive_definite([[a[i][j] for i in nodes] for j in nodes]):
            raise ArithmeticError("Gram matrix")
        blocks.append(a)
    for slack in [3,10,30,100,300]:
        k=F(floor(min(gap.min(),x[-1])*10**6)-slack,10**6)
        try:
            leaves=sum(angular_proof(r[i],r[j],h[i],h[j],[a[i][j] for a in blocks],k,full)
                       for i,j in active)
            break
        except ArithmeticError: pass
    else: raise ArithmeticError('no rational angle cover')
    return dict(profile=mode,L=L,solver_status=str(s.status),sampled=float(x[-1]),k=str(k),
                lower=float(k),psd_blocks=L+1,nonzero_radii=len(nodes),angle_cells=leaves,
                rows=len(ii),iterations=it+1,full=full,trial=shell_upper(r,h,full))

def run():
    rows=[]
    for mode in ('power','blend','cutoff'):
        for L in (2,3,4,6):
            row=solve(mode,L)
            print(mode,L,row['solver_status'],row['sampled'],row['k'],flush=True)
            rows.append(row)
    return dict(clarabel=clarabel.__version__,radii='(201/200)^(20i), 0<=i<=8',
                f=dict(power='r^(89/20)',blend='(r^4+r^5)/2',cutoff='(r-1)_+^2'),
                scope='lower bounds only for these nine shells. Exact rational PSD + Bernstein after numerical search.',
                results=rows)
if __name__=='__main__': run()
