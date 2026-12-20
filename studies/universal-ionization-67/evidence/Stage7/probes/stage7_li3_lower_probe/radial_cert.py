"""Continuous one-body form reduction to finite arithmetic.
Here p is the normalized radial orbital, including the radial Jacobian.
D_b(r,s) = angular mean of d/(1+b*d). At r>0 an upper bound on A is

 min( sqrt(r^2+M2)/(1+b*sqrt(r^2+M2)),
      r/(1+br) + M2/(3r(1+br)^3) + b^2 M4/(5r(1+br)^4) ).

First use Jensen. For the second use the cubic Taylor majorant of
d/(1+bd) at r. The coefficients of d,d^3 are positive, so substitute
mean d <= r+s²/(3r), mean d³ <= r³+2rs²+s⁴/(5r). For s>r their
respective excesses are (s-r)^3/(3rs) and (s-r)^5/(5rs).
|D_b''(r,s)| <= 2/max(r,s) by angular averaging the Hessian bound 2/d.
Use midpoint plus h²/(12 left) to bound the integral mean of A.
For K=p(r)p(s)(t-D_b), use p-weighted means as cell centers, bounding
the error by the second derivative and variance <= h²/4. The resulting
additive operator error is <= twice the largest h²/(4 left) on core
cells. Use an L² tail bound for p past r=6. Nonradial harmonics have
|D_l| <= min(r,s)/3 for l>=1: integrate by parts in cos(angle),
using |P_l'|<=l(l+1)/2 and the monotonicity of the distance. Compare
with the l=1 coefficient for d itself. Therefore the nonradial norm
is at most <r>_p/3 by Cauchy.

Trial dual u,v are cell constants divided by sqrt(h), and b*f past R.
A free dual scalar mu minorizes -2|<g,u+v>|² by 2 Re mu*<g,u+v>-|mu|²/2.
lambda multiplies the exact zero <g,f>. Omit both scalars off the radial
sector. f=L+w, L linear between nodes. w vanishes at both ends of each
cell. With W=3/r+2b-Delta (subtract 1/right² off the radial sector),
pay tau ||u+v+lambda*g-W L||² for w with tau=1/(4.5/h²-sup W).
This follows by Poincare and completing the square. On the first cell
use int |w|²/r <= h int |w'|² and omit the centrifugal term.
On the tail use A<=5 and Cauchy for the two scalar couplings.
"""
from flint import arb,ctx,fmpz_mat
from pairs import Q
from math import factorial as fac,comb
from functools import cache
import numpy as np
from scipy.linalg import solve_triangular,solve,cholesky

def B(x):return arb(str(x))

ORBITAL=[3399318,75521489,-9857801,23030727,9523730,-1617463]
Z=[Q(2),Q(5,2),Q(3),Q(4),Q(6),Q(9)]
def parameters(bare):
    # bounds on m2, m4, delta from below, and K0 approximation error
    if bare:return Q(4473,10000),Q(742,1000),Q(431,2000),Q(9,1000)
    return Q(448,1000),Q(622,1000),Q(215,1000),Q(8,1000)

t=Q(4,11);b=Q(1,5)
# True E is in [-7.279914,-7.279913]. Delta is a conservative replacement
# for E-z only in the direct mass term, retain the true value in the R term.

def grid(fine=1):
    nodes=[Q(0),Q(1,4096)]
    for stop,stride,step in [(Q(1,8),10,Q(1,80)),(Q(1),24,Q(1,44)),
                             (Q(6),40,Q(1,35)),(Q(12),20,Q(1,14)),(Q(20),20,Q(1,7))]:
        while nodes[-1]<stop:
            nodes.append(min(stop,nodes[-1]*(1+Q(1,stride*fine)),nodes[-1]+step/fine))
    return nodes

@cache
def expint(a,l,k):
    # integral of r^k exp(-ar) from l to infinity
    return (-B(a*l)).exp()*B(sum(Q(fac(k),fac(i))*(a*l)**i/a**(k+1) for i in range(k+1)))

def moment(a,l,r,k):
    return expint(a,l,k)-expint(a,r,k)

def dist(r,s):
    # mean over angle using d as the integration variable
    x=r+s;y=abs(r-s);c=B(b)
    return (c*c*(x*x-y*y)/2-c*(x-y)+((1+c*x)/(1+c*y)).log())/(2*c**3*r*s)

def form(radial=True,fine=1,bare=False):
    M2,M4,Delta,err=parameters(bare)
    ctx.prec=192
    xs=grid(fine)
    n=len(xs)-1
    d=3*n+2*int(radial)
    m={}
    def add(i,j,v):
        if i<0 or j<0:return
        key=(i,j) if i<=j else (j,i)
        m[key]=m.get(key,arb(0))+v
    norm2=sum(c*d*Q(2)/(a+z)**3 for a,c in zip(Z,ORBITAL) for z,d in zip(Z,ORBITAL))
    pn=B(norm2).sqrt()
    r1=sum(c*d*Q(6)/(a+z)**4 for a,c in zip(Z,ORBITAL) for z,d in zip(Z,ORBITAL))/norm2
    assert r1<Q(3,5)
    # p positive since the negative coefficients are dominated termwise.
    assert ORBITAL[1]+ORBITAL[2]>0 and ORBITAL[4]+ORBITAL[5]>0
    tail2=sum(c*d*expint(a+z,Q(6),2) for a,c in zip(Z,ORBITAL)
              for z,d in zip(Z,ORBITAL))/B(norm2)
    kern_error=2*max((r-l)**2/(4*l) for l,r in zip(xs[1:],xs[2:]) if r<=6)
    kern_error=max(kern_error,xs[1]*2)
    # The first cell uses Lipschitz instead of a second derivative.
    kextra=B(kern_error)+(5-B(t))*2*tail2.sqrt()
    if radial:
        k=err+Q(1,1000)
        assert kextra<B(k-err), kextra
    else:
        k=err+Q(1,5)
    lam,mu=3*n,3*n+1
    if radial:
        add(lam,lam,-B('1e-35'))
        add(mu,mu,-B('1/2')-B('1e-35'))
    # Tail W, two b*f dual fields. lambda+2b*mu by Cauchy.
    tail=Delta-Q(3,20)-b*b*k
    assert tail>0 and 2*108*expint(Q(6),Q(20),2)<B(tail)*B('1e-35')
    g0=arb(108).sqrt()
    kernel=[]
    for i,(l,r) in enumerate(zip(xs,xs[1:])):
        h=r-l; x=(l+r)/2
        u=n+i;v=2*n+i
        root=B(h).sqrt()
        c=2*b-Delta
        if not radial and l>0:c-=1/r**2
        sup=3/l+c if l else c+3*h*9/h**2
        assert 9>2*h*h*sup
        tau=B(2*h*h/(9-2*h*h*sup))
        def mass(j):
            if j==-1:return (B(r)/B(l)).log()
            if j==-2:return B(1/l-1/r)
            return B((r**(j+1)-l**(j+1))/(j+1))
        def G(j):return g0*moment(Q(3),l,r,j+1)
        # symmetric entries of the polarized form, off-diagonals enter twice
        add(u,u,-tau);add(v,v,-tau-B(k));add(u,v,-tau)
        if radial:
            add(lam,lam,-tau*108*moment(Q(6),l,r,2))
            for j in (u,v):
                add(mu,j,G(0)/root)
                add(lam,j,-tau*G(0)/root)
        for ii,a in [(i-1,[r/h,-1/h]),(i,[-l/h,1/h])]:
            if ii<0: continue
            for z,f in enumerate(a):
                if not f:continue
                U=B(f)*(mass(z)+tau*(B(c)*mass(z)+3*mass(z-1)))
                for col in (u,v):add(ii,col,U/root)
                if radial:add(ii,lam,B(f)*(G(z)+tau*(B(c)*G(z)+3*G(z-1))))
            for jj,y in [(i-1,[r/h,-1/h]),(i,[-l/h,1/h])]:
                if jj<ii:continue
                add(ii,jj,B(a[1]*y[1]*h/2))
                for z,w in enumerate((a[0]*y[0],a[1]*y[0]+a[0]*y[1],a[1]*y[1])):
                    if not w:continue
                    integral=B(c)*mass(z)+3*mass(z-1)
                    sq=B(c*c)*mass(z)+B(6*c)*mass(z-1)+9*mass(z-2)
                    add(ii,jj,-B(w)*(integral+tau*sq))
        sr=B(x*x+M2).sqrt()
        mean=min(sr/(1+B(b)*sr),B(x/(1+b*x)+M2/(3*x*(1+b*x)**3)+b*b*M4/(5*x*(1+b*x)**4)))
        mean+=B(h*h/(12*l)) if l else B(h)
        for j in (u,v):add(j,j,-mean)
        if radial and r<=6:
            p1,p2=[sum(d*moment(a,l,r,j) for d,a in zip(ORBITAL,Z))/pn for j in (1,2)]
            center=p2/p1
            assert p1>0 and B(l)<center<B(r), (i,float(l),float(r),p1,center)
            kernel.append((v,center,p1/root))
    if radial:
        for i,(v,x,a) in enumerate(kernel):
            for w,y,c in kernel[:i+1]:
                # Replacing squared projection by 0.9967237 costs < 1e-6.
                add(v,w,-B('0.9967237')*(B(t)-dist(x,y))*a*c)
    return n,d,m,kextra

def propose(n,d,m):
    W=np.zeros((d,d))
    for (i,j),x in m.items():W[i,j]=W[j,i]=float(x)
    X=solve(-W[n:,n:],W[n:,:n],assume_a='sym')
    F=W[:n,:n]+W[:n,n:]@X
    low=np.linalg.eigvalsh((F+F.T)/2)
    print('pivotal spectrum',n,low[:4],flush=True)
    if low[0]<=0:return
    P=solve_triangular(cholesky((F+F.T)/2),np.eye(n))
    return np.vstack((P,X@P))


def certify(radial,bare=False):
    n,d,m,kextra=form(radial,bare=bare)
    X=propose(n,d,m)
    if X is None: raise ArithmeticError('proposal failed')
    # X maps arbitrary coordinates into nodal values plus all chosen
    # dual variables. Its upper triangle has nonzero diagonal, so every
    # vector of nodal values is reached. Rounding this map is harmless.
    S=10**12; T=10**16
    Y=np.rint(X*S).astype(np.int64)
    assert np.max(np.abs(X))*S<2**62
    assert not np.any(np.tril(Y[:n],-1)) and np.min(np.diag(Y[:n]))>0
    norm=max(map(int,abs(Y).astype(object).sum(axis=0)))
    U=fmpz_mat(Y.tolist())
    A=fmpz_mat(d,d)
    for (i,j),v in m.items():
        a=int((v*T).mid().floor().unique_fmpz())
        assert abs(v*T-a)<2
        A[i,j]=A[j,i]=a
    # For each entry of U^T (T*M-A) U, absolute error <= 2 norm^2.
    G=U.transpose()*(A*U)
    row_error=2*n*norm**2
    slack=min(2*int(G[i,i])-sum(abs(int(G[i,j])) for j in range(n))
              for i in range(n))-row_error
    assert slack>0
    print('integer Gershgorin',radial,n,slack,'scaled',slack/(S*S*T),flush=True)
    return dict(radial=radial,nodes=n,form_dimension=d,nonzero_slots=len(m),
                map_scale=S,form_scale=T,column_norm=norm,rounding_row_error=row_error,
                integer_margin=slack,margin=Q(slack,S*S*T),compression_error=str(kextra),
                diagonal_min=int(np.min(np.diag(Y[:n]))))

if __name__=='__main__':
    for radial in (False,True):print(certify(radial))
