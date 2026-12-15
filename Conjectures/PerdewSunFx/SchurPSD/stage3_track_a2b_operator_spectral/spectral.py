"""Numerical contact optimization. All vectors include square-root quadrature.

B = g K g / 2, g = a sqrt(dx), h = a^2 sqrt(dx), v = g mu.
For invariant rho, average v over its symmetries by convexity. In particular
the averaged rank-two price update acts only in the trivial representation.
For non-invariant prices the diagonal compression still vanishes on every
nontrivial sector, although the sectors can couple to the invariant one.
Minimize
max(0, lambda_max(B-sym(g v^T))) + h^T v/I, v >= 0.

(1) If c0 Id + a F_scr a >= 0 as a quadratic form, then
    c0 + max(0,lambda_max(B+a F_scr a-sym(g v^T))) >=
         max(0,lambda_max(B-sym(g v^T))).
This includes arbitrary positive sums of M2 and the contact-corrected
Yukawa/Hermite blocks. F_scr=0 attains the lower envelope. It is essential
that the hypothesis holds on test functions, not just on a single exchange
hole. The argument also works after replacing B by B-a W a for any
fixed signed pair remainder W, since its price int W_+ rho rho/I stays
unchanged. This is not a comparison between different residuals. Also,
operator positive parts do not preserve pointwise kernel order.

(2) Let t = top of B on g^perp, u a unit maximizing vector. At any v
and N >= 1 the objective is at least D/(NI) + (1-1/N)t by testing against
X = h h^T/(NI) + (1-1/N) u u^T. Here D=h^T B h, tr X=1 and Xg=h/I.
More generally use any q<=h, M=g^T q>0, R=q^T q/(IM)<=1 and
X=q q^T/(IM)+(1-R)u u^T. This gives a lower estimate for *all* prices.
The signed q here is a vector, not a pointwise admissible exchange kernel.

(3) For c>=t, maximize q^T(B-c)q/M subject to q<=h. This perspective is
concave since (B-c) is nonpositive on g^perp. Its gradient v is a feasible
signed price: c Id-B+sym(g v^T) kills q and is PSD on g^perp. At a maximum,
v>=0 with v^T(h-q)=0. When c=t and R<=1, or R=1, the two estimates agree.
Numerically clip v, recompute the top eigenvalue, and scale q down if R>1
for the dual estimate. All eigenvalues and gaps pertain to the grid only.
On unbounded supports a need not belong to L^2, nor a*mu for arbitrary mu.
Use form domains/truncations there. Compact bounded examples suffice here.
"""
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.special import roots_legendre, lpmv, gammaln

ROOT = Path(__file__).resolve().parent
sys.path.insert(1, str(ROOT.parent / 'stage3_track_a2_nonlocal_palsson'))
from densities import lane_rho
from variation import PS, C1, ps_interval

def dot(x, y):
    return np.sum(x*y)


def top(op, start, proj=None, tol=1.e-11):
    """Largest algebraic Ritz value with a fresh residual and optional projection."""
    g = None if proj is None else proj/np.sqrt(dot(proj, proj))
    def project(x):
        return x if g is None else x - g*dot(x, g)
    def mv(x):
        return project(op(project(x)))
    n = start.size
    mat = LinearOperator((n, n), matvec=mv, dtype=float)
    # Include non-invariant components even when the supplied start is symmetric.
    seed = start + .08*np.linalg.norm(start)/np.sqrt(n)*np.random.default_rng(9917).normal(size=n)
    _, vec = eigsh(mat, k=1, which='LA', tol=tol, ncv=12, v0=seed)
    u = project(vec[:, 0])
    u /= np.sqrt(dot(u, u))
    bu = mv(u)
    value = dot(u, bu)
    return value, np.sqrt(dot(bu-value*u, bu-value*u))


def minimize_price(B, g, h, floor, preset=None):
    """B is the invariant block. floor includes all other sectors and P B P."""
    I, N = dot(h,h), dot(g,h)
    D = dot(h,B(h))
    def at(c):
        def obj(q):
            M = dot(g,q)
            if M <= 0:
                # A scale-aware finite rejection lets the line search backtrack
                # without losing all significant digits in its interpolation.
                return 10*(1+abs(D)+c*I) - M, -g
            b = (B(q)-c*q)/M
            f = dot(q, b)
            return -f, g*(f/M)-2*b
        q = h
        f, grad = obj(q)
        nit, flag = 0, 0
        if grad.max() > 1.e-13:
            r = minimize(obj, h, jac=True, method='L-BFGS-B',
                         bounds=np.stack((np.full_like(h,-np.inf),h),axis=1),
                         options={'ftol':1.e-15, 'gtol':2.e-12, 'maxiter':250,
                                  'maxls':40, 'maxcor':10})
            q, grad, nit, flag = r.x, r.jac, r.nit, r.status
        if dot(g,q)<=0:
            raise ArithmeticError('Nonpositive mass at the end of price optimization')
        R = dot(q,q)/(I*dot(g,q))
        return q, np.maximum(0.,-grad), R, nit, flag
    c = floor if preset is None else preset
    q,v,R,nit,flag = at(c)
    if R>1+1.e-8 and preset is None:
        lo, hi = c, top(B, h)[0]
        for _ in range(32):
            c = (lo+hi)/2
            q,v,R,nit,flag = at(c)
            if R>1:
                lo = c
            else:
                hi = c
    def H(x):
        return B(x)-.5*(g*dot(v,x)+v*dot(g,x))
    largest, residual = top(H,h)
    active = max(largest,floor)
    upper = active + dot(h,v)/I
    if R>1:
        q = q/R
    lower = floor+dot(q,B(q)-floor*q)/(dot(g,q)*I)
    initial = D/(N*I)+(1-1/N)*floor
    return dict(N=N,I=I,D=D,projected=floor,simple_lower=initial,
                trial_c=c,active_c=active,price=dot(h,v)/I,trace_before_scaling=R,
                invariant_H=largest,invariant_H_residual=residual,
                status=flag,iterations=nit,lower=max(initial,lower),upper=upper,
                minus_PS=upper-PS,gap=upper-max(lower,initial))


def fields(rho, vol, N):
    raw = np.sum(rho*vol)
    a = np.cbrt(rho*N/raw)
    g = (a*np.sqrt(vol)).ravel()
    return g, g*a.ravel(), raw


class Polar:
    """Full multicenter a(r,z/r), using normalized spherical harmonics only for K.

    The m Fourier coefficient of K is the sum over ell>=m of
    P_l^m(x) P_l^m(y) (l-m)!/(l+m)! r_<^l / r_>^(l+1).
    Use a midpoint correction for the jump -(2ell+1)/r^2 at r'=r.
    The infinite m>=1 tail is dominated entrywise by m=1: expand both
    factors of (1-t exp(i phi))^-1/2 (1-t exp(-i phi))^-1/2 with 0<=t<1.
    Their positive coefficients binom(2n,n)/4^n decrease with n. The same
    argument applies under a positive diagonal rescaling.
    """
    def __init__(self, nr, nang, L, radius, reflect=True):
        x,w = roots_legendre(nang)
        if reflect:
            x,w = (x+1)/2,w/2
        self.x = x
        self.dr = radius/nr
        self.r = r = self.dr*(np.arange(nr)+.5)
        self.vol = (4*np.pi*r[:,None]**2*self.dr)*(w/np.sum(w))
        self.z = r[:,None]*x
        self.s = r[:,None]*np.sqrt(1-x*x)
        self.L = L
        self.reflect = reflect
        self.hi = np.maximum(r[:,None], r)
        self.ratio = np.minimum(r[:,None], r)/self.hi

    def coulomb(self, m, parity=0):
        ell = np.arange(m+parity,self.L+1,2) if self.reflect else np.arange(m,self.L+1)
        norm = np.exp(.5*(gammaln(ell-m+1)-gammaln(ell+m+1)))
        p = np.ascontiguousarray(lpmv(m,ell[:,None],self.x)*norm[:,None])
        table = self.ratio[None,:,:]**ell[:,None,None]/self.hi
        idx = np.arange(len(self.r))
        table[:,idx,idx] -= (2*ell[:,None]+1)*self.dr/(12*self.r**2)
        def apply(f):
            coeff = p @ f.reshape(self.vol.shape).T
            pot = (table @ coeff[:,:,None])[:,:,0]
            return (pot.T @ p).ravel()
        return apply


def weighted(K,g):
    return lambda v: .5*g*K(g*v)


def run_axis(d,grid,detail=True,profile=None,hybrid=False,eps=.016):
    """profile = (mass share of second, second radius, warp1, warp2)."""
    symmetric = profile is None
    frac,R,b1,b2 = (.5,1.,0.,0.) if symmetric else profile
    A = Polar(*grid,d/2+max(R,1.),reflect=symmetric)
    def atom(z,radius,b):
        s = np.minimum(1., np.hypot(A.s,A.z-z)/radius)
        p = lane_rho(s)*np.exp(b*s*s)
        return p/np.sum(A.vol*p)
    rho = 2*((1-frac)*atom(-d/2,1.,b1)+frac*atom(d/2,R,b2)) if not symmetric else (
        lane_rho(np.minimum(1., np.hypot(A.s,A.z-d/2)))+
        lane_rho(np.minimum(1., np.hypot(A.s,A.z+d/2))))
    g,h,raw = fields(rho,A.vol,2)
    K0 = A.coulomb(0)
    B = weighted(K0,g)
    vals = {}
    errs = {}
    def record(key, op, proj=None):
        vals[key],errs[key] = top(op,h,proj)
        return vals[key]
    if detail:
        record('m0',B)
    t = record('m0_projected',B,g)
    if symmetric:
        K1 = A.coulomb(0,1)
        t = max(t,record('m0_odd',weighted(K1,g)))
    for m in range(1,4 if detail else 2):
        t = max(t,record(f'm{m}',weighted(A.coulomb(m),g)))
        if detail and symmetric:
            t = max(t,record(f'm{m}_odd',weighted(A.coulomb(m,1),g)))
    row = dict(d=d,grid=grid,profile=profile,raw_mass=raw,spectrum=vals,
               max_spectral_residual=max(errs.values()),**minimize_price(B,g,h,t))
    if hybrid and not symmetric:
        raise ValueError('The two-cell reduction needs reflection symmetry')
    if hybrid:
        from hybrid import two_cells
        row['hybrid'] = two_cells(A,K0,K1,g,h,eps)
    return row
