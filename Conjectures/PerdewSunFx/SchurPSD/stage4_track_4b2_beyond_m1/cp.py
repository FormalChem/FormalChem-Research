"""Full-occupation CP product map and two analytic reductions.

Write dm=rho dx, A_x=Phi(x)Phi(x)^*/rho(x), A=0 in vacuum. The Lean
cpDistanceSq identity gives p_xy=Tr A_x A_y on support. For a Hermitian
HS basis, W T=Tr(T A_x) on L²(dm), W*1=I_N. Equivalently in L²(dx)
the *pair* columns are f_ij=phi_i conj(phi_j), and exchange for kernel K
is sum_ij <f_ij,K f_ij>. In weighted coordinates the columns are
f_ij/sqrt(rho) and the operator is sqrt(rho) K sqrt(rho). A common phase
cancels and orbital rotations mix columns unitarily. This also works
for screens with finite pairings. The single-orbital matrix has neither
this transformation law under local phases nor the required energy.
W*W<=I by |Tr(T A)|²<=Tr(T*T A). Its traceless block gives
  n=sqrt(N/(N-1)) (A-I/N), |n|=1, int n dm=0,
  Cov_mu(n)<=I/(N-1), mu=dm/N.
One common frame acts on every shell. The centered product kernel is
PSD, rank<=N²-1, orthogonal to constants. These extra rank and projector
conditions need not survive replacement by a bare spectral bound.

All analytic ratios below assume the scalar Lane-Emden inequality with
constant C1 as in M3. Normalize d=D(rho)/(C1 I), s=sum D(rho n_i)/(C1 I).
Then x=X/(C1 I)=(d+(N-1)s)/N. The following angular bound works for
any N>=2. For unit e on the real HS traceless sphere of dimension p=N²-1
write m=E_mu |e.n|, b=E_nu |e.n|^(4/3), nu=rho^(4/3) dx/I. Positive
and negative parts of rho e.n have equal mass N m/2. Scalar inequalities
on both parts, added and averaged, give
  s + d E_Coul k(n_x.n_y) <= 2 (N/2)^(2/3) L, L=p E_e m^(2/3) b.
Here k(z)=p E_e |e.v||e.w|, z=v.w, follows by 2D Gaussian integration,
and E_Coul uses the normalized positive Coulomb pair weight. Jensen gives
E_Coul k >= k(s/d). Holder at fixed v yields
 p E_e m^(2/3)|e.v|^(4/3) <= (E_mu k(n.v))^(2/3).
Use k(z)<=2/pi+(1-2/pi)z² by convexity in z² and the covariance cap.
The scalar maximization in scalable() is a numerical evaluation of this
analytic expression. It grows with N. No rank-uniform improvement follows.

N=2 refinement of M3_ANALYSIS §5, with the same scalar, Haar and positive
ball representation inputs. Let tau be the top eigenvalue of Cov_mu(n)
and z=1-(e_top.n)², y=E_nu z, a=(1-tau)^(1/3)/2. The fixed-axis split
before Jensen gives x<=1+a E z^(2/3)-E delta(z). The even binomial
coefficients in H(v) are positive. For terms v^(2j), j>=2, use v^4,
v²=1-z, including v=1 by continuity. Thus
 delta(z)>=kappa z + [1-(11/9) 2^(-1/3)] z(1-z), kappa=1-2^(-1/3).
Since -(z^(2/3))''>=2/9, Jensen also saves (a/9)Var(z). For x>1+e
the older axis bound forces y>0 and a>(e+k y)/y^(2/3), k<kappa.
AM-GM gives a³>=27 e k²/4. So both coefficients exceed h=.029, saving
h y(1-y) for *any* distribution. If c=Tr(Cov_mu Cov_nu)>c0>1/2
(second moments, no subtraction of the nu mean), then
 c<=tau and c<=tau(1-y)+(1-tau)y imply y<1-c0 and
 1-tau < (1-c0-y)/(1-2y).
Cubing forces the degree-seven polynomial in rank_two() to be negative.
The rest is M3 §5: Haar implies s>=3(x-6/7), and the local-ball
quadratic projection gives s+d H(s/d)<=2L with
 H(z)=3/4+(135/256)(z-1/3)_+². Its left side increases in s at fixed
s+d (1-H+zH'>0) and in d at fixed s (H-zH'>=3/4-135/256*8/9).
The exact cube comparison contradicts c<=c0. Only the new scalar
arithmetic is replayed here. No Lean verification of the refinement.
"""
from fractions import Fraction as Q
from math import comb
import numpy as np
from scipy.optimize import brentq
from scipy.spatial.distance import cdist
from gates import PS, TOL

C1 = 1.09181718578619


def rank_two():
    e,k,h,c = Q(794,10000), Q(20629,100000), Q(29,1000), Q(5892,10000)
    x = 1+e
    s = 3*(x-Q(6,7))
    d = 2*x-s
    a0 = (s+d*(Q(3,4)+Q(135,256)*(s/d-Q(1,3))**2))/2
    b0 = c+2*(1-c)/Q(314159,100000)
    # Exact power-to-Bernstein change of basis on [lo,hi].
    def polynomial(y):
        return 8*(1-2*y)*(e+k*y+h*y*(1-y))**3 - (1-c-y)*y**2
    def local(lo,hi):
        y = np.polynomial.Polynomial(np.array([lo,hi-lo],dtype=object))
        coef = polynomial(y).coef
        return min(sum(coef[j]*Q(comb(i,j),comb(7,j)) for j in range(i+1)) for i in range(8))
    spans = [(1-c)*i/64 for i in range(65)]
    margin = min(local(l,r) for l,r in zip(spans,spans[1:]))
    checks = dict(kappa=2*(1-k)**3-1,binomial=2*(9*(1-h)/11)**3-1,
                  variance=27*e*k*k/4-(9*h)**3,bernstein=margin,
                  closure=a0**3-b0**2,coefficient_gain=Q(2163,2000)-x)
    if min(checks.values())<=0:
        raise ArithmeticError(checks)
    return dict(factor_over_C1=str(x),C_approx=float(x)*C1,baseline_factor='2163/2000',
                baseline_approx=2163/2000*C1,minus_PS_approx=float(x)*C1-PS,
                e=str(e),k=str(k),h=str(h),c0=str(c),degree=7,subintervals=64,
                strict_margins={key:str(value) for key,value in checks.items()})


def scalable(N):
    def angular(z):
        return 2/np.pi*(np.sqrt(1-z*z)+z*np.arcsin(z))
    def derivative(z):
        return (N-1)*angular(z)-1-(1+(N-1)*z)*2/np.pi*np.arcsin(z)
    # derivative numerator strictly decreasing by convexity of k.
    z = brentq(derivative,0.,1.) if derivative(0.)>0 else 0.
    c = 1/(N-1)
    R = 2*(N/2*(2/np.pi+(1-2/np.pi)*c))**(2/3)
    ratio = R*(1+(N-1)*z)/(N*(z+angular(z)))
    return dict(N=N,covariance_cap=c,z=z,ratio_over_C1=ratio,C_approx=ratio*C1,
                minus_PS=ratio*C1-PS)


def sample(N,profile):
    # Exact cell-constant orbitals on disjoint equal balls of radius .45.
    # Self K=3/(5R); all off-diagonal averages follow by Newton.
    r = .45
    coords = np.indices((4,4,4)).reshape(3,-1).T
    rng = np.random.default_rng(819+N)
    n = len(coords)
    if profile=='chirped_gaussian':
        w = rng.normal(size=(n,N))+1j*rng.normal(size=(n,N))
        w *= np.exp(-np.sum((coords-1.5)**2,axis=1)[:,None]/4)
    else:
        w = np.exp(2j*np.pi*np.outer(np.arange(n),np.arange(N))/n)
    U = np.linalg.qr(w)[0]
    m = np.sum(abs(U)**2,axis=1)
    I = m@np.cbrt(m/(4*np.pi*r**3/3))
    f = (U[:,:,None]*U[:,None,:].conj()).reshape(n,-1)
    P = U@U.conj().T
    q = abs(P)**2
    e = np.exp(1j*(.731+np.arange(n)**2*4.19))
    V = e[:,None]*U
    alt = (V[:,:,None]*V[:,None,:].conj()).reshape(n,-1)
    S = cdist(coords,coords)
    K = .5/(S+np.eye(n))
    np.fill_diagonal(K,3/(5*r))
    F = np.exp(-.25*S*S)*.075
    rows = {}
    frame = f/np.sqrt(m[:,None])
    root = np.sqrt(m)
    proj = np.eye(n)-np.outer(root,root)/N
    centered = proj@frame
    covariance = np.linalg.eigvalsh(centered.conj().T@centered)/(N-1)
    for label,H in [('bare',K),('screened',K+F)]:
        B = root[:,None]*root*H
        D = m@H@m
        value = np.sum(H*q)
        product = np.vdot(f,H@f).real
        weighted = np.vdot(frame,B@frame).real
        residual = np.vdot(centered,B@centered).real
        gauge = float(abs(product-np.vdot(alt,H@alt).real))
        # The trace of the centered Gram is N-1, each eigenvalue <=1.
        ev = np.linalg.eigvalsh(proj@B@proj)
        ray = D/N+(N-1)*ev[-1]
        ky = D/N+sum(ev[-(N-1):])
        err = float(max(abs(value-product),abs(value-weighted),abs(value-D/N-residual),gauge))
        if (err>TOL or covariance[-1]>1/(N-1)+TOL or value>ky+TOL
                or ky>ray+TOL or abs(np.sum(covariance)-1)>TOL):
            raise ArithmeticError('product map')
        rows[label] = dict(exchange_over_I=value/I, centered_rayleigh=ray/I, centered_Ky_Fan=ky/I,
                  mapping_max_error=err, phase_error=gauge,
                  single_orbital_trace_change=float(abs(np.vdot(U,H@U)-np.vdot(V,H@V))))
    return dict(N=N,profile=profile,cell_count=n,frame_rank=int(np.linalg.matrix_rank(centered,tol=1.e-10)),
                covariance_top=covariance[-1],operators=rows)


def run():
    return dict(scope='projection_only', C1_reference=C1, uniform_rank_two=rank_two(),
                dimension_dependent=[scalable(N) for N in (2,3,4,8,16,64)],
                maps=[sample(N,p) for N in (2,3,4) for p in ('chirped_gaussian','Fourier')])
