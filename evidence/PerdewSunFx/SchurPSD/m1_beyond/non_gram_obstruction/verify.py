"""Rational verification of a smooth, genuinely non-positive-marked-Gram full-spectrum witness.

Master forms. Here sums over theta mean label integrals, including the endpoint atom.
  dmu=4 pi u^2 p_theta(u) du dlabel,  dnu=k^2 dk/(2 pi^2),
  E=sum theta^3 int (1/u) dmu_theta,
  A=sum theta^3 (1+theta) phat_theta(0),
  M(r)=sum [p_theta(r)+theta^4 p_theta(r/theta)].
The scaled dual slice in push_mellin_mod_to_limit.py has terms
  theta^3 + 2 theta^3 u F_reg - alpha theta^3(1+theta)u - h(u) - theta^6 h(theta u),
  h(u)=u g(u). Dividing by u and integrating against dmu gives E and A;
  the second g term changes variables r=theta u and theta^7 becomes theta^4.
Let z=Fourier inverse(psi), z_theta(r)=theta^3 z(theta r), and ztilde(r)=conj(z(-r)).
The u-space form on smooth test functions (extended by continuity) is
  H=|v|^2+2 sum theta^2 Re int p_theta(|x|)
     [(ztilde*z_theta)(x)+conj(v)(z(x)+z_theta(x))] d^3x.
Thus in k-space
  H=|v|^2 + 2 Re[conj(v)<B,psi>] + <psi,K psi>,
  (K psi)(k)=sum [theta^2 phat_theta(k) psi(k/theta) +
                     theta^5 phat_theta(theta k) psi(theta k)], B=K1.
The second coefficient follows from the 3D dilation Jacobian theta^3; at theta=1
this gives 2 phat_1, as in the reference verifier. In log-frequency coordinates
U psi(x)=exp(3x/2) psi(exp x)/sqrt(2 pi^2) the forward shift has coefficient
theta^(7/2) phat_theta(exp x). With the contact coefficient 1, H>=0 is K>=BB*.
For phat integrable the contact completion above uses 2 sum theta^2 p_theta(0).
The factor 1/2 in the physical Coulomb form D is the unordered-pair factor:
the ordered half of the symmetric label integral automatically gives D (a discrete
equal-label summand would carry half weight). These formulas also reproduce the
contact/profile tensor entries in push_mellin_mod_to_limit.py before multiplication by u.

Use dnu=k^2 dk/(2 pi^2), G_t=(4 pi t)^(-3/2) exp(-r^2/(4t)), and the convention
F[f](q)=integral exp(-iq.x) f(x) dx. Read the compact defining data in witness.json.

Let a_i be the interpolated rational radial step profile, V_i its shell volume, S=sum a_i^3 V_i,
I=sum a_i^4 V_i, normalized marks b_i=a_i/S^(1/3) and m_i=b_i^3 V_i. Set J=I/S^(4/3).
Let L be lognormal with log L of variance v and mean -v/2 (thus E[L]=1).
At label b=b_i L place the physical source L^3 f_i(L x), where f_i=G_t*(b_i^3 1_shell_i),
and integrate against the label probability. Different labels in the ordered pair
integral are drawn independently. Write h_i(b) for the lognormal probability density
of b_i L, and c=(1-slack)/J. For ordered b>d use p=c (b/d^3) times the convolution
of the two physical sources evaluated at u/b. Changing d=b theta adds the Jacobian b.

At every 0<theta<1 the resulting density is smooth in theta and Cartesian u.
Its exact Fourier transform on ALL k (no remaining numerical integrations) is
  phat_theta(k)=c theta^-3 sum_ij R_ij(theta) fhat_i(b_i k) fhat_j(b_j k/theta),
  R_ij(theta)=sqrt(b_i b_j) theta^(-3/2)/(2 sqrt(pi v))
      * exp[-v/4-log(theta b_i/b_j)^2/(4v)].
Indeed R_ij=int b^2 h_i(b)h_j(theta b) db by a one-dimensional Gaussian integral.
Here fhat_i(q)=b_i^3 exp(-t q^2) [V(R_i,q)-V(R_(i-1),q)],
  V(R,q)=4 pi (sin(qR)-qR cos(qR))/q^3, V(R,0)=4 pi R^3/3.
In space each ordered density is nonnegative, and the radial inverse transform
of each displayed product is the convolution of two rescaled heat-smoothed shells.
The lognormal label distributions are atomless, so there is no diagonal atom
from this sector. No splitting or lower cutoff on theta is used.

At theta=1 add W(h_sigma + 4 h_sigma*sphere_1 + eta_P P), where h_sigma is N(0,sigma^2 I),
sphere_1 is the surface probability on the unit sphere and P=1/[pi^2(1+r^2)^2].
Its transform is W[exp(-sigma^2 k^2/2)(1+4 sinc(k))+eta_P exp(-k)].
All radial spatial densities extend smoothly to Cartesian R^3. The Poisson term has
integral 1, maximum pi^-2 and inverse-radius integral 2/pi. The displayed transform
follows by the radial Fourier formula (or the 3D Poisson kernel).
For k<=pi the sinc is nonnegative; on [pi,41/10] use sin k>=-(k-pi);
above 41/10 use sin k>=-1. This gives strict homogeneous positivity everywhere.

For the homogeneous form the marked sector is
c integral |sum_i E[(b_i L)^-1 fhat_i(q/L) psi(|q|/(b_i L))]|^2 d^3q/(2pi)^3.
The diagonal adds 2 integral phat_added(k)|psi(k)|^2 dnu. On profiles supported
at k<=K this gives a lower bound 2 W eta_P exp(-K)||psi||^2. All label integrals
converge by the finite moments of the lognormal scale. In particular,
int theta^(7/2) phat_theta(0) dtheta<=A/2 bounds the homogeneous operator's norm.
For v0 add the constant to psi in the squares and the remainder (1-d)|v0|^2,
d=2 int theta^2 p_theta(0)<=M(0). Use bounded frequency cutoffs and Fourier
inversion; absolute transform integrals have finite label averages since the
profiles are heat-smoothed, b_i have a positive minimum, and lognormals have
finite inverse moments. Character modulation conjugates the homogeneous operator,
and the contact estimate uses the phase-weighted square and d<=M(0).
The marked sector has A=c J (total mass is one and E[L]=1) and M(r)<=c J:
sum_i E[L^3 f_i(Lx)/(b_i L)^3]=E[(G_t*1_ball)(Lx)]<=1.
Its Coulomb energy is c D(sum_i E[L^3 f_i(Lx)]). Newton's angular average is
1/max(r,s); dilation of two independent radii changes it by a factor between
min(L,L') and max(L,L'). Their expectations lie in [1-sqrt(v),1+sqrt(v)]
since Var(L)=exp(v)-1<=2v and E|L-L'|<=sqrt(2 Var(L)). Thus heat smoothing
and label smoothing both have explicit costs.

Obstruction to positive marked density Gram decompositions: the diagonal label slice
of any such mixture is a positive mixture of rescaled autocorrelations of nonnegative
densities, including same-label sums. For the graph with edges at distances in
[1-h,1+h], a five-clique is impossible. Its squared distance matrix deviates from
11^T-I by a symmetric matrix of row sums in absolute value <=4(2h+h^2)<1.
On the sum-zero subspace the distance matrix would be strictly negative, whereas
affine dependence in R^3 gives a nonzero sum-zero vector v with v^T D v=0.
On any finite graph without a five-clique and any probability weights, the ordered edge
weight is <=3/4: combine a pair of nonadjacent weighted vertices at the endpoint
with larger weighted neighbor sum until the support is a clique; there the weight
is 1-sum w_i^2<=3/4. Sampling iid from a probability density and taking expectations
for n vertices then n->infinity gives the same inequality for any autocorrelation.
Scaling the positions preserves the clique argument. Only the added sector contributes
to the theta=1 atom; its total mass is W(5+eta_P).
The displaced Gaussian part is in the stated band whenever its displacement error
has norm <=h. Markov's inequality bounds escape by 3 sigma^2/h^2. Thus the band's
mass for our diagonal slice exceeds 3/4 of its total mass, strictly separating it
from every positive marked Gram mixture. This concerns the pair measure, not the RDM.
"""
from fractions import Fraction as F
import json
from pathlib import Path


def check(x,msg):
    if not x: raise ValueError(msg)


def pi_range():
    def atan(q):
        p=sum((F((-1)**n,(2*n+1)*q**(2*n+1)) for n in range(32)),F(0))
        return p,p+F(1,65*q**65)
    a,b=atan(5);c,d=atan(239)
    return 16*a-4*d,16*b-4*c


def decimal(x,n=15,upper=False):
    k=10**n
    a=-((-x*k)//1) if upper else (x*k)//1
    return f"{a//k}.{a%k:0{n}d}"


def cube_bound(x,upper=False):
    lo,hi=0,2*10**18
    check(0<x and x*10**54<hi**3,'cube interval')
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3<=x*10**54: lo=mid
        else: hi=mid
    return F(hi if upper else lo,10**18)


def verify(data):
    marks=data['base_marks']; den=data['mark_denominator']; n=len(marks);ref=data['refinement']
    # Linearly interpolate coarse cell centres, reflect at 0 and join zero at the outer boundary.
    numer=[]
    for j in range(n*ref):
        raw=2*j+1-ref; l,b=divmod(raw,2*ref)
        y=marks[min(n-1,max(l,0))]
        z=marks[min(n-1,l+1)] if l+1<n else -marks[-1]
        # The central plateau is split into strictly distinct rational labels below.
        numer.append((2*ref-b)*y+b*z)
    den*=2*ref
    a_min=F(numer[-1],den)
    sd=F(data['log_scale_sd']);eps=F(data['slack'])
    check(min(numer)>0 and all(a>=b for a,b in zip(numer,numer[1:]))
          and 0<sd**2<F(1,2) and 0<eps<1,'labels')
    # Integer sums for shell moments: h radial mesh, density=(z/den)^3.
    # S=4pi h^3 s/(3den^3); I=4pi h^3 i/(3den^4); ||rho||_2^2=4pi h^3 m/(3den^6)
    # D=16pi^2 h^5 d/(30den^6) for D=1/2 int rho(x)rho(y)/|x-y|.
    s=i=m=d=0
    for j,z in enumerate(numer):
        l=j;u=j+1;vol=u**3-l**3; q=z**3
        d+=q*(5*(s-q*l**3)*(u**2-l**2)+2*q*(u**5-l**5))
        s+=q*vol;i+=q*z*vol;m+=q*q*vol
    h=F(data['outer_radius'])/len(numer)
    sp=4*h**3*s/(3*den**3);ip=4*h**3*i/(3*den**4)
    mp=4*h**3*m/(3*den**6);dp=16*h**5*d/(30*den**6)
    pl,ph=pi_range(); t=F(data['heat_time'])
    check(t>0 and dp>4*t*mp and 0<pl<ph,'Coulomb')
    # Perturbation of D after heat <=4 pi t ||rho||_2^2. Cube before division to avoid radicals.
    scale=(1-eps)
    low=(1-sd)*cube_bound(scale**3*pl*(dp-4*t*mp)**3/(sp**2*ip**3))
    hi=(1+sd)*cube_bound(scale**3*ph*dp**3/(sp**2*ip**3),True)
    w=F(data['shell_weight']); sig=F(data['sigma']); band=F(data['band_halfwidth']); eta=F(data['poisson_fraction'])
    check(0<w and F(data['shell_radius'])==1 and 0<sig<band<1 and eta>0,'new slice')
    # h_sigma <= sigma^-3 and Coulomb potential of a shifted Gaussian <= sqrt(2/pi)/sigma.
    M=1-eps+2*w*(5/sig**3+eta)
    A=1-eps+2*w*(5+eta)
    hi+=w*(5/sig+eta)
    check(A<1 and M<1,'marginals')
    frac=4*w*(1-3*sig**2/band**2)/(w*(5+eta))
    check(4*(2*band+band**2)<1 and frac>F(3,4),'non-Gram')
    cut=F(41,10)
    check(cut>4 and 1-4*(cut-pl)/cut>0,'sinc sign')
    # Outgoing F_i(b_i k) and incoming F_j(b_j k) each give exp(-t b_min^2 k^2).
    # Both directed off-diagonal row sums, in log k, are <= A_Gram exp(-beta k^2).
    # A_Gram<=1; theta^(7/2) <= theta^3(1+theta)/2 controls EACH direction.
    bmin=F(1,10**7)
    check(a_min**3>(bmin**3)*ph*sp ,'label floor')
    beta=t*bmin**2;K=F(data['k_cut'])
    check(beta*K>=2 and 1/(1+K)<2*w*eta,'tail dominance')
    target_pref=F(1174,1000)*F(3,4)
    check(hi**3<target_pref**3*6/ph,'comparison to target')
    print('shells',len(numer),'log_scale_sd',sd,'theta_measure continuous plus diagonal atom')
    print('A_upper',decimal(A,16,True),'M_upper',decimal(M,16,True))
    print('E_interval',decimal(low),decimal(hi,upper=True))
    print('diagonal_band_fraction_lower',decimal(frac),'positive_marked_Gram_upper',F(3,4))
    print('homogeneous_all_frequencies PSD; contact strictly positive; Schur row domination for k >=',int(K))
    return low,hi


if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('witness.json').read_text()))
