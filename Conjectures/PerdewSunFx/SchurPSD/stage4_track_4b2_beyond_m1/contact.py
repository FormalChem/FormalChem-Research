"""Free row price, nonlocal PSD screens, orthogonal-mode Q/G and ring cuts.

dm=rho dx, p=|gamma|²/(rho rho), k=1/(2|x-y|). For all windows S use
B_S = diag(sqrt occ) Phi* 1_S Phi diag(sqrt occ). B_S has the same
nonzero eigenvalues as gamma compressed to L²(S). The occupied-space
matrices of a partition sum to diag(occ). m=Tr B_S, b=Tr B_S²=int_SS p.
In a natural mode basis, Wick gives G_ij,ij=lambda_i(1-lambda_j) for
i!=j, connected G_ii,ii=lambda_i(1-lambda_i), Q_ij,ij=(1-lambda_i)
(1-lambda_j) on i<j. This is a quasi-free state throughout. Each two-mode
sum s obeys lambda_i²+lambda_j² <= s² for s<=1 and <=1+(s-1)² for s>=1,
by P and Q respectively. G variance gives lambda in [0,1]. Replacing
fractional pairs by these endpoints proves b<=floor(m)+{m}². Equivalently
for two modes and m>1, b = 1+(m-1)² - 2 Q_12,12. This cut carries the
actual regional trace and pair energy that are missing in lift.extension.
It is a consequence of shared orthogonal occupations, not a new condition
on top of exact quasi-free representability. For two complementary regions
and saturated rows at N=2 it is also implied by the opposite box.

Projection alternative: integrate D3 on S³, m³-3mb+2Tr B³>=0. The ring
contraction gives b-Tr B³=Tr B²(I-B)>=0 by inserting the complement.
Thus b<=m³/(3m-2) for m>1. Smooth 0<=w<=1 also work: replace 1_S
by w and use sqrt(w) gamma sqrt(w) on L² for the natural modes.
The ring complement uses 1-w. This retains the same m and b in all nested
and overlapping shells. Rank-one local replacements cannot reset m to b.
All trace and Wick statements extend to countable occupations of finite
trace by spectral sections, finite-mode compression and trace continuity.

For mu>=0, F=sum c_i f_i tensor f_i, c_i>=0, windows with costs U_j and
prices l_j>=0, the dual cost is
 int mu dm + sum l_j U_j +
 int int [k+F-sym(mu)-sum l_j 1_Sj tensor 1_Sj]_+ dm dm.
Indeed F pairs nonnegatively with p, p<=1 and int p(x,.)dm<=1. This
retains the positive part of the signed pair remainder. Unlike the
constant-contact eigenvalue optimization it does not majorize the entire
Coulomb form by one diagonal. F is nonlocal and a common screen is used
on both sides of every cut. The numerical objective is a quadrature,
not a continuum certificate. exact_cloud() is separate.
"""
from fractions import Fraction as Q
from math import comb
import sys

import numpy as np
from scipy.optimize import minimize
from scipy.special import roots_legendre
from gates import ROOT,PS,capacity

sys.path.insert(0,str(ROOT.parent/'stage3_track_a2_nonlocal_palsson'))
from densities import lane_rho


def exact_cloud():
    """Explicit feasible continuum prices for the polynomial clouds.

    Use lambda=1/4 on the whole core and mu=2u there, u(r)=1/(2+2r)-1/4.
    Outside the core mu=0. F=0 is allowed. On core², k>=1/(2(r+s))
    >=u(r)+u(s)+lambda by the positive mixed derivative. Cross residual
    is bounded by the whole cross energy (Newton), halo by its self energy.
    Subtract 2e int_core u + (m²-U)lambda from D_total, e=m-1.
    E u >= sum_{j=1}^12 E[(1-r)^j]/(4*2^j). The radial p0 law is
    252 r²(1-r)^6 dr. Cube the comparison to PS to cancel pi exactly.
    """
    m,h,H = Q(151,150),Q(149,150),10000
    e = m-1
    D1 = 252**2 * sum(Q((-1)**j*comb(6,j), (3+j)*(11+j)*comb(10+j,6)) for j in range(7))
    if D1!=Q(513,340):
        raise ArithmeticError('Newton')
    D = D1*(m*m+h*h/H)+m*h/(H+2)
    Eu = sum(Q(504,4*2**j*(j+7)*(j+8)*(j+9)) for j in range(1,13))
    # A rational lower bound for each cube root by integer bisection.
    def lower(z):
        lo, hi = 0,2*10**15
        while hi-lo>1:
            mid = (hi+lo)//2
            if Q(mid,10**15)**3 <= z:
                lo=mid
            else:
                hi=mid
        return Q(lo,10**15)
    masses = lower(m**4)+lower(h**4)/H
    piI3lo = 252**4*masses**3/(4*495**3)
    piPS3 = Q(81,32)*Q(1174,1000)**3
    # spectral.py test (2): take u proportional to h_A-(m/h)h_B,
    # supported on the two balls, so g.u=0. Integer N=2. Newton gives
    # the numerator without quadrature. The displayed lower estimate is
    # floating point, independent of the rational price comparison.
    I1 = (252**4/(4*np.pi*495**3))**(1/3)
    IA,IB = I1*float(m)**(4/3),I1*float(h)**(4/3)/H
    ray = float(D1*m*m*(1+Q(1,H))-m*m/(H+2))/(IA+float(m/h)**2*IB)
    old = float(D)/(2*(IA+IB))+.5*ray
    result = {}
    for key,U in [('row',m), ('ring',m**3/(3*m-2)), ('QG',1+e*e)]:
        upper = D-2*e*m*Eu-(m*m-U)/4
        # pi I³ >= piI3lo. Compare upper³ / I³ to PS³ = piPS3 / pi.
        slack = piPS3*piI3lo - Q(355,113)**2*upper**3
        # I³ contains 1/pi and PS³ also contains 1/pi.
        ratio_cube = Q(355,113)*upper**3/piI3lo
        ratio = float(ratio_cube)**(1/3)
        result[key] = dict(scope='projection_only' if key=='ring' else 'general_contraction',
                U=str(U),numerator_upper=str(upper), ratio_upper_approx=ratio,
                ratio_cube_upper=str(ratio_cube),minus_PS_approx=ratio-PS,
                cube_slack=str(slack),strictly_below_PS=slack>0)
    return dict(masses=[str(m),str(h)], radii=[1,H],distance=H+2,
                profile='252*(1-r)^6/(4*pi)',lambda_core='1/4',mu_core='1/(1+r)-1/2',
                screen='zero',pi_upper='355/113',mean_u_lower=str(Eu),D_total=str(D),
                pi_I_cube_lower=str(piI3lo),pi_PS_cube=str(piPS3),prices=result,
                stage3_spectral_trial=ray,stage3_constant_contact_lower_approx=old)


def nodes(profile,N,n):
    z,w = roots_legendre(n)
    t = .5*(1+z)
    v = 2*np.pi*t*t*w
    if profile=='asymmetric':
        r = np.r_[t,10000*t]
        vol = np.r_[v,1.e12*v]
        p = 252*(1-t)**6*v/(4*np.pi)
        m = np.r_[151/150*p,149/150*p]
        cloud = np.repeat([0,1],n)
    else:
        r,vol = t,v
        p = lane_rho(t) if profile=='lane' else 252*(1-t)**6/(4*np.pi)
        m = N*p*v/(p@v)
        cloud = np.zeros(n,dtype=int)
    return r,m,np.cbrt(m/vol),cloud


class ShellDual:
    def __init__(self,profile,N,n):
        r,m,a,cloud = nodes(profile,N,n)
        self.m,self.I = m,m@a
        self.lo = abs(r[:,None]-r)
        self.hi = r[:,None]+r
        self.den = 2*r[:,None]*r
        self.cross = cloud[:,None]!=cloud
        self.mm = np.outer(m,m)
        mass = np.cumsum(m)-.5*m
        # Nonlocal separable PSD screens in the angular momentum 0 sector.
        # All rows mu are independent, without a smoothness constraint.
        modes = [np.cos(np.pi*k*mass/N) for k in range(1,11)]
        modes += [np.tanh(6*(mass/N-s)) for s in np.arange(.1,.91,.1)]
        modes += [np.sin(np.pi*k*mass/N) for k in range(2,10)]
        self.modes = np.array(modes)
        if self.cross.any():
            # Separate nonlocal blocks keep the Newton cross charge
            # independent of the screen. Use the nontrivial core block.
            self.modes *= (cloud==0)
        # Overlapping concentric intervals. Include the entire heavy cloud.
        windows = [cloud==0] if self.cross.any() else []
        for l in np.linspace(0,N,13)[:-1]:
            for width in (1.05,1.25,1.5,1.75,2.2,2.5,3.4):
                if l+width<=N+.1:
                    windows.append((mass>=l)&(mass<l+width))
                    windows.append(np.exp(-((mass-l-width/2)/(.5*width))**8))
        self.windows = np.unique(np.array(windows,dtype=float),axis=0)
        M = self.windows@m
        self.windows = self.windows[(M>1)&(M<N-1.e-8)]
        self.init = .5*a
        if profile=='asymmetric':
            self.init = np.where(cloud==0,1/(1+r)-.5,0.)
        self.cross_cost = self.mm[self.cross].sum()/(2*10002*self.I)

    def solve(self,label,start=None):
        screens = self.modes if label!='mu' else self.modes[:0]
        W = self.windows if label in ('ring','QG') else self.windows[:0]
        M = W@self.m
        U = M**3/(3*M-2) if label=='ring' else capacity(M)
        m = self.m
        n,h = len(m),len(screens)
        def cost(x,record=False):
            mu,F,L = x[:n],x[n:n+h],x[n+h:]
            v = .5*(mu[:,None]+mu)+(W.T*L)@W-(screens.T*F)@screens
            # Integral of [1/(2d)-v]_+ over relative angle. A separate
            # cross bound is E k + [-v]_+, using the disjoint ball centers.
            cut = np.clip(.5/np.maximum(v,1.e-40),self.lo,self.hi)
            occ = (cut-self.lo)*(cut+self.lo)/(2*self.den)
            gain = .5*(cut-self.lo)/self.den - v*occ
            gain[self.cross] = np.maximum(-v[self.cross],0.)
            occ[self.cross] = (v[self.cross]<0)
            components = np.array([mu@m,L@U,np.sum(self.mm*gain)])/self.I
            total = components.sum()+self.cross_cost
            T = occ*self.mm
            grad = np.r_[m-T.sum(axis=1),((screens@T)*screens).sum(axis=1),
                         U-((W@T)*W).sum(axis=1)]/self.I
            if record:
                return dict(C=total, minus_PS=total-PS,mu=components[0],window=components[1],
                           positive=components[2],cross_upper=self.cross_cost, screen_weight=F.sum(),
                           screen_active=int(sum(F>1.e-9)), window_active=int(sum(L>1.e-9)),
                           windows=len(W), max_projected_gradient=float(np.max(abs(np.minimum(grad,x)))),
                           active_masses=M[L>1.e-9].tolist())
            return total,grad
        x = np.zeros(n+h+len(M))
        if start is not None:
            x[:len(start)] = start
        else:
            x[:n] = self.init
        scale = np.r_[1/np.sqrt(np.maximum(m,1.e-6)),np.ones(h+len(M))]
        def scaled(t):
            val,grad = cost(t*scale)
            return val,grad*scale
        res = minimize(scaled,x/scale,method='L-BFGS-B',jac=True,bounds=[(0,None)]*len(x),
                    options=dict(maxiter=1500,maxls=50,ftol=1.e-14,gtol=1.e-10,maxcor=16))
        val = res.x*scale if res.fun<=cost(x)[0] else x
        report = cost(val,True)
        report.update(iterations=int(res.nit),solver_status=int(res.status),
                      solver_success=bool(res.success),initial_C=cost(x)[0])
        return report,val


def run():
    rows = []
    for profile,N in [('asymmetric',2),('lane',2),('lane',3),('lane',4),('p0',8),('p0',64)]:
        for n in (48,96,192):
            solver = ShellDual(profile,N,n)
            mu,x = solver.solve('mu')
            sc,y = solver.solve('screen',x)
            ring,z = solver.solve('ring',y)
            qg,_ = solver.solve('QG',z)
            rows.append(dict(profile=profile,N=N,order=n,I=solver.I,mu=mu,screen=sc,ring=ring,QG=qg,
                screen_gain=mu['C']-sc['C'],ring_increment=sc['C']-ring['C'],QG_increment=sc['C']-qg['C']))
            print(profile,N,n,[round(float(r['C']),10) for r in (mu,sc,ring,qg)],flush=True)
    return dict(scope='general_contraction', hypothesis='gauge-invariant quasi-free Wick Q/G; Slater included',
                ring_scope='projection_only', baseline_fixed_mu_lower=1.0931364957431262,
                exact_asymmetric=exact_cloud(), quadrature=rows)
