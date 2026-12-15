"""Continuum integrations in one spin channel and exact disjoint-ball RDM models."""
import itertools
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
from scipy.spatial.distance import cdist

DIRAC=.75*(6/np.pi)**(1/3)
TARGET=1.174*DIRAC


def calibration():
    # Momentum-space overlap of two unit Fermi balls, Fourier symbol 4*pi/k^2.
    overlap=lambda k: np.pi*(4/3-k+k**3/12)
    rho=1/(6*np.pi**2)
    ueg=8*np.pi**2*quad(overlap,0,2)[0]/((2*np.pi)**6*rho**(4/3))
    assert ueg>=.9305257 and abs(ueg-DIRAC)<1e-13
    r0=1e-6
    def rhs(r,y):
        w,m,j,e=y
        return [-m/r**2,r*r*w**3,r*r*w**4,r*w**3*m]
    def surface(r,y):
        return y[0]
    surface.terminal=True
    surface.direction=-1
    sol=solve_ivp(rhs,(r0,8),[1-r0*r0/6,r0**3/3,r0**3/3,r0**5/15],
                  method='DOP853',events=surface,rtol=4e-13,atol=2e-15)
    assert sol.success and len(sol.t_events[0])==1
    _,m,j,e=sol.y_events[0][0]
    c1=(4*np.pi)**(1/3)*e/(j*m**(2/3))
    assert abs(e/j-.75)<2e-12
    assert round(c1,7)>=1.0918172 and abs(c1-1.0918171858)<3e-10
    return ueg,c1,sol.t_events[0][0],m


def product_majorant():
    """Subtract alpha/2*(a+b) |gamma|^2 by the Pauli row bound at cost alpha I.
    With z=alpha*r*(a+b), (1-z)_+ <= exp(2-3*z)/3. Thus M is a product
    of g(ar)g(br) times exp(2)/(6*r^7), g(v)=v^3 exp(-3*alpha*v).
    Young's inequality for the spherical mean gives its squared-profile norm,
    sharp on expanding uniform balls. Even integrating the exact residual
    on expanding uniform balls costs pi/(12*alpha^2); optimizing the Pauli
    cost plus this quantity gives the reported floor for this relaxation.
    """
    k=np.pi*np.exp(2)/54
    alpha=(2*k)**(1/3)
    g=lambda z: z**3*np.exp(-3*alpha*z)
    # M/A=2q/(1+q^2) with q=theta^3*exp(3*alpha*u*(1-theta)).
    # q increases in theta and u throughout the rectangle.
    def ratio(t,u):
        q=g(t*u)/g(u)
        return 2*q/(1+q*q)
    ts=np.linspace(.4,.9,101)[:,None]
    us=np.linspace(.4,1.,127)
    exact=np.maximum(0.,1-alpha*(1+ts)*us)
    major=np.exp(2-3*alpha*(1+ts)*us)/3
    assert np.all(major>=exact-1e-14) and 0<ratio(.4,.4)<ratio(.9,1)<1
    cap=alpha+k/alpha**2
    floor=1.5*(np.pi/6)**(1/3)
    assert cap>=1.0918172 and floor>TARGET
    return alpha,k/alpha**2,cap,floor,ratio(.4,.4),ratio(.9,1)


def haar(c1):
    """q(v)=|sum sqrt(n_i) v_i phi_i|^2 has mass <= ||gamma|| <= 1.
    Complex unit Haar gives N(N+1) E D(q(v)) = D(rho)+X.
    E q(v)^(4/3)=BetaMoment*rho^(4/3). Therefore X/I <= min(d,A-d),
    d=D(rho)/I, A=C1 * N(N+1) E|v_1|^(8/3). N is the finite rank.
    """
    moment=quad(lambda x:x**(4/3),0,1,epsabs=1e-13)[0]
    assert abs(moment-3/7)<1e-13
    a=6*moment*c1
    # rho constant in one ball of total mass 2. Two bounded orthogonal
    # orbitals realizing it are constant amplitude on the two hemispheres.
    d=.6*(4*np.pi/3)**(1/3)*2**(2/3)
    val=min(d,a-d)
    assert val>TARGET
    return a/2,d,val


def pentagon():
    """Constant modes in five disjoint 3D balls at a regular pentagon of side 2.
    Cyclic averaging is exact for the two convex RELAXATIONS. For p(diag)=1,
    nearest p=s, next p=t: Schur gives 1-phi*s+t/phi>=0 and its swapped
    counterpart. The common row budget s+t<=1/phi, m=1/sqrt(5). The
    Coulomb objective weights s more than t. At fixed s increase t until
    the row is saturated; replacing s by t on this face lowers X.
    All 3-point inequalities reduce to 2s<=1+sqrt(t), 2t<=1+sqrt(s),
    and s+t<=1+sqrt(s or t). The last three are slack at the optimum.
    """
    phi=(1+np.sqrt(5))/2
    m=1/np.sqrt(5)
    budget=(1/m-1)/2
    s0=1/phi
    t0=0.
    s=brentq(lambda z:(2*z-1)**2+z-budget,.5,s0)
    t=budget-s
    def val(s,t):
        num=.5*5*m*m*(1.2+s+t/phi)
        return num/(5*m**(4/3)*(4*np.pi/3)**(-1/3))
    # Full-rank spectral restriction on this finite compression, from Tr G^2<=Phi(5m).
    trace=5*m
    maximum_purity=np.floor(trace)+(trace%1)**2
    spectral_budget=(maximum_purity/(5*m*m)-1)/2
    s2=min(s0,spectral_budget)
    t2=spectral_budget-s2
    if s2>.5 and (2*s2-1)**2>t2:
        s2=brentq(lambda z:(2*z-1)**2+z-spectral_budget,.5,s2)
        t2=spectral_budget-s2
    assert 0<=t2<=s2<=s<s0 and 2*t<1+np.sqrt(s)
    # A realizable LOWER value attained in the translation-invariant subfamily.
    fourier=np.exp(2j*np.pi*np.outer(np.arange(5),np.arange(5))/5)/np.sqrt(5)
    best=0.
    for occ in set(itertools.permutations([1.,1.,trace-2,0.,0.])):
        G=(fourier*np.asarray(occ))@fourier.conj().T
        assert np.max(np.abs(G.diagonal()-m))<2e-15
        corr=abs(G[0]/m)**2
        best=max(best,val(corr[1],corr[2]))
    assert best<=val(s2,t2)+1e-12
    return s0,t0,s,t,val(s0,t0),val(s,t),val(s2,t2),best


def three_balls():
    """Three constant ball modes, all diagonal occupations 1/2, equilateral side 2.
    Writing x_ij=|Gij|^2, det G+det(I-G)=1/4-sum x. Conversely every
    x>=0, sum x<=1/4 is realized by choosing a purely imaginary cyclic
    product; both 3x3 determinants and all principal minors are then >=0.
    The Schur+triangle relaxation allows x_i=1/8 and this attains its row bound.
    """
    m=.5
    denom=3*m**(4/3)/(4*np.pi/3)**(1/3)
    diag=.5*3*(6/5)*m*m
    exact=(diag+.25/2)/denom
    relaxed=(diag+.375/2)/denom
    g=np.array([[.5,.5,0.],[.5,.5,0.],[0.,0.,.5]])
    assert min(np.linalg.eigvalsh(g))>=0 and max(np.linalg.eigvalsh(g))<=1
    assert relaxed>exact
    return relaxed,exact


def distance_weight(r,d,R):
    """4*pi*r^2 times angular mean of the two-ball intersection, equal radii."""
    if d==0:
        if r>=2*R:
            return 0.
        return 4*np.pi*r*r*np.pi*(4*R**3/3-R*R*r+r**3/12)
    lo=abs(r-d)
    hi=min(2*R,r+d)
    if hi<=lo:
        return 0.
    def primitive(s):
        return np.pi*(2*R**3*s*s/3-R*R*s**3/3+s**5/60)
    return 2*np.pi*r/d*(primitive(hi)-primitive(lo))


def cloud(spec,amp,knots,cut):
    """Analytic distance distribution, exact cell-mode RDM, noncoplanar nonuniform cloud."""
    from triangles import triangle_cap
    from level_windows import LOWER
    rng=np.random.default_rng(826)
    centers=np.array([[0,0,0],[2.2,.3,0],[-.2,2.3,.1],[.1,-.1,2.4],[2.4,2.5,2.7]],float)
    R=1.
    volume=4*np.pi*R**3/3
    distances=cdist(centers,centers)
    assert np.linalg.matrix_rank(centers[1:]-centers[0])==3
    assert min(distances[np.triu_indices(len(centers),1)])>2*R
    raw=rng.normal(size=(5,3))+1j*rng.normal(size=(5,3))
    q,_=np.linalg.qr(raw)
    G=(q*np.array([1.,.75,.32]))@q.conj().T
    eig=np.linalg.eigvalsh(G)
    m=G.diagonal().real
    a=(m/volume)**(1/3)
    p=abs(G)**2/np.outer(m,m)
    denom=volume*sum(a**4)
    assert eig[0]>-1e-14 and eig[-1]<1+1e-14 and np.ptp(m)>.05
    assert np.linalg.eigvalsh(p)[0]>-1e-13
    assert np.all((p*m).sum(axis=1)<=1+1e-13)
    assert np.all(p[:,:,None]+p[None,:,:]<=1+np.sqrt(p[:,None,:])+3e-14)
    assert np.all(distances[:,None,:]<=distances[:,:,None]+distances[None,:,:]+1e-13)
    ta,tb,ell,lam=spec
    endpoints=np.unique(np.r_[ta,tb,np.array(ta)*ell,cut.edges,cut.edges*cut.ell])
    from scipy.special import roots_legendre
    nodes,weights=roots_legendre(16)
    norm=(1-LOWER)*sum(quad(lambda z: np.interp(z,knots,amp)**2/z**5,k,l)[0]
                        for k,l in zip(knots,knots[1:]))
    tri=level=ex=triple=prod=0.
    for i in range(len(a)):
        for j in range(i+1):
            d=distances[i,j]
            lo,hi=max(0.,d-2*R),d+2*R
            shape=np.unique(np.r_[lo,hi,d,np.abs(d-2*R),endpoints/a[i],endpoints/a[j],
                                  knots/a[i],knots/a[j]])
            shape=shape[(shape>=lo)&(shape<=hi)]
            left,right=shape[:-1,None],shape[1:,None]
            r=(left+right)/2+(right-left)/2*nodes
            weight=((right-left)/2*weights*np.vectorize(distance_weight)(r,d,R)).ravel()
            r=r.ravel()
            assert abs(weight.sum()/volume**2-1)<2e-11
            coul=weight@(1/r)/volume**2
            assert abs(coul-(6/(5*R) if d==0 else 1/d))<2e-11
            ex+=(1 if i==j else 2)*.5*abs(G[i,j])**2*coul
            larger=max(a[i],a[j])
            th=min(a[i],a[j])/larger
            physical=larger**7*cut(th,larger*r)/(2*larger*r)
            multi=(1 if i==j else 2)
            triple+=multi*p[i,j]*(weight@physical)
            alpha=(np.pi*np.exp(2)/27)**(1/3)
            carrier=.5*np.exp(2)/3*a[i]**3*a[j]**3*np.exp(-3*alpha*(a[i]+a[j])*r)/r
            prod+=multi*(weight@carrier)
            u,v=a[i]*r,a[j]*r
            ia=lambda x,w:(x>=w[0]) & (x<w[1])
            short=(ia(u,ta)&ia(v,tb)).astype(float)+(ia(v,ta)&ia(u,tb))
            long=ia(u/ell,ta)&ia(v/ell,ta)
            base=weight*(1 if i==j else 2)/(4*np.pi*r**7)
            tri+=p[i,j]*(base@(short-lam*ell**4*long))
            x=np.interp(u,knots,amp,left=0,right=0)
            y=np.interp(v,knots,amp,left=0,right=0)
            level+=base@np.maximum(0.,-2*x*y)
    tri/=denom*triangle_cap(ta,tb,lam)
    level/=denom*norm
    assert tri<=1+1e-8 and 0<=level<=1+1e-8 and 0<ex/denom<TARGET
    cap=np.pi*np.exp(2)/(54*alpha**2)
    assert triple/denom<=1+1e-8 and prod/denom<=cap+1e-8
    assert ex/denom<=alpha+prod/denom+1e-9
    return eig[0],eig[-1],min(m),max(m),ex/denom,tri,level,triple/denom,prod/(denom*cap)


def benchmark_cut(cut):
    """Replay the signed, rank-one Gram cut on both continuum calibrators.
    For Lane-Emden p=1, integrate actual intersections of concentric density
    layers with translated ones at displacement ell/s (difference of four
    exact two-ball intersection volumes). No reconstruction from a pair LP.
    """
    from scipy.special import spherical_jn
    k=(6*np.pi**2)**(1/3)
    bounds=np.unique(np.r_[cut.edges,cut.ell*cut.edges])
    def integrand(r):
        return 2*np.pi*r*cut(1.,np.array([r]))[0]*(3*spherical_jn(1,k*r)/(k*r))**2
    ueg=sum(quad(integrand,x,y)[0] for x,y in zip(bounds,bounds[1:]))
    # Restore the normalized density profile independently for its inverse level radii.
    eps=1e-6
    def rhs(r,y):
        return [y[1],-2*y[1]/r-y[0]**3,r*r*y[0]**4]
    def surface(r,y):
        return y[0]
    surface.terminal=True
    sol=solve_ivp(rhs,(eps,8),[1-eps**2/6,-eps/3,eps**3/3],events=surface,
                  dense_output=True,rtol=1e-12,atol=3e-14,method='DOP853')
    R=sol.t[-1]
    mass=4*np.pi*(-R*R*sol.y[1,-1])
    denom=4*np.pi*sol.y[2,-1]/mass**(4/3)
    def replay(count):
        rad=np.linspace(0,R,count)
        y=sol.sol(np.maximum(eps,rad))[0]/mass**(1/3)
        heights=y[::-1]
        radii=rad[::-1]
        def ball_overlap(r,t,d):
            small=np.minimum(r,t)
            full=4*np.pi/3*small**3
            lens=np.pi*(r+t-d)**2*(d*d+2*d*(r+t)-3*(r-t)**2)/(12*d)
            return np.where(d>=r+t,0.,np.where(d<=np.abs(r-t),full,lens))
        value=0.
        for table,ell in zip(cut.coefficients,(1.,cut.ell)):
            s=np.geomspace(ell/(2*R),heights[-1]/cut.edges[0],count)
            rr=np.array([np.interp(s*b,heights,radii,right=0) for b in cut.edges])
            signal=np.zeros(count)
            d=ell/s
            for (i,j),v in table.items():
                if not v:
                    continue
                hull=(ball_overlap(rr[i-1],rr[j-1],d)-ball_overlap(rr[i],rr[j-1],d)
                      -ball_overlap(rr[i-1],rr[j],d)+ball_overlap(rr[i],rr[j],d))
                assert np.min(hull)>-1e-9
                signal+=float(v)*(1 if i==j else 2)*hull
            value+=np.trapezoid(signal*s**4,np.log(s))
        return value/(denom*cut.cap)
    c0,c1=replay(3500),replay(7000)
    assert max(ueg,c1)<=1 and abs(c0-c1)<1e-6
    return ueg,c1,abs(c0-c1)


def small_radius(model):
    """For fixed density, E_{theta<=t, u<=eps}/eps^2 tends to 0 for every t<1.

    Orient toward a(x)>a(y). Almost every positive-density x is a point
    of approximate continuity for a. In the ball of radius eps/a(x) the
    fraction with a(y)<=t*a(x) tends to zero. The 1/r-weighted fraction
    tends to zero too (split off the inner delta fraction, then delta->0).
    Domination by a constant times a(x)^4 gives the integrated limit.
    For all pairs with max(a,b)*r<=eps, AM-GM on a^3 b^3 yields the
    uniform upper bound pi*eps^2 int a^4. Closely spaced alternating
    3D layers can oscillate below any chosen eps: with equal volumes at
    a=1,t and p=1 (normalize total mass by choosing the cube volume),
    first sending period/eps to 0 then eps to 0 gives pi*t^3/(1+t^4)
    for the oriented mixed-edge coefficient. Thus a uniform o(eps^2)
    estimate for arbitrary densities cannot follow from differentiation.
    """
    cutoff=.97
    lo=model.ts[:-1]
    hi=np.minimum(cutoff,model.ts[1:])
    coeff=2*np.pi*np.sum(model.state[:,0]*np.maximum(0.,hi**4-lo**4)/4)
    t=.7
    assert coeff>0 and model.us[0]==0
    return cutoff,model.us[1],coeff,np.pi*t**3/(1+t**4)
