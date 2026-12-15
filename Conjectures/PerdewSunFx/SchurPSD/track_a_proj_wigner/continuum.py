"""Continuum radial orbitals, separated supports and exact uniform-gas controls."""
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.special import roots_legendre, spherical_jn, zeta

PI = np.pi
CD = .75 * (6 / PI) ** (1 / 3)


def rule(n, low=0., high=1.):
    x, w = roots_legendre(n)
    return low + (high-low)*(x+1)/2, w*(high-low)/2


def lane_solution():
    def rhs(r, y):
        return [y[1], -2*y[1]/r-y[0]**3]

    def zero(r, y):
        return y[0]

    zero.terminal = True
    start = 1.e-6
    sol = solve_ivp(rhs, (start, 7.5), (1-start**2/6, -start/3), events=zero,
                    rtol=3e-13, atol=2e-15, method='DOP853', dense_output=True)
    edge = sol.t_events[0][0]
    return lambda u: np.maximum(sol.sol(np.maximum(start, edge*np.asarray(u)))[0], 0.)


def profile(n, theta):
    r, w = rule(n)
    raw = theta(r)**3
    rho = raw / np.sum(4*PI*r*r*w*raw)
    mass = 4*PI*r*r*w*rho
    # Split at r for Newton's radial self-energy to avoid a quadrature kink.
    s = r[:, None]*r[None, :]
    cum = 4*PI*r*np.sum(w[None, :]*s*s*theta(s.ravel()).reshape(s.shape)**3, axis=1)
    cum /= np.sum(4*PI*r*r*w*raw)
    coulomb = 2*np.sum(mass*cum/r)
    return r, mass, np.sum(mass*rho**(1/3)), coulomb


def mean_half_kernel(d, source_r, source_mass):
    d = np.asarray(d).reshape(-1, 1)
    r = source_r[None, :]
    # Algebraically rationalized difference of the 3/2 powers, stable at d=0.
    a, b = np.sqrt(d+r), np.sqrt(abs(d-r))
    ang = (2/3)*(a*a+a*b+b*b)/((a+b)*np.maximum(d, r))
    return ang @ source_mass


def self_half_potential(r, theta):
    u, w = rule(len(r))
    d = r[:, None]
    norm = np.sum(w*4*PI*u**2*theta(u)**3)
    out = np.zeros_like(r)
    # Put the fractional-power cusp at an endpoint and make its power integral.
    for span, sign in [(d, -1), (1-d, 1)]:
        s = d + sign*span*u**2
        a, b = np.sqrt(d+s), np.sqrt(abs(d-s))
        angular = (2/3)*(a*a+a*b+b*b)/((a+b)*np.maximum(d,s))
        dens = theta(s.ravel()).reshape(s.shape)**3/norm
        out += np.sum(w*(2*span*u)*4*PI*s*s*dens*angular,axis=1)
    return out


def separated_model(G, centers, radii, n, theta, degree=10):
    centers = np.array(centers, dtype=float)
    radii = np.array(radii, dtype=float)
    r, mr, i1, j1 = profile(n, theta)
    d = np.diag(G).real
    count = len(d)
    distances = np.linalg.norm(centers[:, None]-centers, axis=-1)
    off = ~np.eye(count, dtype=bool)
    if np.any(distances[off] <= (radii[:, None]+radii)[off]):
        raise ValueError("supports overlap")
    J = np.diag(j1/radii)
    J[off] = 1/distances[off]
    X = .5*np.sum(abs(G)**2*J)
    I = np.sum(d**(4/3)/radii)*i1
    z, wz = rule(degree, -1, 1)
    phi = 2*PI*np.arange(2*degree)/(2*degree)
    dirs = np.stack(np.broadcast_arrays(np.sqrt(1-z[:, None]**2)*np.cos(phi),
                                        np.sqrt(1-z[:, None]**2)*np.sin(phi),
                                        z[:, None]), axis=-1).reshape(-1, 3)
    dw = np.repeat(wz/(4*degree), 2*degree)
    weights = (mr[:, None]*dw).ravel()
    Favg = np.empty((count, count))
    third = 0.
    Fself = self_half_potential(r,theta)
    for j in range(count):
        pts = centers[j] + (r*radii[j])[:, None, None]*dirs
        pts = pts.reshape(-1, 3)
        potentials = np.stack([np.repeat(Fself/np.sqrt(h),len(dw)) if i==j else
                               mean_half_kernel(np.linalg.norm(pts-c, axis=1),r*h,mr)
                               for i,(c,h) in enumerate(zip(centers, radii))])
        Favg[:, j] = potentials @ weights
        PB = G @ (G[:, j, None]*potentials)
        third += np.sum(np.sum(abs(PB)**2, axis=0)*weights)
    fourth = np.linalg.norm(G @ (G*Favg) @ G)**2
    cycle = np.einsum('ij,jk,ki->ijk', G, G, G)
    signed = np.sum(cycle.real*(J[:, :, None]+J[None, :, :]+J.T[:, None, :]))/6
    return dict(rank=round(np.trace(G).real), X=X, I=I, X_over_I=X/I, T3=third,
                T4=fourth, D=third-fourth, T3_over_2X=third/(2*X),
                symmetric_exchange_residual=abs(signed-X),
                half_kernel_symmetry=np.max(abs(Favg-Favg.T)))


def radial_models():
    c = [[0,0,0], [4,0,0], [-1,5,0], [1,-1,5], [4,4,4], [-5,-2,3]]
    rng = np.random.default_rng(73001)
    M = rng.normal(size=(6,3)) + 1j*rng.normal(size=(6,3))
    U = np.linalg.qr(M)[0]
    core = np.eye(3) - np.ones((3,3))/3
    return dict(Lane=(np.eye(1), c[:1], [1]),
                  two_drops=(np.eye(2), [[-3,0,0], [3,0,0]], [1,1]),
                  core_halo=(core, [[0,0,0], [7,0,0], [0,9,0]], [.6,2.,3.]),
                  random_3D=(U@U.conj().T, c, [.7,1.,.8,1.2,1.,.9]))


def radial_examples(theta):
    return {name: {str(n):separated_model(*model, n, theta, degree)
                   for n, degree in [(28,6),(52,9)]} for name, model in radial_models().items()}


def wigner_momentum_exchange(theta):
    # Integrate the autocorrelation of W(q,p) at momentum transfer k.
    # Parseval in p reduces this correlation to occupied plane-wave matrix
    # elements. Disjoint radial packets give their form factors exactly.
    r,mass,_,_=profile(192,theta)
    u,w=rule(20)
    bins=np.arange(140)[:,None]
    k=(bins+u).ravel()
    weights=np.tile(w,len(bins))
    result={}
    for label,(G,centers,radii) in radial_models().items():
        centers=np.asarray(centers)
        distances=np.linalg.norm(centers[:,None]-centers,axis=2)
        forms=np.array([np.sinc((k[:,None]*r*h)/PI)@mass for h in radii])
        phase=np.sinc(k[:,None,None]*distances/PI)
        integrand=np.einsum('ij,ik,jk,kij->k',abs(G)**2,forms,forms,phase)/PI
        result[label]={str(cut):np.sum((weights*integrand)[k<cut]) for cut in (70,140)}
    return result


def continuous_husimi(theta):
    from scipy.integrate import cumulative_trapezoid
    from scipy.special import ndtri
    from scipy.stats import qmc
    grid=np.linspace(0,1,8193)
    raw=theta(grid)**3
    cumulative=cumulative_trapezoid(4*PI*grid**2*raw,grid,initial=0.)
    amplitude=np.sqrt(raw/cumulative[-1])
    cumulative/=cumulative[-1]
    sigma=.35
    result={}
    for key,(G,centers,radii) in radial_models().items():
        centers=np.array(centers,float)
        radii=np.array(radii,float)
        n=len(G)
        rows=[]
        for seed in [3405,7713]:
            s=qmc.Sobol(11,scramble=True,seed=seed).random_base2(17)
            def sample(s):
                i=np.floor(n*s[:,0]).astype(int)
                r=np.interp(s[:,1],cumulative,grid)
                z=2*s[:,2]-1
                az=2*PI*s[:,3]
                xy=np.sqrt(1-z*z)
                x=centers[i]+(radii[i]*r)[:,None]*np.stack([xy*np.cos(az),xy*np.sin(az),z],axis=1)
                amp=np.interp(r,grid,amplitude)/radii[i]**1.5
                return i,x,amp
            def shifted(x):
                ds=np.linalg.norm(x[:,None,:]-centers,axis=2)/radii
                i=ds.argmin(axis=1)
                amp=np.interp(ds[np.arange(len(x)),i],grid,amplitude,right=0.)/radii[i]**1.5
                return i,amp
            i,x,ax=sample(s[:,:4])
            j,y,ay=sample(s[:,4:8])
            u=sigma*ndtri(s[:,8:11])
            k,ak=shifted(x+u)
            l,al=shifted(y+u)
            diff=x-y
            length=np.linalg.norm(diff,axis=1)
            bare=n*n/(2*length)
            # Integration of the two spatial Gaussians over their common midpoint
            # makes u a normal vector of covariance sigma² I.
            term=bare*np.exp(-length**2/(2*sigma**2))*G[i,j]*G[k,l].conj()*ak*al/(ax*ay)
            local=-3*np.sum(diff*u,axis=1)    # phase 3|x|²/2
            boost=1.7*(diff[:,0]-((x+u)[:,0]-(y+u)[:,0]))
            rows.append(dict(X=np.mean(bare*abs(G[i,j])**2),XH=np.mean(term).real,
                             XH_chirp=np.mean(term*np.exp(1j*local)).real,
                             boost_residual=abs(np.mean(term*(np.exp(1j*boost)-1.))),
                             imaginary_residual=abs(np.mean(term).imag)))
        result[key]=rows
    rs=lambda x: spherical_jn(1,x)**2/x if x else 0.
    rho=1/(6*PI**2)
    XH=18*PI*rho**2*quad(lambda x: np.exp(-x*x/(2*sigma*sigma))*rs(x),0,8)[0]
    return dict(sigma=sigma,sobol_points_per_scramble=2**17,models=result,UEG_XH_per_volume=XH)


def ueg():
    rho = 1/(6*PI**2)
    def integrand(x):
        return spherical_jn(1, x)**2 / x if x else 0.
    # Exact ball-intersection integral in momentum space.
    pair = quad(lambda p: PI*(4+p)*(2-p)**2/12, 0, 2)[0]
    X = .5*(4*PI)**2*pair/(2*PI)**6
    def radial(p):
        return 2/3*((1+2*p)*np.sqrt(1-p)+(2*p-1)*np.sqrt(1+p))
    T_ratio = quad(lambda p: radial(p)**2, 0, 1, epsabs=1e-13)[0]
    cut = 400.
    Xcut = 2*PI*9*rho*rho*quad(integrand, 0, cut, points=np.arange(PI,cut,PI),limit=300)[0]
    return dict(kF=1, rho=rho, X_per_volume=X, X_over_I=X/rho**(4/3), real_cutoff=cut,
                real_truncated_X_over_I=Xcut/rho**(4/3), T3_over_2X=T_ratio, T4_over_2X=T_ratio, D=0.)


def hierarchy_constants():
    v = 4*PI/3
    F = -4.5*zeta(1/3)
    u, w = rule(72)
    a, b = u[:,None], u[None,:]
    kcube = (6/PI)*np.sum(w[:,None]*w*(.5-(a+b)/6+a*b/12)/(1+a*a+b*b))
    cube = F/(6*kcube)
    # Independently bracket the integral using the exact mean-free tail estimate
    # 0 <= t-f(t) <= 1/4 above integer M and Gauss quadrature on [1,M].
    m = 4096
    t = np.arange(1, m)[:, None]+u
    lowpart = 1.5+np.sum(w*(np.floor(t)+u**2)*t**(-7/3))
    upper = lowpart+3*m**(-1/3)
    return dict(moment_integral=F, numerical_tail_bracket=[upper-3/16*m**(-4/3), upper],
                kappa_cube=kcube, ball=F*v**(4/3)/(6*PI), cube=cube,
                octree_independent=1.75*cube,
                octree_coupled={str(d):cube*(1+.75/d) for d in [1,2,3,10]})


def obstructions(theta):
    r, mr, _, j1 = profile(96, theta)
    F = self_half_potential(r,theta)
    single = np.sum(mr*F*F)/j1
    dilution = {}
    for m in [2,8,32]:
        # Equal Lane packets on a line, centre distance 4, radius eps.
        for eps in [.01, .0001]:
            # Cross potentials are bounded between (d+2eps)^(-1/2) and (d-2eps)^(-1/2).
            sep = 4*abs(np.arange(m)[:,None]-np.arange(m)[None,:])
            mask = ~np.eye(m,dtype=bool)
            norm = (m*j1/eps+np.sum(1/sep[mask]))/m**2
            bounds = []
            for shift in [2*eps, -2*eps]:
                cross = np.zeros((m,m))
                cross[mask] = (sep[mask]+shift)**(-.5)
                means = (F[None,:]/np.sqrt(eps)+cross.sum(axis=1)[:,None])/m
                bounds.append(np.mean((means*means)@mr)/norm)
            dilution[f"{m}_{eps}"] = bounds
    had = {}
    for k in [1,3,6,9,12,15]:
        M = 8**k
        had[str(k)] = (M**1.5*(1-1/M)*(1-2/M)/(16*np.sqrt(3))
                       /(M*(1+1/np.sqrt(M))/2)**(4/3))
    fake = {}
    for delta in [1.e-2, 1.e-4,1.e-6]:
        S = (1-delta)**2+1/delta
        I = (1-delta)**(4/3)+delta**(1/3)
        fake[str(delta)] = CD*S**(1/3)/I
    return dict(fragmentation_single=single, fragmentation_T3_over_2X_intervals=dilution,
                Walsh_lower_Xabs_over_I=had, fake_phase_space_X_over_I=fake)


def overlap_bounds():
    from scipy.optimize import brentq
    from scipy.integrate import quad
    from fractions import Fraction
    from math import comb
    volume = 4*PI/3
    coeff = volume**(4/3)/(6*PI)
    ball = hierarchy_constants()['ball']
    out = {}
    # Upper enclosure for F=9 eta(1/3)/(2*(2^(2/3)-1)).
    # Euler's difference terms for n^(-1/3) belong to [0,1] by its
    # Laplace integral. This bounds the omitted geometric tail by 2^-K.
    K,unit=40,2**100
    roots=[]
    for n in range(1,K+1):
        lo,hi=0,unit+1
        while hi-lo>1:
            mid=(lo+hi)//2
            if n*mid**3<=unit**3:
                lo=mid
            else:
                hi=mid
        roots.append(lo)
    eta_upper=Fraction(1,2**K)
    for k in range(K):
        integer_sum=sum(comb(k,j)*((-roots[j]) if j%2 else (roots[j]+1)) for j in range(k+1))
        eta_upper+=Fraction(integer_sum,unit*2**(k+1))
    F_upper=Fraction(9,2)*eta_upper/(2*Fraction(roots[1],unit)-1)
    def saw(t):
        return (t%1)*(1-t%1)
    for b in (1, 2):
        B = b**3
        Freq = np.array([.5, B-.5, 1., B])
        signs = np.array([1.,1.,-1.,-1.])
        def discrepancy(q):
            return saw(q*Freq)@signs
        # Period 2. Separate all knots and all positivity changes.
        knots = sorted({Fraction(2*k,n) for n in [1,2*B-1,2,2*B] for k in range(n+1)})
        edges = set(map(float,knots))
        for left,right in zip(knots,knots[1:]):
            a,c=float(left),float(right)
            m=(a+c)/2
            w=(c-a)/2
            ya,ym,yc=discrepancy(a),discrepancy(m),discrepancy(c)
            pol=[(yc+ya)/2-ym, (yc-ya)/2, ym]
            for r in np.roots(pol):
                if abs(r.imag)<1e-12 and -1+1e-12 < r.real < 1-1e-12:
                    edges.add(m+w*r.real)
        edges=sorted(edges)
        positive=[(a,c) for a,c in zip(edges,edges[1:]) if discrepancy((a+c)/2)>1e-13]
        gain=0.
        for a,c in positive:
            gain+=quad(lambda q: discrepancy(q)*zeta(7/3,q/2)/2**(7/3),a,c,
                       epsabs=2e-14)[0]
        # Strict analytic loss: |q-1|<=h guarantees discrepancy>=1/4.
        h=1/(4*(2*B+1))
        guaranteed=.25*(3/4)*((1-h)**(-4/3)-(1+h)**(-4/3))
        # Rational lower sum for the gain. Validate every fractional power by
        # an integer cube inequality; discarding the remaining periods is safe.
        subdivisions=2048   # cell length 1/subdivisions on [0,2]
        den=4*subdivisions
        scale=2**32
        total=0
        for j in range(2*subdivisions):
            residues=[((2*j+1)*n)%den for n in [1,2*B-1,2,2*B]]
            a,c,e,h0=[s*(den-s) for s in residues]
            lower=a+c-e-h0-(2*B+1)*den**2//(2*subdivisions)
            if lower<=0:
                continue
            for period in range(24):
                numerator=2*period*subdivisions+j+1
                weight=int(scale*(subdivisions/numerator)**(7/3))
                while weight**3*numerator**7 > scale**3*subdivisions**7:
                    weight-=1
                total+=lower*weight
        lower_gain=Fraction(total,den**2*subdivisions*scale)
        rounded_bound=Fraction("1.53725" if b==1 else "1.56581")
        # The common prefactor is (2/9)*(4*pi/3)^(1/3), with pi<355/113.
        upper_cubed=Fraction(2,9)**3*Fraction(4,3)*Fraction(355,113)*(F_upper-lower_gain/(1+b**4))**3
        if upper_cubed>=rounded_bound**3:
            raise ArithmeticError("rounded overlap bound did not enclose the rational upper estimate")
        radius_distance=brentq(lambda d:(1+b-d)**2*(d*d+2*d*(1+b)-3*(b-1)**2)
                               /(16*d)-.5, max(b-1, 1e-9), b+1)
        # Independent averaged interval lengths for a common random slab projector.
        t1=.94
        avg=np.zeros(2)
        phases=(np.arange(8192)+.5)/8192
        for i,(left,length) in enumerate([(0.,t1),(.5*t1,B*t1)]):
            first=int(np.floor(left))-1
            ks=np.arange(first,int(np.ceil(left+length))+1)
            pos=ks[None,:]+phases[:,None]
            segments=np.maximum(0.,np.minimum(left+length,pos+1)-np.maximum(left,pos))
            avg[i]=np.sum(segments**2)/len(phases)
        lengths=np.array([t1,B*t1])
        expected=np.where(lengths<1,lengths**2-lengths**3/3,lengths-1/3)
        # Explicit equality witness at Q=1 (including a complement to make a projection).
        C=np.diag([.5]+[0.]*B)
        L=C.copy()
        R=np.diag([0.]+[1.]*(B-1)+[.5])
        observed=np.trace((C+L)@(C+L))+np.trace((C+R)@(C+R))
        out[str(b)]=dict(ball_radius_ratio=b, distance_over_R=radius_distance,
                         old=ball, gain_integral=gain, upper_quadrature=ball-coeff*gain/(1+b**4),
                         upper_elementary=ball-coeff*guaranteed/(1+b**4),
                         certified_gain_rational=str(lower_gain),
                         certified_upper_decimal=float(rounded_bound),
                         upper_from_rational_gain=ball-coeff*float(lower_gain)/(1+b**4),
                         exact_method_floor=.9*volume**(1/3),
                         integer_pair_sharp_value=observed,slab_average_max_error=np.max(abs(avg-expected)))
    return out
