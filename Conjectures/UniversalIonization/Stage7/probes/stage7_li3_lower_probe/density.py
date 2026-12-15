"""Trace-one marginal of the pair ground state, projected onto a radial orbital."""
from multi_fit import *
from math import factorial as fact

def contraction(P,u):
    # y-radius is s, x-radius r. (r+s)^i (r-s)^j |x-y|^k.
    # A0 = ((r+s)^(k+2)-|r-s|^(k+2))/(2*r*s*(k+2)).
    out=defaultdict(Q)
    for a,p in P.items():
        poly=defaultdict(Q)
        for (i,j,k),v in p.items():
            for l in range(i+1):
                for m in range(j+1):
                    c=v*comb(i,l)*comb(j,m)*(-1)**m/(2*(k+2))
                    for t in range(k+3):
                        R=i+j-l-m+k+1-t
                        S=l+m+t+1
                        poly[R,S,0]+=c*comb(k+2,t)*(1-(-1)**t)
                        poly[R,S,1]+=c*comb(k+2,t)*((-1)**t-(-1)**(k+2-t))
        for (i,j,tail),v in poly.items():
            if not v:continue
            for (m,z),w in u.items():
                n=j+m
                c=v*w*fact(n)/(a+z)**(n+1)
                if not tail:out[i,a]+=c
                else:
                    for l in range(n+1):out[i+l,2*a+z]+=c*(a+z)**l/fact(l)
    assert all(i>=-1 or not v for (i,z),v in out.items())
    return {k:v for k,v in out.items() if v}

def inner(u,v,n=0):
    return sum(x*y*fact(i+j+n+2)/(a+b)**(i+j+n+3) for (i,a),x in u.items()
               for (j,b),y in v.items())

def orbital(P):
    zetas=[Q(2),Q(5,2),Q(3),Q(4),Q(6),Q(9)]
    basis=[{(0,a):Q(1)} for a in zetas]
    S=np.array([[float(inner(x,y)) for x in basis] for y in basis])
    cols=[contraction(P,x) for x in basis]
    M=np.array([[float(inner(c,y)) for c in cols] for y in basis])
    assert np.array_equal(M,M.T)
    c=eigh(M,S)[1][:,-1]
    return {(0,a):Q(round(t/c.sum()*10**8),10**8) for a,t in zip(zetas,c)}

def inspect(P):
    E,var,N,m2,m4=metrics(P)
    p=orbital(P)
    c=contraction(P,p)
    s=inner(p,p)
    sq=inner(c,c)/(N/16*s)
    cp2=inner(c,p)**2/(N/16*s*s)
    print('orb',list(map(float,p.values())),float(inner(p,p,2)/s),float(inner(p,p,4)/s))
    print('core',*[float(x) for x in (E,var,m2,m4,sq,cp2)],float(sq-cp2)**.5,flush=True)
    return p
if __name__=='__main__':
    inspect(fit_groups(CONFIG))

FINE=[(Q(9,4),7),(Q(3),8),(Q(9,2),6),(Q(8),4),(Q(16),3),(Q(40),3),(Q(120),2)]

def certified(saved=None,bare=False):
    from radial_cert import ORBITAL,Z
    if saved is None:
        P=fit_groups(FINE)
    else:
        ctx.prec=256
        P=defaultdict(dict)
        for a,i,j,k,x in saved:
            assert Q(a)>0 and min(i,j,k)>=0 and j%2==0
            P[Q(a)][i,j,k]=Q(x)
    E,var,N,m2,m4=metrics(P)
    # Freeze the six coefficients after the proposal. No eigenvector
    # computation participates in their certification.
    p={(0,a):Q(t,10**8) for a,t in zip(Z,ORBITAL)}
    c=contraction(P,p); s=inner(p,p)
    sq=inner(c,c)/(N/16*s)
    cp2=inner(c,p)**2/(N/16*s*s)
    beta=-Q(45,8) if bare else -Q(5145888,10**6)
    assert N>0 and E<beta and 0<var and 0<cp2<=sq<=1
    floor=E-var/(beta-E)
    raw_pp=sum(hy.integrate(hy.mul(poly,hy.D),(a+3)/2) for a,poly in P.items())**2
    pp=raw_pp/(N*hy.integrate(hy.D,Q(3)))
    # Normalized weak eigenfunction chosen in phase. The spatial gap holds
    # also on the entire pair space by the triplet comparison.
    def root(x):
        return Q(isqrt(int(x*10**30))+1,10**15)
    dist=root(2*(1-(1-(E-floor)/(beta-floor)/(1+Q(999,1000)))))
    assert (E-floor)/(beta-floor)<1-Q(999,1000)**2
    # Gap with r Phi and r² Phi: beta-E times variance <= Dirichlet cost.
    # M2 <= m2 + dist*(sqrt(m4)+sqrt(M2²+2*M2/gap)).
    gap=beta-E
    M2=Q(4473,10000) if bare else Q(448,1000)
    assert dist<1 and M2>m2+dist*(root(m4)+M2+1/gap)
    M4=M2*M2+2*M2/gap
    # First and second powers can be cut off by min(r,R), then R -> infinity.
    # The first moment is finite from a uniform variance bound and an inner
    # ball of positive mass. The fourth then follows from the second.
    # gamma = |chi><chi| + sigma, chi = Phi p, p normalized.
    # |<pp,Phi>| >= sqrt(cp2)*cos - sqrt(1-cp2)*sin.
    good=1-dist**2/2
    def overlap(t):
        a=1/root(1/t)*good-root(1-t)*dist
        assert a>0
        return a*a
    q=1-overlap(cp2)
    pp_bound=overlap(pp)
    eps=dist+root(sq-cp2)
    p2=inner(p,p,2)/s; p4=inner(p,p,4)/s
    # chi ~ sqrt(cp2)*p. The remaining second moment is nonnegative.
    m=M2-cp2*p2+2*eps*root(p4)
    # t=4/11. For d_b=d/(1+d/5), |d_b-t|² <= t² + 1/3 d².
    # HS for sigma uses int int rho(x)rho(y)|x-y|² = 2*q*m.
    t=Q(4,11)
    # (1+d/5)^2/3 -1 + 2*t*(1+d/5)/d >= 0
    # after multiplying by d a cubic, certify via its tangent convex terms
    A=2*t/5+Q(1,3)-1
    assert A*A<4*2*t*Q(2,15)
    assert m>0 and q>0
    k=(5-t)*(2*eps+abs(cp2-Q(9967237,10**7)))+root(t*t*q*q+Q(2,3)*q*m)
    print('density',*[float(z) for z in (floor,dist,M2,M4,sq,cp2,q,eps,m,k)],flush=True)
    print('p',list(map(float,p.values())),flush=True)
    return dict(exponents=[[str(a),d] for a,d in FINE],
                trial=[[str(a),*m,str(x)] for a,poly in P.items() for m,x in poly.items()],
                electron_orbital=[[i,str(a),str(x)] for (i,a),x in p.items()],
                norm=s,E=E,variance_upper=var,lower=floor,squared_overlap=cp2,
                distance=dist,M2=M2,M4=M4,sigma_trace=q,sigma_r2=m,
                chi_error=eps,HS_error=k,pp_lower=pp_bound,trial_pp=pp,projected_norm_sq=sq,
                trial_m2=m2,trial_m4=m4,trial_reduced_norm=N,separator=beta)
