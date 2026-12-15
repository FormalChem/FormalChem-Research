"""Independent 192-bit evaluation of the signed reduced kernel."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from flint import arb, acb, acb_mat, arb_mat, ctx
from certify_laguerre import strict, require


def Q(q):
    return arb(str(F(q)))


def phase(mode,t):
    if mode=='base':
        return acb(1)
    r = Q(mode[3:])
    if mode.startswith('gau'):
        return acb((-r*t.log()**2).exp())
    return acb(0,r*t.log()).exp()


def adjoint(M):
    return M.conjugate().transpose()


def laguerre(z,d):
    a = [arb(1),arb(1.5)-z]
    for j in range(1,d):
        a.append((2*j+1.5-z)*a[-1]-j*(j+0.5)*a[-2])
    return a


class Kernel:
    def __init__(self,z):
        self.z=z
        self.k,self.h=[list(map(F,z[q])) for q in ('knots','h')]
        self.p,self.y=[[Q(a) for a in z[key]] for key in ('p','y')]
        self.d=len(z['orders'])
        self.alpha=Q(z['alpha'])
        self.blocks=[]
        for b in z['blocks']:
            V=acb_mat([[acb(Q(x),Q(y)) for x,y in zip(r,i,strict=True)]
                       for r,i in zip(b['factors'],b['imag'],strict=True)])
            H=adjoint(V)*V
            self.blocks.append((b['kind'],b['mod'],V,H,H.real,H.imag))

    def matrices(self,t):
        n=1+len(self.p)*self.d
        m=1+len(self.y)
        E,Y=arb_mat(n,n),arb_mat(m,m)
        for kind,mode,_,_,R,J in self.blocks:
            f=phase(mode,t)
            G=R*f.real-J*f.imag
            if kind=='E':
                E+=G
            else:
                Y+=G
        return E,Y

    def hat(self,x):
        # Exact interpolation at the two dyadic endpoints. Include every
        # internal knot, even if the ball straddles the support boundary.
        def one(q):
            if q>=self.k[-1]:
                return F(0)
            j=bisect_right(self.k,q)-1
            return self.h[j]+(self.h[j+1]-self.h[j])*(q-self.k[j])/(self.k[j+1]-self.k[j])
        l=max(F(0),F(str(x.lower().fmpq())))
        r=F(str(x.upper().fmpq()))
        vals=[one(l),one(r),*self.h[bisect_left(self.k,l):bisect_right(self.k,r)]]
        return Q(min(vals)).union(Q(max(vals)))

    def slice(self,t):
        # Regroup by total moment. The polynomials are evaluated by the
        # three-term recurrence, independently of the C++ monomial array.
        E,Y=self.matrices(t)
        pi=arb.pi()
        d=self.d
        terms=[]
        def term(s,coeff):
            r=s/pi
            terms.append((s,r*r.sqrt(),coeff))
        for i,a in enumerate(self.p):
            A=1+i*d
            term(a,[E[A+j,0] for j in range(d)])
            term(a*t*t,[E[0,A+j] for j in range(d)])
            for j,q in enumerate(self.p):
                b=q*t*t
                s=a*b/(a+b)
                coeff=[arb(0)]*(2*d-1)
                ap=[(s/a)**l for l in range(d)]
                bp=[(s/b)**m for m in range(d)]
                for l in range(d):
                    for m in range(d):
                        coeff[l+m]+=E[A+l,1+j*d+m]*ap[l]*bp[m]
                term(s,coeff)
        yterms=[]
        for i,a in enumerate(self.y):
            for j,q in enumerate(self.y):
                b=q*t
                yterms.append((i,j,a,b,Y[i+1,j+1]*(a*b)**2/(a+b)))

        def at(u):
            g=arb(0)
            for s,w,coeff in terms:
                x=s*u*u
                P=laguerre(x,len(coeff)-1)
                g+=w*(-x).exp()*sum(q*v for q,v in zip(coeff,P))
            v=arb(0)
            direct=[(-a*u).exp() for a in self.y]
            scaled=[(-a*t*u).exp() for a in self.y]
            for i,a in enumerate(self.y):
                v+=a*a*(Y[i+1,0]*direct[i]+Y[0,i+1]*t*t*scaled[i])
            for i,j,a,b,w in yterms:
                # dv = u integral_0^1 exp(-u*((1-v)a+v*b)) dv.
                # Convex hull bound works through b=a, for interval t,u too.
                if 0 in (a-b):
                    dv=u*direct[i].union(scaled[j])
                else:
                    dv=(scaled[j]-direct[i])/(a-b)
                v+=w*dv
            return u*g+v/(4*pi)
        return at

    def residual(self,t,u,at):
        return t*t*(t*(1-self.alpha*(1+t)*u)+2*at(u))-self.hat(u)-t**6*self.hat(t*u)


def audit(K):
    require(ctx.prec==192,'Arb precision')
    t=Q('1e-30')
    old=Kernel(strict('extreme_cert.json'))
    bad=old.residual(t,arb(1024),old.slice(t))
    require(bad>0 and bad.is_finite(),'expected positive probe residual')
    out=[]
    for n in [30,18,10]:
        t=Q(F(1,10**n))
        at=K.slice(t)
        for u in [128,1024,4096]:
            val=K.residual(t,arb(u),at)
            require(val<0 and val.is_finite(),(t,u,val))
            out.append(dict(theta='1e-'+str(n),u=u,residual=val.str(48)))
    print('Arb 192 bits, negative corners',len(out),'exported probe',bad.str(48),flush=True)
    return dict(bits=192,corners=out,positive_violations=0,
                exported_probe=dict(theta='1e-30',u=1024,residual=bad.str(48)))


def marginal_audit(K,samples):
    # Select the closest accepted polynomial upper bound to zero per
    # band in the conservative cover. Audit a dense tensor grid, including
    # full subcells where natural interval evaluation suffices. Where
    # dependency inflates the ball, narrow it around the same grid center.
    # Only C++ certifies the entire leaf, including between these probes.
    require(ctx.prec==192 and samples,'marginal input')
    nt,nu=4,16
    histogram={}
    worst=None
    for label,hi,a,b,c,d in samples:
        hi,a,b,c,d=(F(float.fromhex(x)) for x in (hi,a,b,c,d))
        b=min(F(1),b)
        require(hi<=0 and 0<a<b<=1 and 0<=c<d,'accepted box')
        dt,du=(b-a)/nt,(d-c)/nu
        for i in range(nt):
            tc=a+(F(1,2)+i)*dt
            pending=list(range(nu))
            for shift in (0,28,56,84):
                if not pending:
                    break
                rt,ru=dt/2**(shift+1),du/2**(shift+1)
                t=Q(tc-rt).union(Q(tc+rt))
                at=K.slice(t)
                for j in pending.copy():
                    uc=c+(F(1,2)+j)*du
                    u=Q(uc-ru).union(Q(uc+ru))
                    val=K.residual(t,u,at)
                    if val.is_finite() and val<0:
                        pending.remove(j)
                        histogram[str(shift)]=histogram.get(str(shift),0)+1
                        if worst is None or val.upper()>worst[0]:
                            worst=(val.upper(),label,tc,uc,shift)
            require(not pending,('unresolved marginal residual',label,i,pending))
    count=len(samples)*nt*nu
    require(sum(histogram.values())==count,'incomplete Arb grid')
    bound,label,t,u,shift=worst
    print('Arb 192 bits, marginal boxes',count,'max upper',bound.str(24),flush=True)
    return dict(bits=192,source='conservative',bands=len(samples),grid_per_leaf=[nt,nu],
                subcells=count,radius_fraction_of_half_width='2^(-shift)',
                accepted_by_shift=histogram,positive_violations=0,unresolved=0,
                worst_upper=bound.str(36),band=label,center=[str(t),str(u)],shift=shift)
