"""Numerical search only. All accepted coefficients are rechecked after rationalization."""
import argparse
import json
from pathlib import Path
from fractions import Fraction
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csr_matrix
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'm1_beyond'
sys.path.insert(0, str(SOURCE))
from push_mellin_mod_to_limit import laguerre_half_fact, hermite_kernel_elem
warnings.filterwarnings('ignore', category=OptimizeWarning, message='Unrecognized options.*')


def rational(x, bits):
    q = Fraction(round(float(x)*2**bits), 2**bits)
    return f'{q.numerator}/{q.denominator}'


def design(p, y, t, u):
    """Ordered Fourier-product kernels after dividing the residual by theta^2."""
    n = len(t)
    d = 3*len(p)+1
    e = np.zeros((d,d,n))
    for i,p1 in enumerate(p):
        z=p1*u*u
        z2=z*t*t
        for m in range(3):
            g=lambda z: np.exp(-z)*laguerre_half_fact(m,z)
            e[0,1+3*i+m]=u*(p1/np.pi)**1.5*(g(z)+t**3*g(z2))
        for j,p2 in enumerate(p):
            q=p2*t*t
            s=p1*q/(p1+q)
            z=s*u*u
            basic=2*u*(s/np.pi)**1.5*np.exp(-z)
            for deg in range(5):
                v=basic*laguerre_half_fact(deg,z)
                for m in range(max(0,deg-2),min(2,deg)+1):
                    l=deg-m
                    e[1+3*i+m,1+3*j+l]=v*(s/p1)**m*(s/q)**l
    e[1:,0]=e[0,1:]
    nE=np.r_[1,[hermite_kernel_elem(a,m,a,m,1.,np.array(0.))**.5 for a in p for m in range(3)]]
    e /= (nE[:,None]*nE)[...,None]
    d = len(y)+1
    k = np.zeros((d,d,n))
    for i,a in enumerate(y):
        k[0,1+i]=a*a/(4*np.pi)*(np.exp(-a*u)+t*t*np.exp(-a*t*u))
        for j,b in enumerate(y):
            bt=b*t
            diff=abs(bt-a)
            v=np.full(n,1.)
            mask=diff*u>1e-12
            z=diff[mask]*u[mask]
            v[mask]=-np.expm1(-z)/z
            k[1+i,1+j]=2*a*a*bt*bt/(4*np.pi*(a+bt))*u*v*np.exp(-np.minimum(a,bt)*u)
    k[1:,0]=k[0,1:]
    nY=np.r_[1,(y**3/(8*np.pi))**.5]
    k/=(nY[:,None]*nY)[...,None]
    return [e.reshape(e.shape[0]**2,n),k.reshape(d*d,n)],[nE,nY]


def modulation(name,t):
    if name=='base': return np.ones_like(t)
    k=float(name[3:])
    return np.cos(k*np.log(t)) if name.startswith('cos') else np.exp(-k*np.log(t)**2)


def hats(u,k):
    mat=np.zeros((len(u),len(k)))
    r=np.arange(len(u))[u<k[-1]]
    i=np.searchsorted(k,u[r],side='right')-1
    f=(u[r]-k[i])/(k[i+1]-k[i])
    mat[r,i]=1-f
    mat[r,i+1]=f
    return mat


def build():
    z=np.load(SOURCE/'mellin_mod_converged.npz')
    p=np.geomspace(.05,800.,13)
    y=np.geomspace(.15,500.,13)
    modes=list(z['mod_names'])
    # Tiny theta and long distances are needed for the Delta cross terms.
    k=np.unique(np.r_[0,np.geomspace(.0001,.05,24),np.linspace(.05,.35,31),
                       np.linspace(.35,1.65,56),np.geomspace(1.65,12.,22),20,32,48,64,96])
    k=np.array([round(v*2**32)/2**32 for v in k])
    ts=np.unique(np.r_[np.geomspace(.00005,.2,42),
                       np.linspace(.2,1,141)])
    us=np.unique(np.r_[k,k[:-1]+.5*np.diff(k)])
    tt,uu=np.broadcast_arrays(ts[:,None],us)
    t,u=tt.ravel(),uu.ravel()
    # Bound coefficients near theta=0 while retaining the correct inequality.
    scale=np.maximum(t*t,.002)
    base=np.column_stack([-t**3*(1+t)*u,-hats(u,k)[:,:-1]-t[:,None]**6*hats(t*u,k)[:,:-1]])/scale[:,None]
    rhs=-t**3/scale
    hc=np.zeros_like(k)
    hc[:-1]+=4*np.pi*np.diff(k)*(2*k[:-1]+k[1:])/6
    hc[1:]+=4*np.pi*np.diff(k)*(k[:-1]+2*k[1:])/6
    rays=[]
    for b,key in enumerate(['ME_by_m','MY_by_m']):
        for j,M in enumerate(z[key]):
            vals,V=np.linalg.eigh(M)
            rays.extend((b,j,v) for val,v in zip(vals,V.T) if val>1e-12)
    oldp,oldy=z["p_even"],z["a_yuk"]
    allp,ally=np.r_[oldp,p],np.r_[oldy,y]
    # Least squares in the radial Fourier L2 norm, independently of the contact term.
    enorm=lambda v,m:hermite_kernel_elem(v,m,v,m,1.,np.array(0.))**.5
    ep=[(v,m) for v in allp for m in range(3)]
    em=np.array([[hermite_kernel_elem(v,m,w,l,1.,np.array(0.))/(enorm(v,m)*enorm(w,l)) for w,l in ep] for v,m in ep])
    ym=2*np.sqrt(ally[:,None]*ally)/(ally[:,None]+ally)
    transforms=[np.linalg.lstsq(M[n:,n:],M[n:,:n],rcond=2e-13)[0] for M,n in [(em,3*len(oldp)),(ym,len(oldy))]]
    rays=[(b,j,np.r_[v[0],transforms[b]@v[1:]]) for b,j,v in rays]
    mods=[modulation(m,t)*t*t/scale for m in modes]
    def evalrays(rays):
        out=np.zeros((len(rays),len(t)))
        for start in range(0,len(t),480):
            sl=slice(start,start+480)
            tensors,norm=design(p,y,t[sl],u[sl])
            for b,M in enumerate(tensors):
                ids=[i for i,(kind,j,v) in enumerate(rays) if kind==b]
                if ids:
                    V=np.array([np.outer(rays[i][2],rays[i][2]).ravel() for i in ids])
                    out[ids,sl]=(V@M)*np.array([mods[rays[i][1]][sl] for i in ids])
        return list(out),norm
    columns,norm=evalrays(rays)
    active=np.arange(0,len(t),max(1,len(t)//1800))
    mat=np.column_stack([base,*columns])
    costs=np.r_[1,hc[:-1],[v[0]**2 for b,j,v in rays]]
    for ex in range(150):
        sol=linprog(costs,A_ub=csr_matrix(mat[active]),b_ub=rhs[active],bounds=(0,None),
                    options=dict(threads=1,primal_feasibility_tolerance=2e-9,dual_feasibility_tolerance=1e-9))
        if not sol.success: raise RuntimeError(sol.message)
        res=mat@sol.x-rhs
        bad=np.flatnonzero(res>2e-7)
        if not len(bad):break
        active=np.unique(np.r_[active,bad[np.argsort(res[bad])[-240:]],bad[np.linspace(0,len(bad)-1,min(160,len(bad))).astype(int)]])
    else: raise RuntimeError('row exchange')
    weights=sol.x[len(k):]
    print('sampled LP objective',sol.fun,'rays',len(rays),flush=True)
    blocks=[]
    for b in (0,1):
        for j,mode in enumerate(modes):
            factors=[[rational(val,39) for val in v*np.sqrt(w)/norm[b]] for (bb,jj,v),w in zip(rays,weights) if w>1e-13 and (bb,jj)==(b,j)]
            if factors:
                v=Fraction(0 if mode=='base' else mode[3:])
                blocks.append(dict(kind=['E','Y'][b],mod=mode,parameter=f'{v.numerator}/{v.denominator}',factors=factors))
    # The buffer is separate from the numerical LP. The continuum checker determines feasibility.
    h=np.r_[sol.x[1:len(k)],0.]+2e-7*np.clip((2-k)/.4,0,1)+1.3e-4*np.clip((.15-k)/.1,0,1)+2e-12*np.clip((96-k)/32,0,1)
    cert=dict(alpha=rational(sol.x[0]+1.7e-5,40),knots=[rational(v,32) for v in k],
              h=[rational(v,48) for v in h],p=[rational(v,35) for v in p],
              orders=['0/1','1/1','2/1'],y=[rational(v,35) for v in y],blocks=blocks)
    return cert


def repair(z):
    arr=lambda k:np.array([float(Fraction(x)) for x in z[k]])
    p,y,k,h=[arr(s) for s in ('p','y','knots','h')]
    a=float(Fraction(z['alpha']))
    blocks=[(b['kind'],b['mod'],v.T@v) for b in z['blocks'] for v in [np.array([[float(Fraction(x)) for x in row] for row in b['factors']])]]
    us=np.unique(np.concatenate([k,np.geomspace(.000001,.15,100)]+[k[:-1]+f*np.diff(k) for f in np.arange(1,14)/14]))
    ts=np.unique(np.r_[np.geomspace(1e-7,.18,200),np.linspace(.025,.25,330),np.linspace(.18,1,320),1.])
    worst=np.zeros(len(us))-np.inf
    for t in ts:
        E=sum(modulation(name,t)*M for kind,name,M in blocks if kind=='E')
        Y=sum(modulation(name,t)*M for kind,name,M in blocks if kind=='Y')
        def ep(v,m):return np.exp(-v)*laguerre_half_fact(m,v)
        center=np.zeros_like(us)
        for i,pi in enumerate(p):
            x=pi*us**2
            for m in range(3):
                center+=E[0,1+3*i+m]*(pi/np.pi)**1.5*(ep(x,m)+t**3*ep(x*t*t,m))
        q=p[None,:]*t*t
        s=p[:,None]*q/(p[:,None]+q)
        x=s[:,:,None]*us**2
        pref=(s/np.pi)**1.5
        for deg in range(5):
            c=sum(E[1+i::3,1+deg-i::3]*(s/p[:,None])**i*(s/q)**(deg-i) for i in range(max(0,deg-2),min(2,deg)+1))
            center+=((pref*c).ravel()@ep(x,deg).reshape(len(p)**2,-1))
        K=us*center
        for i,ai in enumerate(y):
            K+=Y[0,1+i]*ai**2/(4*np.pi)*(np.exp(-ai*us)+t*t*np.exp(-ai*t*us))
            bt=y*t
            d=abs(bt-ai)
            x=d[:,None]*us
            v=np.divide(-np.expm1(-x),x,where=x!=0,out=np.ones_like(x))
            K+=(Y[i+1,1:]*ai**2*bt**2/(4*np.pi*(ai+bt)))@(us*v*np.exp(-np.minimum(bt,ai)[:,None]*us))
        res=t*t*(t*(1-a*(1+t)*us)+2*K)-np.interp(us,k,h)-t**6*np.interp(t*us,k,h)
        worst=np.maximum(worst,res)
    extra=np.zeros_like(h)
    for i in range(len(k)-1):
        mx=max(worst[(us>=k[i])&(us<=k[i+1])])
        extra[i:i+2]=np.maximum(extra[i:i+2],max(0,mx)*1.25)
    def cost(h):return 4*np.pi*np.sum(np.diff(k)*(h[:-1]*(2*k[:-1]+k[1:])+h[1:]*(k[:-1]+2*k[1:]))/6)
    # Margin for theta interpolation, especially near the moving short-range hats.
    extra+=2.3e-4*np.clip((.18-k)/.12,0,1)+7e-6*np.clip((.68-k)/.24,0,1)+1.1e-6*np.clip((2.-k)/.45,0,1)
    extra[-1]=0.
    h+=extra
    z['h']=[rational(x,48) for x in h]
    # Keep the repaired hats fixed when tightening alpha for the continuum check.
    alpha = Fraction(z['alpha']) - Fraction(1, 2**21)
    z['alpha'] = str(alpha)
    print('worst sampled residual',max(worst),us[np.argmax(worst)],'repair cost',cost(extra),'C',float(alpha)+sum(M[0,0] for _,_,M in blocks)+cost(h),flush=True)


    return z


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=HERE/'m1_mellin_certificate.json')
    path=parser.parse_args().output
    candidate=repair(build())
    c0=sum(Fraction(row[0])**2 for b in candidate['blocks'] for row in b['factors'])
    candidate['c0']=f'{c0.numerator}/{c0.denominator}'
    path.write_text(json.dumps(candidate,separators=(',',':'))+'\n')
