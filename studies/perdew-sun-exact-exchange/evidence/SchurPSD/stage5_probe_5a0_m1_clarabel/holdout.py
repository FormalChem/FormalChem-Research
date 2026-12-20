"""Rebuild unwhitened Gram products, evaluate by scalar polynomial expansion.
The repair and evaluation grids have separate offsets and separate angle meshes."""
from dual_probe import *
import numba as nb
from search import modulation
from math import exp,expm1
@nb.njit
def radial(t,u,p,y,E,Y,alpha,L):
    m=len(p);n=len(y);a=np.empty(m*m+2*m);pol=np.zeros((len(a),9));idx=0
    for i in range(m):
        for side in range(2):
            a[idx]=p[i] if side==0 else p[i]*t*t
            for h in range(5):
                ii=1+5*i+h
                val=E[ii,0] if side==0 else E[0,ii]
                for q in range(h+1):pol[idx,q]+=val*L[h,q]
            idx+=1
        for j in range(m):
            b=p[j]*t*t;s=p[i]*b/(p[i]+b);a[idx]=s
            for h in range(5):
                for l in range(5):
                    val=E[1+5*i+h,1+5*j+l]*(s/p[i])**h*(s/b)**l
                    for q in range(h+l+1):pol[idx,q]+=val*L[h+l,q]
            idx+=1
    for i in range(len(a)):
        pol[i]*=(a[i]/np.pi)**1.5
    f=np.zeros(2*n);rates=np.empty(2*n);near=np.empty((n*n,3));c=0
    for i in range(n):
        rates[i]=y[i];rates[n+i]=y[i]*t
        f[i]+=y[i]**2*Y[i+1,0];f[n+i]+=(y[i]*t)**2*Y[0,i+1]
        for j in range(n):
            b=y[j]*t;w=Y[i+1,j+1]*(y[i]*b)**2/(y[i]+b)
            if abs(b-y[i])>1e-4*min(b,y[i]):
                f[i]+=w/(b-y[i]);f[n+j]-=w/(b-y[i])
            else:
                near[c,0]=min(y[i],b);near[c,1]=abs(y[i]-b);near[c,2]=w;c+=1
    out=np.empty(len(u))
    for l in range(len(u)):
        r=u[l];g=0.;z=0.
        for i in range(len(a)):
            x=a[i]*r*r
            if x>110:continue
            F=pol[i,8]
            for q in range(7,-1,-1):F=pol[i,q]+x*F
            g+=F*exp(-x)
        for i in range(2*n):z+=f[i]*exp(-rates[i]*r)
        for i in range(c):
            gap=near[i,1]
            z+=near[i,2]*exp(-near[i,0]*r)*(r if gap==0 else -expm1(-gap*r)/gap)
        out[l]=t*t*(t*(1.-alpha*(1+t)*r)+2.*(r*g+z/(4*np.pi)))
    return out
def unroll(z):
    ar=Archive();k=z['k'];X=z['X'];n=len(k);h=np.r_[X[1:n],0.];alpha=X[0];d=1+5*len(ar.p)
    i2=np.r_[0,(1+5*np.arange(len(ar.p))[:,None]+np.arange(3)).ravel()]
    grams={}
    def add(i,mode,q):
        if i==0:
            m=np.zeros((d,d),complex);m[np.ix_(i2,i2)]=q;q=m
        j=(i==2,mode);grams[j]=grams.get(j,0)+q
    for (kind,mode,Q),w in zip(ar.a,X[n:]):add(0 if kind=='E' else 2,mode,Q*w)
    for i,s in enumerate('012'):
        W=z['W'+s]
        for j,v,w in zip(z['ids'+s],z['v'+s],z['w'+s]):
            V=W@v;add(i,'cos'+str(float(z['omega'][j])),np.outer(V.conj(),V)*w)
    cost=sum(Q[0,0].real for Q in grams.values())+alpha+hat_cost(k)@h[:-1]
    L=np.zeros((9,9));L[0,0]=1;L[1,:2]=[1.5,-1]
    for i in range(1,8):
        L[i+1]=(2*i+1.5)*L[i]-i*(i+.5)*L[i-1];L[i+1,1:]-=L[i,:-1]
    def calc(ts,u):
        out=np.empty((len(ts),len(u)))
        for l,t in enumerate(ts):
            E=np.zeros((d,d));Y=np.zeros((1+len(ar.y),1+len(ar.y)))
            for (is_y,mode),Q in grams.items():
                mult=np.exp(1j*float(mode[3:])*np.log(t)) if mode.startswith('cos') else modulation(mode,t)
                A=Y if is_y else E; A+=(Q*mult).real
            out[l]=radial(t,u,ar.p,ar.y,E,Y,alpha,L)-np.interp(u,k,h,right=0.)-t**6*np.interp(t*u,k,h,right=0.)
        return out
    return cost,k,h,alpha,calc
def peak(r,t,u):
    i,j=np.unravel_index(np.argmax(r),r.shape)
    return dict(grid=list(r.shape),signed_max=r[i,j],positive_max=max(0.,r[i,j]),theta=t[i],u=u[j])
def run(name):
    start=time.monotonic()
    z=np.load(name+'.npz')
    data=dict(z)
    cost,k,h,alpha,calc=unroll(data)
    tt,uu=mesh(k)
    tr=calc(tt,uu)
    info=dict(training=peak(tr,tt,uu),objective=cost,rays=[len(data['w'+s]) for s in '012'],knots=len(k))
    print(name,info,flush=True)
    t=np.unique(np.r_[np.geomspace(1e-11,.04,221),np.linspace(.04,.30,451),np.linspace(.30,1.,735),.99999,.9999])
    u=np.r_[(k[:-1,None]+np.arange(8)/8*np.diff(k)[:,None]).ravel(),k[-1]]
    rr=calc(t,u)
    print('repair',peak(rr,t,u),time.monotonic()-start,flush=True)
    mx=np.maximum(0.,rr.max(axis=0))
    lifts=np.maximum(mx[:-1],mx[1:]).reshape(-1,8).max(axis=1)
    add=np.maximum(np.r_[0,lifts],np.r_[lifts,0])*1.2
    add+=2.e-12*np.clip((96-k)/32,0,1)+1.8e-5*np.clip((.15-k)/.10,0,1)+1.6e-6*np.clip((.63-k)/.35,0,1)+2.2e-7*np.clip((1.85-k)/.45,0,1)
    # Flat positive floor through u=512, affine taper to zero at 1024.
    # The Hermitian Yukawa contact can change sign at very small theta.
    kk=np.r_[k,512.,1024.];add=np.r_[add,0.,0.]
    add[:-1]+=2e-16
    delta=4e-6
    def correction(ts,us):
        return np.interp(us,kk,add,right=0.)+ts[:,None]**6*np.interp(ts[:,None]*us,kk,add,right=0.)+delta*ts[:,None]**3*(1+ts[:,None])*us
    ts=np.unique(np.r_[np.geomspace(2.32e-10,.007,99),np.geomspace(.0071,.03731,73),np.linspace(.03761,.12631,163),np.linspace(.12583,.99978,451),np.linspace(.195731,.243761,95),.99999937,1.])
    us=np.r_[0.,(k[:-1,None]+(np.arange(5)+.3827)/5*np.diff(k)[:,None]).ravel(),np.geomspace(96.91,1.e5,21)]
    q=calc(ts,us)
    inc=hat_cost(kk)@add[:-1]
    ts2=np.unique(np.r_[np.geomspace(1e-16,.0121,198),np.linspace(.01213,.999937,657),.9999991,1.])
    us2=np.r_[0.,(k[:-1,None]+(np.arange(6)+.7219)/6*np.diff(k)[:,None]).ravel(),np.geomspace(96.17,1e6,69)]
    q2=calc(ts2,us2)
    info.update(secondary_raw=peak(q2,ts2,us2),secondary_repaired=peak(q2-correction(ts2,us2),ts2,us2),repaired_knots=len(kk),repair=peak(rr,t,u),repair_post=peak(rr-correction(t,u),t,u),holdout_raw=peak(q,ts,us),holdout_repaired=peak(q-correction(ts,us),ts,us),hat_increment=inc,alpha_increment=delta,repaired_objective=cost+inc+delta,seconds=time.monotonic()-start)
    np.savez(name+'_lift.npz',add=add,k=kk,original_k=k,h=np.r_[h,0.,0.]+add,alpha=alpha+delta,**{key:v for key,v in data.items() if key!='k'})
    Path(name+'_holdout.json').write_text(json.dumps(info,indent=2,allow_nan=False))
    print(info,flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:run(name)
