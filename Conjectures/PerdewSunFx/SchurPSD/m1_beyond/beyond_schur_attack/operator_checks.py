"""Ball-compressed spectrum and physical 1-RDM sanity checks; deterministic Sobol seeds."""
import json
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.special import spherical_jn
from scipy.stats import qmc
from bathtub import B, ZERO, lane, radial, cells
OUT=Path(__file__).resolve().parent
def sphere(p):
    cs=2*p[:,0]-1; sn=np.sqrt(1-cs**2); angle=2*np.pi*p[:,1]
    return np.stack([sn*np.cos(angle),sn*np.sin(angle),cs],axis=1)
def occupation(q):
    q=np.maximum(q,0)
    return np.floor(q)+(q%1)**2

class Radial:
    def __init__(self,kind,par=None):
        r,d,m=radial(2048,kind,par)
        edges=np.linspace(0,1,len(r)+1)
        d=d*(sum(m)/(B*(d@np.diff(edges**3))))
        self.d=d;self.edges=edges
        self.prefix={k:np.r_[0,np.cumsum(d*np.diff(edges**(k+1))/(k+1))] for k in [1,2,3]}
        self.N=4*np.pi*self.prefix[2][-1]
        self.I=B*(np.diff(edges**3)@d**(4/3))
        self.cdf=self.prefix[2]/self.prefix[2][-1]
        self.scale=(self.N/self.I)/B**(1/3)
        # Marginal of x_1 is 2*pi*int_|x_1|^1 rho(t)t dt.
        xx=np.linspace(-1,1,8193)
        marginal=2*np.pi*(self.prefix[1][-1]-self.moment(1,np.abs(xx)))
        self.xx=xx;self.tt=np.r_[0,np.cumsum((marginal[1:]+marginal[:-1])*np.diff(xx)/2)]
        self.tt/=self.tt[-1]
    def moment(self,k,x):
        x=np.clip(x,0,1);idx=np.minimum((x*len(self.d)).astype(int),len(self.d)-1)
        return self.prefix[k][idx]+self.d[idx]*(x**(k+1)-self.edges[idx]**(k+1))/(k+1)
    def point(self,u):
        r=np.interp(u[:,0],self.cdf,self.edges)
        return r[:,None]*sphere(u[:,1:3])
    def phase(self,x): return np.interp(x[:,0],self.xx,self.tt)
    def charge(self,z,R):
        d=np.linalg.norm(z,axis=1)
        lo=np.abs(R-d);hi=R+d
        delta={k:self.moment(k,hi)-self.moment(k,lo) for k in (1,2,3)}
        cap=np.pi/np.maximum(d,1e-30)*((R-d)*(R+d)*delta[1]+2*d*delta[2]-delta[3])
        return np.clip(4*np.pi*self.moment(2,np.maximum(0,R-d))+cap,0,self.N)

class Cubical:
    def __init__(self,n,p):
        coords,d,m=cells(n,p);self.n=n;self.h=2/n;self.d=d.reshape((n,)*3)
        self.N=sum(m);self.I=m@d**(1/3);self.scale=(self.N/self.I)/B**(1/3)
        self.centers=coords;self.cdf=np.cumsum(m)/self.N
        self.marg=np.r_[0,np.cumsum(m.reshape((n,)*3).sum(axis=(1,2)))/self.N]
        self.prefix=np.pad(np.cumsum(self.d,axis=2)*self.h,((0,0),(0,0),(1,0)))
    def point(self,u):
        i=np.minimum(np.searchsorted(self.cdf,u[:,0]),len(self.cdf)-1)
        return self.centers[i]+self.h*(u[:,1:4]-.5)
    def phase(self,x): return np.interp(x[:,0],np.linspace(-1,1,self.n+1),self.marg)
    def charge(self,z,R,sub=2):
        h=self.h
        small=R<1.6*h
        ans=np.empty(len(R))
        if np.any(small):
            samp=qmc.Sobol(3,scramble=True,seed=81).random_base2(7)
            v=samp[:,:1]**(1/3)*sphere(samp[:,1:])
            for idx in np.array_split(np.flatnonzero(small),max(1,sum(small)//256)):
                pts=z[idx,None,:]+R[idx,None,None]*v
                inside=(np.abs(pts)<1).all(axis=2)
                ix=np.clip(((pts+1)/h).astype(int),0,self.n-1)
                rho=self.d[ix[:,:,0],ix[:,:,1],ix[:,:,2]]*inside
                ans[idx]=B*R[idx]**3*rho.mean(axis=1)
        # Composite midpoint in x,y; exact piecewise integral along z.
        axis=(np.arange(self.n*sub)+.5)*h/sub-1
        xx,yy=np.meshgrid(axis,axis,indexing='ij')
        xx=xx.ravel();yy=yy.ravel()
        ii=((xx+1)/h).astype(int);jj=((yy+1)/h).astype(int)
        for idx in np.array_split(np.flatnonzero(~small),max(1,sum(~small)//100)):
            if not len(idx): continue
            xy=np.hypot(z[idx,0,None]-xx,z[idx,1,None]-yy)
            height=np.sqrt(np.maximum(0,(R[idx,None]-xy)*(R[idx,None]+xy)))
            def cum(zz):
                zz=np.clip((zz+1)/h,0,self.n)
                kk=np.minimum(zz.astype(int),self.n-1)
                return self.prefix[ii,jj,kk]+self.d[ii,jj,kk]*(zz-kk)*h
            ans[idx]=(h/sub)**2*(cum(z[idx,2,None]+height)-cum(z[idx,2,None]-height)).sum(axis=1)
        return np.clip(ans,0,self.N)
def orbital(t,N):
    ni=int(np.floor(N+1e-10));f=max(0,N-ni)
    s=np.remainder(t+.5,1)-.5
    exact=(ni*np.sinc(ni*s)/np.sinc(s))*np.exp(1j*np.pi*(ni-1)*s)
    return (exact+f*np.exp(2j*np.pi*ni*s))/N
def sample(d,pow,seed,sub=2):
    S=qmc.Sobol(10,scramble=True,seed=seed).random_base2(pow)
    x=d.point(S[:,:4]);y=d.point(S[:,4:8])
    dist=np.linalg.norm(x-y,axis=1)
    p=np.abs(orbital(d.phase(x)-d.phase(y),d.N))**2
    physical=d.N**2/(2*d.I)*np.mean(p/np.maximum(dist,1e-30))
    t=S[:,8];R=d.scale*t/(1-t)
    z=x+R[:,None]*S[:,4,None]**(1/3)*sphere(S[:,5:7])
    Q=d.charge(z,R,sub) if isinstance(d,Cubical) else d.charge(z,R)
    g=np.divide(occupation(Q),Q,out=np.zeros_like(Q),where=Q>0)
    bound=2*d.N/(3*d.I*d.scale)*np.mean(g/t**2)
    return [bound,physical]

def physical_triples(d,seed):
    rng=np.random.default_rng(seed);count=700
    out=[]
    for a,b,c in [(1.,1.,2.),(.8,1.,1.36),(1.,1.,1.),(.7,1.15,1.61)]:
        # Two vectors from vertex zero with lengths a,c and opposite edge b.
        cos=(a*a+c*c-b*b)/(2*a*c);sin=np.sqrt(max(0,1-cos*cos))
        x=d.point(rng.random((count,4)))
        e=sphere(rng.random((count,2)))
        f=rng.normal(size=e.shape);f-=e*(f*e).sum(axis=1)[:,None];f/=np.linalg.norm(f,axis=1)[:,None]
        scale=rng.uniform(.06,1.5,count)[:,None]*d.scale
        pts=[x,x+scale*a*e,x+scale*c*(cos*e+sin*f)]
        P=np.stack([d.phase(pos) for pos in pts],axis=1)
        G=orbital(P[:,:,None]-P[:,None,:],d.N)
        x1,y1,z1=[np.abs(G[:,j,k])**2 for j,k in [(0,1),(1,2),(0,2)]]
        out.append([float(min(np.linalg.eigvalsh(G)[:,0])),
                    float(np.min(1-x1-y1-z1+2*np.sqrt(x1*y1*z1)))])
    # Disjoint test functions proportional to sqrt(rho) on phase intervals.
    edges=[(.04,.22),(.28,.64),(.73,.97)]
    n=int(np.floor(d.N+1e-10));weights=np.r_[np.ones(n),max(0,d.N-n)]
    k=np.arange(n+1)
    V=np.stack([np.sqrt(b-a)*np.exp(1j*np.pi*k*(a+b))*np.sinc(k*(b-a)) for a,b in edges],axis=1)
    spec=np.linalg.eigvalsh(V.conj().T@(weights[:,None]*V))
    return {'shapes_min_gram_and_modulus_determinant':out,
            'compressed_spectrum':spec.tolist()}
def main():
    data=json.loads((OUT/'bathtub.json').read_text());adv=data['three_d_search']['parameters']
    results={'UEG_compression':float(-mp.mpf(9)/2*mp.zeta(mp.mpf(1)/3)*B**(4/3)/(6*np.pi)),
             'UEG_physical':.75*(6/np.pi)**(1/3),'target':data['target']}
    # Unit-ball density. |p|^{-1}(x,y)=1/(2 pi^2 |x-y|^2).
    # Exact HS integral with the near diagonal |x-y|<epsilon excised.
    eps=np.array([.1,.01,.001])
    hs=4/(3*np.pi**2)*(1/eps-.5-.75*np.log(2/eps)+(4-eps**2)/32)
    results['birman_schwinger_HS2_cutoff']=list(zip(eps.tolist(),hs.tolist()))
    kf=(6*np.pi**2)**(1/3)
    rr=np.random.default_rng(614).uniform(.01,2,(2500,3,3))
    delta=np.linalg.norm(rr[:,:,None,:]-rr[:,None,:,:],axis=3)*kf
    G=np.ones_like(delta);np.divide(3*spherical_jn(1,delta),delta,out=G,where=delta>0)
    results['UEG_gram_min']=np.linalg.eigvalsh(G).min()
    M=-ZERO**2*lane.sol(ZERO)[1]
    results['lane_exact']=.75*(4*np.pi)**(1/3)/M**(2/3)
    r,density,mass=radial(65536,'lane')
    v=.55/np.sqrt(1+r)
    variance=(mass@(v*v)-(mass@v)**2)/(2*(mass@density**(1/3)))
    results['lane_enclosed_radius_variance_ratio']=results['lane_exact']+variance
    for k,d in [('lane',Radial('lane')),('core_halo',Radial('core_halo')),('radial_layers',Radial('layers')),
                ('asymmetric_droplets',Cubical(12,'droplets')),('layers_3D',Cubical(12,'layers')),
                ('random_3D',Cubical(12,'random')),('adversarial_3D',Cubical(12,adv))]:
        val=physical_triples(d,27)
        val['N']=d.N; val['I']=d.I
        if k=='lane':
            # Enforce exact mass one, independent of a shell-normalization error.
            fac=1/d.N
            d.d*=fac;d.I*=fac**(4/3)
            for j in d.prefix: d.prefix[j]*=fac
            d.N=1.
            val=physical_triples(d,27);val['N']=1.;val['I']=d.I
            e=d.edges;d2=np.diff(e**2)/2
            enclosed=4*np.pi*d.prefix[2][:-1]
            hartree=4*np.pi*np.sum(d.d*(enclosed*d2+B*d.d*(np.diff(e**5)/5-e[:-1]**3*d2)))
            val['shell_exact_common_ratio']=hartree/d.I
        val['sobol_ball_majorant_and_physical']=[sample(d,14,s,sub) for s,sub in [(313,2),(941,3)]]
        results[k]=val
        print(k,val,flush=True)
        (OUT/'operators.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__': main()
