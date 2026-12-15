"""Independent finer Galerkin projections, including the contact row and small-frequency symbol."""
from pathlib import Path
import argparse
import numpy as np
from scipy.linalg import eigh
from scipy.special import roots_legendre
from smooth import Shells,Compression,shell_ft,HERE

def contact(d,x,o):
    ed=o.edges;a=ed[:-1];n=len(a)
    z,w=roots_legendre(10)
    k=(a[:,None]+(np.diff(ed)[:,None]*(1+z)/2)).ravel()
    B=np.zeros(len(k))
    xg=x[:-1].reshape(-1,d.nr)
    for j,(ss,ww,sc,row) in enumerate(zip(d.s,d.ws,d.scale,xg)):
        keep=row>1e-15
        if not np.any(keep):continue
        r=d.r[keep]; sig=d.sig[keep];row=row[keep]*sc
        f=shell_ft(k,r,sig)@row
        B+=np.dot(ww,np.exp(-2*ss))*f
        for s,v in zip(ss,ww):
            th=np.exp(-s)
            B+=v*th**5*(shell_ft(th*k,r,sig)@row)
    B+=2*x[-1]*(d.rate**2/(d.rate**2+k**2))**2
    norm=np.sqrt(np.diff(ed**3)/(6*np.pi**2))
    return o.g/norm*np.diff(ed)/(4*np.pi**2)*((B*k*k).reshape(n,-1)@w)


def stress(H,ed,oracle_vector):
    # All draws are genuine annular test functions. A complex phase modulates log k
    # at annulus centres (a step approximation). The fixed failing eigenvector is
    # perturbed independently, with deterministic RNG seed.
    rng=np.random.default_rng(19780621)
    x=np.log(np.sqrt(ed[:-1]*ed[1:]));n=len(x);T=H.shape[0]
    out=[]
    for family in range(5):
        lowest=np.inf;neg=0
        for _ in range(20):
            Z=np.zeros((T,100),complex)
            if family==0:
                Z=rng.normal(size=Z.shape)+1j*rng.normal(size=Z.shape)
            elif family==1:
                j=rng.integers(1,T,size=100); Z[j,np.arange(100)]=1
            elif family==2:
                c=rng.uniform(np.log(195*np.pi),np.log(205*np.pi),100)
                Z[1:]=np.exp(-.5*((x[:,None]-c)/rng.uniform(.025,.2,100))**2)
            elif family==3:
                om=rng.uniform(-75,75,100);c=rng.uniform(x.min(),x.max(),100)
                Z[1:]=np.exp(1j*x[:,None]*om-.5*((x[:,None]-c)/rng.uniform(.08,2.1,100))**2)
            else:
                Z=oracle_vector[:,None]+rng.normal(size=Z.shape)*rng.uniform(.00001,.004,100)
            Z/=np.sqrt((abs(Z)**2).sum(0))
            y=np.sum(Z.conj()*(H@Z),axis=0).real
            lowest=min(lowest,y.min());neg+=sum(y<0)
        out.append([float(lowest),int(neg)])
    print('10000 finite projections; (minimum congruence form,negative count)/2000',
          'dense complex, one band, 200*pi neighbourhood, windowed log character, perturbed worst',out,flush=True)
    return out


def run(tag,div,do_stress=False):
    with np.load(HERE/(tag+'.npz')) as data:
        d=Shells(float(data['h']),int(data['nb']),int(data['radial']),16,bool(data.get('cubic',False)))
        x=data['x']
    rr=np.unique(np.r_[np.arange(0,.3,.00075),np.arange(.3,2.8,.00125),3.,5.,8.])
    M=d.M(rr)@x
    omega=np.r_[0,np.geomspace(.001,10000,8192)]
    # Cache only the label masses when sampling the limiting convolution.
    symbol=[]
    for seg in np.array_split(omega,40):
        symbol.extend(d.symbol(seg)@x)
    print('source',tag,'E',d.E@x,'A',d.A@x,'Mmax',M.max(),'r',rr[M.argmax()],
          'symbol_min',min(symbol),'omega',omega[np.argmin(symbol)],flush=True)
    o=Compression(d,.317,div,order=8,kmax=1100.,kmin=.0007)
    K=o.matrix(x);B=contact(d,x,o)
    H=np.block([[np.ones((1,1)),B[None,:]],[B[:,None],K]])
    e,V=eigh(H,subset_by_index=[0,5]);g,W=eigh(K,subset_by_index=[0,5])
    # Congruence improves conditioning in the oracle. Normalize physical profiles
    # separately before reporting Rayleigh quotients in R+L2(dnu).
    amp=o.profiles(V[1:]);hom_amp=o.profiles(W)
    norms=np.sqrt(np.diff(o.edges**3)/(6*np.pi**2))
    mass=(amp*norms)**2
    ray=e/(V[0]**2+mass.sum(1))
    hom_ray=g/((hom_amp*norms)**2).sum(1)
    worstk=np.sqrt(o.edges[1:]*o.edges[:-1])[np.argmax(mass[0])]
    print('division',div,'annuli',len(o.edges)-1,'min_frequency',o.edges[0],'max_frequency',o.edges[-1],
          'contact_congruence_eig',e[0],'contact_Rayleigh',ray[0],
          'homogeneous_Rayleigh',hom_ray[0],'worst_vector_peak_k',worstk,flush=True)
    if do_stress:stress(H,o.edges,V[:,0])
    np.savez_compressed(HERE/(tag+'_validation'+str(div)+'.npz'),edges=o.edges,psi=amp,contact=V[0],
                    eigenvalues=e,rayleigh=ray,hom_psi=hom_amp,hom_rayleigh=hom_ray,Mmax=max(M),
                    symbol_min=min(symbol),M_at=rr[M.argmax()],E=d.E@x,A=d.A@x)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tag');p.add_argument('--div',type=int,default=2)
    p.add_argument('--stress',action='store_true')
    a=p.parse_args();run(a.tag,a.div,a.stress)
