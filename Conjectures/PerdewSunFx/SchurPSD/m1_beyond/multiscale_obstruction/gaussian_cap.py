"""Necessary positive tests from signed Gaussian Fourier profiles, on the continuous-label dictionary."""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.special import erf
from smooth import Shells,HERE,shell_ft

def pair_density(r,a,b,var):
    denom=2*np.sqrt(2*np.pi*var)
    y=np.sqrt(2*var)
    c=a+b;d=np.abs(a-b)
    v=(erf((r-d)/y)-erf((r-c)/y)-erf((r+c)/y)+erf((r+d)/y))
    at_zero=(np.exp(-d*d/(2*var))*(-np.expm1(-2*a*b/var))
             /(4*np.pi*a*b*np.sqrt(2*np.pi*var)))
    return np.where(r==0,at_zero,v/(16*np.pi*a*b*np.maximum(r,1e-100)))

def fit(oscillatory,rounds=110,tag=None):
    d=Shells(.12,19,39,12)
    R=np.unique(np.r_[0,np.arange(.002,.18,.003),np.arange(.18,2.6,.012)])
    P=d.M(R)
    scales=np.geomspace(.008,4,11)
    if oscillatory:
        radii=np.r_[np.arange(.03,.451,.035),.52,.61,.73,.86,.99]
        scales=np.full(len(radii),.014)
        amp=np.sqrt(scales)*radii
    # Use s^(3/2) exp(-s^2*k^2/2) as spectral trial functions.
    prod=(scales[:,None]*scales)**1.5
    omega=np.array([0.,1.5,3.5,7.,13.,22.,45.])
    if oscillatory:prod=amp[:,None]*amp
    G=[]
    for j,(ss,ws,sc) in enumerate(zip(d.s,d.ws,d.scale)):
        G0=np.zeros((len(omega),d.nr,len(scales),len(scales)))
        for s,w in zip(ss,ws):
            th=np.exp(-s)
            var=d.sig[:,None,None]**2+scales[None,:,None]**2+scales[None,None,:]**2/th**2
            if oscillatory:
                density=pair_density(d.r[:,None,None],radii[None,:,None],radii[None,None,:]/th,var)
            else:
                density=(2*np.pi*var)**(-1.5)*np.exp(-d.r[:,None,None]**2/(2*var))
            G0+=np.cos(omega*s)[:,None,None,None]*w*sc*2*th**2*prod*density
        G.append(G0)
    # For q_exp the value <psi,K psi> >=0. Its upper bound by testing K<=2I
    # weakens the necessary inequality and eliminates a special-function evaluation.
    bounds=np.r_[0,np.geomspace(.00001,32,56),1000.]
    cdf=(bounds+1)*np.exp(-bounds)
    steps=-np.diff(cdf);steps[-1]+=cdf[-1]
    exp_upper=sum(2*prod*a*(2*np.pi*(scales[:,None]**2+scales**2+2*y/d.rate**2))**(-1.5)
                  for y,a in zip(bounds,steps))
    if oscillatory:
        exp_upper=sum(2*prod*w*pair_density(0,radii[:,None],radii[None,:],
                       scales[:,None]**2+scales[None,:]**2+2*y/d.rate**2) for y,w in zip(bounds,steps))
    G=np.concatenate([*G,np.broadcast_to(exp_upper,(len(omega),1,*exp_upper.shape))],axis=1)
    G=(G+G.transpose(0,1,3,2))/2
    # The same weak bound for the exponential is used in the verifier.
    om=np.r_[np.linspace(0,16,120),np.geomspace(16.1,800,81)]
    ks=np.r_[np.arange(.5,90,.6),np.geomspace(90.1,800,70)]
    diag=np.zeros((len(ks),d.n));diag[:,:d.nr]=shell_ft(ks,d.r,d.sig)
    diag[:,-1]=(d.rate**2/(d.rate**2+ks**2))**2
    L=np.vstack([d.A,P,-d.symbol(om),-diag]);b=np.r_[1,np.ones(len(R)),np.zeros(len(om)+len(ks))]
    cond=1/np.maximum(1,P.max(0)/15)
    cuts=[];vec=[];phase=[]
    for it in range(rounds):
        mat=np.vstack([L,*cuts]) if cuts else L
        sol=linprog(-d.E*cond,A_ub=csr_matrix(mat*cond),b_ub=np.r_[b,np.zeros(len(cuts))],
                    method='highs-ipm',options={'threads':1})
        if not sol.success:raise ValueError(sol.message)
        x=sol.x*cond
        vals,V=np.linalg.eigh(np.einsum('n,onij->oij',x,G))
        if it%10==0 or it==rounds-1:print(it,'cap',-sol.fun,'ev',vals.min(),flush=True)
        for j in range(len(omega)):
            for ev,v in zip(vals[j,:2],V[j,:,:2].T):
                if ev< -1e-10:
                    cuts.append(-np.einsum('i,nij,j->n',v,G[j],v));vec.append(v);phase.append(omega[j])
        if vals.min()>-1e-10 or -sol.fun<1.073:break
    nused=len(sol.ineqlin.marginals)-len(b)
    price=-sol.ineqlin.marginals
    Q=np.einsum('i,ij,ik->jk',price[len(b):],np.array(vec[:nused]),np.array(vec[:nused])) if nused else np.zeros_like(exp_upper)
    np.savez(HERE/((tag+'.npz') if tag else ('oscillating_cap.npz' if oscillatory else 'gaussian_cap.npz')),alpha=price[0],prices=price[1:1+len(R)],radii=R,Q=Q,scales=scales,phase=np.array(phase[:nused]),
             symbols=om,symbol_weights=price[1+len(R):1+len(R)+len(om)],ks=ks,diag_weights=price[1+len(R)+len(om):len(b)],
             vectors=np.array(vec[:nused]),weight=price[len(b):],C=-sol.fun)
    print('end',it,'cap',-sol.fun,'active_M',sum(price[1:1+len(R)]>1e-12),'active PSD',sum(price[len(b):]>1e-12))
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--oscillatory',action='store_true')
    ap.add_argument('--rounds',type=int,default=110);ap.add_argument('--tag')
    a=ap.parse_args();fit(a.oscillatory,a.rounds,a.tag)
