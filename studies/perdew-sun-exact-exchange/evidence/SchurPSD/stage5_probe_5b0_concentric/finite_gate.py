from regression import *
from replay import wider
def verify(params,records):
    name,x,U,occ,vol=params
    P=(U*occ)@U.conj().T
    q=abs(P)**2; d=P.diagonal().real
    a=np.cbrt(d/vol)
    r=np.linalg.norm(x,axis=1)
    dirs=x/np.where(r>0,r,1.)[:,None];dirs[r==0]=[0,0,1]
    c=np.clip(dirs@dirs.T,-1,1)
    dist=cdist(x,x)
    K=.5/(1+dist)
    vals=[]
    for rec in records:
        from opt import profile
        a0=profile(rec['case'],rec['N'],np.zeros(1))[0]
        z=np.minimum(1,a/a0)
        Z=legvander(2*z-1,rec['J']-1)*np.sqrt(a[:,None])
        F=np.zeros_like(q)
        p0=np.ones_like(q);p1=c
        for l,H in enumerate(rec['H']):
            V=Z@H
            F+=(V@V.T)*p0
            p0,p1=p1,((2*l+3)*c*p1-(l+1)*p0)/(l+2)
        mu=a*(bern(z,rec['pri'])@np.array(rec['mu']))
        R=K+F-.5*(mu[:,None]+mu)
        vals.append(dict(case=rec['case'],N=rec['N'],psd=np.linalg.eigvalsh(F)[0]/max(1.,np.trace(F)),
            pairing=np.sum(q*F)/d.sum(),dual_slack=(mu@d+d@np.maximum(R,0)@d-np.sum(q*K))/d.sum()))
    # Core-square tangent estimate with actual Coulomb; finite diagonal filled at a dominating value.
    T=(r<=1)
    if name=='asymmetric_151_149': T=np.arange(len(r))<32
    u=(.75-r)/.75**2
    K=np.divide(.5,dist,out=np.full_like(dist,2.),where=dist>0)
    sub=np.outer(T,T)
    remainder=K-.5*(u[:,None]+u)
    sl=(d@K@d + (T*np.maximum(u,0))@d-(T@d)*((T*u)@d)-np.sum(q*K))/d.sum()
    v=min([sl,np.min(remainder[sub],initial=1.)]+[min(g['psd'],g['pairing'],g['dual_slack']) for g in vals])
    if not np.isfinite(v) or v < -gates.TOL:raise ArithmeticError((name,v))
    return dict(pass_all=True,minimum=v,tangent_slack=sl,finite_angular=vals)
if __name__=='__main__':
    records=[wider(f,N) for f,N in CASES]
    out={}
    for params in [*gates.states(),*extra()]:
        out[params[0]]=verify(params,records)
        print(params[0],out[params[0]]['minimum'],flush=True)
    (ROOT/'finite_physical.json').write_text(json.dumps(out,allow_nan=False))
