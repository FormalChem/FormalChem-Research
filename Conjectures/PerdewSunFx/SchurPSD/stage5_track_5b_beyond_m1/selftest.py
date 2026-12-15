"""Physical finite-cell regression. These floating-point diagnostics are
separate from the Arb continuum certificate."""
import json
import sys
from verify_arb import CASES, ROOT, Lane, read_candidate, check
import numpy as np
from scipy.special import roots_legendre
from scipy.spatial.distance import cdist
from numpy.polynomial.legendre import legvander
from math import comb

sys.path.insert(0, str(ROOT.parent/"stage4_track_4b2_beyond_m1"))
import gates


def bern(z,n):
    return np.column_stack([comb(n,i)*z**i*(1-z)**(n-i) for i in range(n+1)])


def extra():
    z,w=roots_legendre(4)
    az=np.arange(8)*np.pi/4
    r,t,p=np.meshgrid([.15,.32,.65,.89],z,az,indexing='ij')
    r,t,p=[v.ravel() for v in (r,t,p)]
    x=np.column_stack([np.sqrt(1-t*t)*np.cos(p),np.sqrt(1-t*t)*np.sin(p),t])
    vol=np.tile(np.repeat(w,8),4)*r**2*np.pi/16
    s=np.sqrt(vol)*np.exp(-r*r)
    u,v,y=x.T
    for name,lst in [('shells_spd',[s,s*r,s*r*u,s*r*v,s*r*y,s*r*r*(3*y**2-1),s*r*r*u*v]),
                     ('shells_complex',[s,s*r**2,s*r*(u+1j*v),s*r*r*(u-1j*v)**2,s*r*t,s*r*r*v*t])]:
        U=np.linalg.qr(np.stack(lst,axis=1))[0]
        yield name,x*r[:,None],U,np.ones(U.shape[1]),vol


def compression(P):
    n=min(len(P)//2,6)
    # Matched radial indices in orthogonal angular blocks.
    A=P[:n,:n];B=P[n:2*n,n:2*n]
    E=np.eye(n)
    mine=lambda M: np.linalg.eigvalsh(M)[0]
    out={'channel_min':min(mine(T) for T in (A,B,E-A,E-B)),
         'row_defect':min(np.min(X.diagonal().real-np.sum(abs(X)**2,axis=1)) for X in (A,B)),
         'QG':min(mine((X*Y.conj()).real) for X in (A,B,E-A,E-B) for Y in (A,B,E-A,E-B))}
    t=np.stack([np.ones_like(A),A,B],axis=-1)
    out['entry_moment']=np.min(np.linalg.eigvalsh((t[...,None]*t[...,None,:].conj()).real))
    return out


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
        a0=rec["a0"]
        z=np.minimum(1,a/a0)
        Z=legvander(2*z-1,rec['J']-1)*np.sqrt(a[:,None])
        F=np.zeros_like(q)
        p0=np.ones_like(q);p1=c
        for l,H in enumerate(rec['H']):
            V=Z@H
            F+=(V@V.T)*p0
            p0,p1=p1,((2*l+3)*c*p1-(l+1)*p0)/(l+2)
        mu=a*(bern(z,rec['pri'])@np.array(rec['mu']))
        check(np.isfinite(mu).all() and min(mu)>=0,name+" price")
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


def run(lane):
    records=[]
    for case in CASES:
        rec=read_candidate(case)
        rec["H"]=np.asarray(rec["H"],dtype=float)
        rec["mu"]=np.asarray(rec["mu"],dtype=float)
        rec["a0"]=np.cbrt(rec["N"]/(float(lane.mass.mid()) if case.startswith("lane") else 4*np.pi/252))
        records.append(rec)
    ref=gates.regression()
    states={}
    for params in [*gates.states(),*extra()]:
        name,_,U,occ,_=params
        first=ref["states"][name] if name in ref["states"] else gates.physical_gate(*params)
        old=min(v for key in ("general_contraction","projection_only") for v in first.get(key,{}).values())
        blocks=compression((U*occ)@U.conj().T)
        out=verify(params,records)
        vals=[old,*blocks.values(),out["minimum"],out["tangent_slack"]]
        for row in out["finite_angular"]:
            vals.extend([row[k] for k in ("pairing","psd","dual_slack")])
        check(np.isfinite(vals).all() and min(vals)>=-gates.TOL and name not in states,name)
        states[name]={"status":"PASS","min_slack":float(min(vals))}
    check(len(states)==14 and ref["violations"]==0,"regression")
    return dict(status="PASS",passed=len(states),violations=0,states=states,tolerance=gates.TOL,
                scope="finite_cell_diagnostics",gas_and_separation="PASS")


if __name__=="__main__":
    print(json.dumps(run(Lane()),allow_nan=False))
