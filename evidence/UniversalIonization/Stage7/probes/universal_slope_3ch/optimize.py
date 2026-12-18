"""Exchange LP for finite Bochner dictionaries. All floating point results are candidates."""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.signal import find_peaks

def basis(s, channels, u, terms):
    den = np.cosh((s-1)*u)
    k = np.stack([(np.exp((s-1-2*l)*u)+np.exp(-(s+1+2*l)*u))/(2*den)
                  for l in range(channels)], axis=1)
    b = np.stack([(np.exp(-v*u) if kind == 'exp' else np.cos(v*u))/den
                  for l, kind, v in terms], axis=1)
    return k, b

def leg(t, n):
    return np.polynomial.legendre.legvander(t, n-1)

def solve(s, n, terms):
    channel = np.array([l for l, _, _ in terms])
    u = np.arange(0, 3.1, .10)
    t = np.linspace(-1, 1, 5)
    us, ts = np.repeat(u,len(t)), np.tile(t,len(u))
    uf = np.linspace(0,3,2001)
    kf, bf = basis(s,n,uf,terms)
    for it in range(65):
        k,b = basis(s,n,us,terms)
        angular = leg(ts,n)
        mat = np.column_stack([b*angular[:,channel], np.ones(len(us))])
        sol = linprog([0]*len(terms)+[-1], A_ub=mat, b_ub=(k*angular).sum(1),
                      bounds=(0,None), method='highs', options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
        if not sol.success:
            sol=linprog([0]*len(terms)+[-1],A_ub=mat,b_ub=(k*angular).sum(1),
                        bounds=(0,None),method='highs-ipm',options={'presolve':False})
        if not sol.success:
            raise RuntimeError(sol.message)
        coef = sol.x[:-1]
        a = kf.copy()
        for l in range(n):
            sel = channel==l
            a[:,l] -= bf[:,sel] @ coef[sel]
        cand = [np.ones(len(uf)), -np.ones(len(uf))]
        if n >= 3:
            # Derivative of the Legendre cubic is quadratic.
            D = a[:,3] if n==4 else np.zeros(len(uf))
            lin = 3*a[:,2]
            const = a[:,1]-1.5*D
            with np.errstate(divide='ignore',invalid='ignore'):
                disc = np.where(lin**2-30*D*const >= 0, lin**2-30*D*const, np.nan)
                for sign in [1,-1]:
                    x = np.where(np.abs(D)>1e-12,(-lin+sign*np.sqrt(disc))/(15*D),-const/lin)
                    cand.append(np.clip(np.nan_to_num(x,nan=0),-1,1))
        val = np.stack([(leg(t,n)*a).sum(1) for t in cand])
        j = np.argmin(val,axis=0)
        low = val.min(0)
        idx = np.r_[0,find_peaks(-low)[0],len(uf)-1]
        bad = idx[low[idx]<sol.x[-1]-3e-7]
        if not len(bad): break
        us = np.r_[us,uf[bad]]
        ts = np.r_[ts,np.array(cand)[j[bad],bad]]
    return low.min(),coef

def run(s,n):
    terms = [(l,'cos',v) for l in range(n) for v in [0,*np.arange(1.,65.,1.)]]
    for l in range(1,n):
        terms.extend((l,'exp',float(v)) for v in sorted({.5,1.,2.,4.,7.,10.,16.,abs(s-1-2*l),s+1+2*l}) if v>0)
    dense,c = solve(s,n,terms)
    # Merge adjacent active cosine frequencies by their weighted centroid, then refit.
    sparse = []
    for l in range(n):
        group = []
        for i,(ch,kind,f) in enumerate(terms):
            if ch!=l or kind!='cos': continue
            if c[i]>1e-7:
                group.append((c[i],f))
            else:
                if group: sparse.append((l,'cos',round(np.average([g[1] for g in group],weights=[g[0] for g in group]),4)))
                group = []
        if group: sparse.append((l,'cos',round(np.average([g[1] for g in group],weights=[g[0] for g in group]),4)))
    sparse += [term for term,v in zip(terms,c) if term[1]=='exp' and v>1e-7]
    score,c = solve(s,n,sparse)
    best=(score,sparse,c)
    for limit in (20,14,10):
        if len(sparse)<=limit: continue
        small = [sparse[i] for i in np.argsort(-c)[:limit]]
        v,sc=solve(s,n,small)
        if v>=best[0]-.00010: best=(v,small,sc)
    v,t,c=best
    obj={'s':str(s),'channels':n,'dense_sample':dense,'sparse_sample':v,
         'kappa':f'{np.floor((v-.00002)*100000)/100000:.5f}',
         'terms':[[l,kind,str(f),f'{w:.9f}'] for (l,kind,f),w in zip(t,c) if w>5e-10]}
    Path(f'candidate_{s}_{n}.json').write_text(json.dumps(obj,indent=2)+'\n')
    print(s,n,dense,v,obj['kappa'],len(obj['terms']),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('s',type=float,nargs='+')
    p.add_argument('--channels',type=int,default=3)
    args=p.parse_args()
    for s in args.s: run(s,args.channels)
