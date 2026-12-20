"""Offline LP on projected Fourier Gram rays, with eigenvector pricing and row exchange."""
import argparse
import json
import time
from fractions import Fraction as F
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from proto_prep import here, src, work, protocol, objective
import subprocess
from repair_fine import reference_build

sys.path.insert(0, str(src))
import build_cert_10938 as old


def rays_from_solution(p, y, modes):
    z = np.load(old.SOURCE / 'mellin_mod_converged.npz')
    ep = [(v,m) for v in np.r_[z['p_even'],p] for m in range(3)]
    e = np.array([[old.hermite_kernel_elem(v,m,w,l,1.,np.array(0.))
                   for w,l in ep] for v,m in ep])
    e = e / np.sqrt(e.diagonal()[:,None]*e.diagonal())
    a = np.r_[z['a_yuk'],y]
    k = 2*np.sqrt(a[:,None]*a)/(a[:,None]+a)
    out = []
    for b, M, n, mats in [(0,e,3*len(z['p_even']),z['ME_by_m']),
                           (1,k,len(z['a_yuk']),z['MY_by_m'])]:
        T = np.linalg.lstsq(M[n:,n:],M[n:,:n],rcond=2e-13)[0]
        for name,A in zip(z['mod_names'],mats):
            use = name if name in modes[b] else 'base'
            ev,V = np.linalg.eigh(A)
            for val,v in zip(ev,V.T):
                if val > 1e-12:
                    w = np.r_[v[0],T@v[1:]]
                    out.append((b,use,w/np.linalg.norm(w)))
    return out


def optimize(n, modecount, steps, fine, pmin, pmax, ymin, ymax):
    p = np.geomspace(pmin,pmax,n)
    y = np.geomspace(ymin,ymax,n)
    modes = [['base','gau0.3','cos3.5','cos1.0','cos2.0','cos6.0'][:modecount-1], ['base']]
    k = np.unique(np.r_[0,np.geomspace(.0001,.05,12*fine),np.linspace(.05,.35,15*fine+1),
                        np.linspace(.35,1.65,28*fine+1),np.geomspace(1.65,12.,11*fine),20,32,48,64,96])
    k = np.rint(k*2**32)/2**32
    ts = np.unique(np.r_[np.geomspace(.00001,.2,24*fine),np.linspace(.2,1,74*fine+1)])
    us = np.unique(np.r_[k,k[:-1]+.5*np.diff(k)])
    t,u = (v.ravel() for v in np.broadcast_arrays(ts[:,None],us))
    scale = np.maximum(t*t,.002)
    base = np.column_stack([-t**3*(1+t)*u,-old.hats(u,k)[:,:-1]-t[:,None]**6*old.hats(t*u,k)[:,:-1]])/scale[:,None]
    rhs = -t**3/scale
    cost = np.zeros_like(k)
    cost[0] = 1.
    cost[1:] += 4*np.pi*np.diff(k)*(2*k[:-1]+k[1:])/6
    cost[2:] += 4*np.pi*np.diff(k)[:-1]*(k[:-2]+2*k[1:-1])/6
    mats, norms = old.design(p,y,t,u)
    mods = {m:old.modulation(m,t)*t*t/scale for m in modes[0]}
    def columns(rays):
        ret = np.empty((len(rays),len(t)))
        for b in range(2):
            ids = [i for i,v in enumerate(rays) if v[0]==b]
            if ids:
                V = np.array([np.outer(rays[i][2],rays[i][2]).ravel() for i in ids])
                ret[ids,:] = V@mats[b]*np.array([mods[rays[i][1]] for i in ids])
        return ret.T
    rays = rays_from_solution(p,y,modes)
    mat = np.column_stack([base,columns(rays)])
    active = np.unique(np.r_[np.linspace(0,len(t)-1,450,dtype=int),np.arange(len(t)-len(us),len(t))])
    for step in range(steps+1):
        costs = np.r_[cost,[w[0]**2 for b,m,w in rays]]
        for _ in range(150):
            sol = linprog(costs,A_ub=csr_matrix(mat[active]), b_ub=rhs[active], bounds=(0,None),
                          options=dict(threads=1,primal_feasibility_tolerance=2e-9,dual_feasibility_tolerance=1e-9))
            if not sol.success: raise RuntimeError(sol.message)
            residual = mat@sol.x-rhs
            residual[active] = -np.inf
            if step < steps and _ >= 2: break
            bad = np.flatnonzero(residual>1.e-7)
            if not len(bad): break
            # Keep positive-dual rows plus the worst violations per radial node.
            worst = residual.reshape(len(ts),-1).argmax(axis=0)*len(us)+np.arange(len(us))
            active = np.unique(np.r_[active,worst[residual[worst]>1.e-7],bad[np.argsort(residual[bad])[-100:]]])
        else: raise RuntimeError('row exchange')
        weights = sol.x[len(k):]
        if step%5 == 0 or step == steps:
            print('LP',n,step,sol.fun,len(active),len(rays),flush=True)
        if step == steps: break
        mu = -sol.ineqlin.marginals
        rows = active[mu>0]
        add = []
        for b in range(2):
            for name in modes[b]:
                G = (mats[b][:,rows]@(mu[mu>0]*mods[name][rows])).reshape((len(norms[b]),-1))
                G[0,0] += 1.
                ev,V = np.linalg.eigh((G+G.T)*.5)
                add.extend((b,name,w) for v,w in zip(ev[:2],V.T) if v < -2.e-8)
        if not add: break
        active = active[np.argsort(sol.slack)[:380]]
        if len(rays)>240:
            ids = np.unique(np.r_[np.flatnonzero(weights>1.e-13),
                                  np.argsort(sol.lower.marginals[len(k):])[:130]])
            rays = [rays[i] for i in ids]
            mat = mat[:,np.r_[np.arange(len(k)),len(k)+ids]]
        rays += add
        mat = np.column_stack([mat,columns(add)])
    blocks = []
    for b in range(2):
        for mode in modes[b]:
            M = sum(a*np.outer(w,w) for a,(bb,m,w) in zip(weights,rays) if (bb,m)==(b,mode))
            if np.isscalar(M): continue
            vals,V = np.linalg.eigh(M)
            rows = [[old.rational(x,39) for x in np.sqrt(v)*w/norms[b]]
                    for v,w in zip(vals,V.T) if v>1e-14]
            if rows:
                param = F(0 if mode=='base' else mode[3:])
                blocks.append(dict(kind='EY'[b],mod=mode,parameter=f'{param.numerator}/{param.denominator}',factors=rows))
    if not any(b["kind"]=="Y" for b in blocks):
        # Supply a genuine tiny negative direct term for the sign at infinity.
        blocks.append(dict(kind="Y",mod="base",parameter="0/1",
                           factors=[["1/16384","-1/2048"]+["0/1"]*(len(y)-1)]))
    h = np.r_[sol.x[1:len(k)],0.]+2e-7*np.clip((2-k)/.4,0,1)+1.3e-4*np.clip((.15-k)/.1,0,1)+2e-12*np.clip((96-k)/32,0,1)
    cert = dict(alpha=old.rational(sol.x[0]+1.7e-5,40),knots=[old.rational(v,32) for v in k],
                h=[old.rational(v,48) for v in h],p=[old.rational(v,35) for v in p],
                orders=['0/1','1/1','2/1'],y=[old.rational(v,35) for v in y],blocks=blocks)
    c0 = sum(F(row[0])**2 for b in blocks for row in b['factors'])
    cert['c0'] = f'{c0.numerator}/{c0.denominator}'
    return cert,sol.fun



def run(args):
    if args.verify: reference_build()
    for n in args.widths:
        start = time.monotonic()
        tag = f'{n}_{args.blocks}_{args.steps}_{args.fine}_{args.tag}'
        path = work/(tag+'.json')
        z,score = optimize(n,args.blocks,args.steps,args.fine,*args.limits)
        z = old.repair(z)
        path.write_text(json.dumps(z,separators=(',',':'))+'\n')
        out = dict(tag=tag,widths=n,decays=n,blocks=len(z['blocks']),groups=2*n+2*n*n,
                   knots=len(z['knots']),ranks=[len(b['factors']) for b in z['blocks']],
                   lp=score,objective=str(objective(z)),C=float(objective(z)),solve_s=time.monotonic()-start)
        if args.verify:
            proc = subprocess.run([work/'low_counter'],input='\n'.join(protocol(z))+'\n',text=True,
                                  capture_output=True,timeout=1000)
            out.update(reference_exit=proc.returncode,reference=proc.stdout.splitlines(),errors=proc.stderr.splitlines())
        (work/(tag+'.result.json')).write_text(json.dumps(out,indent=2)+'\n')
        print(out,flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('widths',type=int,nargs='+')
    ap.add_argument('--blocks',type=int,default=4,choices=range(2,8))
    ap.add_argument('--steps',type=int,default=15)
    ap.add_argument('--fine',type=int,default=1)
    ap.add_argument('--limits',type=float,nargs=4,default=[.16,240.,.40,230.])
    ap.add_argument('--tag',default='a')
    ap.add_argument('--verify',action='store_true')
    run(ap.parse_args())
