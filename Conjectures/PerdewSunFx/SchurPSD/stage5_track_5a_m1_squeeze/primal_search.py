"""Numerical shell SDP. Compact Rayleigh cuts are quadrature, never certificates."""
import json
import sys
import os
from pathlib import Path
os.environ.setdefault('RAYON_NUM_THREADS','2')
import numpy as np
import scipy.sparse as sp
from scipy.linalg import eigh
from scipy.special import roots_legendre
import clarabel as cb

sys.path.insert(0, '../stage5_probe_5a0_m1_clarabel')
from primal_sdp import Model, Op, bands
from primal_symmetric import shell_ft
from continuous import sweep


def cut(d, x, div, phase, lo, hi):
    # Find directions in the unscaled K. Use an orthonormal log-step basis,
    # integrate the diagonal separately and both signs of the offset spline.
    op = Op(d,div,np.ones(d.n),phase,lo,hi)
    K = op.mat(x)/op.g[:,None]/op.g
    vec, data = [], []
    for a,b in [(lo,hi),(7.,40.),(28.,150.),(74.,hi)]:
        idx = np.flatnonzero((op.k>=a)&(op.k<=b))
        ev,V = eigh(K[np.ix_(idx,idx)],subset_by_index=[0,2])
        for e,v in zip(ev,V.T):
            w = np.zeros(op.n)
            w[idx] = v
            vec.append(w)
            data.append(dict(window=[a,b],mesh=e))
    vectors = np.stack(vec,axis=1)
    k = op.k
    step = d.h/div
    rows = np.zeros((len(vec),d.n))
    nodes,weights = roots_legendre(4)
    nodes /= 2
    weights /= 2
    for h,p in zip(nodes,weights):
        rows[:,d.groups[0]] += p*(vectors**2).T@d.diagonal(k*np.exp(h*step))
        for g,q in zip(nodes,weights):
            for l in range((d.nb+1)*div+1):
                rho = d.rho((l+h-g)/div)
                ids = np.concatenate([d.groups[i+1] for i in np.flatnonzero(rho>0)]) if rho.max()>0 else []
                if not len(ids):
                    continue
                n = len(k)-l
                f = shell_ft(k[:n]*np.exp(step*(l+h+g)/2),d.R[ids],d.D[ids])
                z = (vectors[:n]*vectors[l:]).T@f
                rows[:,ids] += ((1+(l!=0))*p*q/div)*z*rho[d.J[ids]-1]
    q = rows@x
    for r,v in zip(data,q):
        r['step_quadrature'] = v
    return rows[q<0], dict(div=div,phase=phase,lo=lo,hi=hi,n=len(k),vectors=data,
                           negative_cuts=int(sum(q<0)),K_min=float(eigh(K,subset_by_index=[0,0],eigvals_only=True)[0]))


def optimize(d, cap, cond, cuts, phase, lo, hi):
    # Coupled contact majorant as in Probe 5A-0. All rows below are sampled.
    op = Op(d,1,cond,phase,lo,hi)
    H,C = bands(op,d.n)
    p = len(C)
    N = d.n+p
    L,b = cap
    if len(cuts):
        L = np.vstack([L,-cuts])
        b = np.r_[b,np.zeros(len(cuts))]
    G = sp.vstack([-sp.eye(N),sp.hstack([sp.csc_matrix(L*cond),sp.csc_matrix((len(b),p))]),
                   sp.hstack([sp.csc_matrix(C),-sp.eye(p)]),sp.hstack([sp.csc_matrix(-C),-sp.eye(p)]),
                   sp.csc_matrix(np.r_[np.zeros(d.n),np.ones(p)][None,:])],format='csc')
    rhs = np.r_[np.zeros(N),b,np.zeros(2*p),1.]
    A = sp.vstack([G,sp.hstack([-sp.csc_matrix(H),sp.csc_matrix((len(H),p))])],format='csc')
    conf = cb.DefaultSettings()
    conf.max_threads = 2
    conf.max_iter = 90
    conf.verbose = False
    conf.tol_gap_abs = conf.tol_gap_rel = conf.tol_feas = 1.e-9
    conf.direct_solve_method = 'faer'
    sol = cb.DefaultSolver(sp.csc_matrix((N,N)),np.r_[-d.E*cond,np.zeros(p)],A,
                           np.r_[rhs,np.zeros(len(H))],
                           [cb.NonnegativeConeT(len(rhs)),cb.PSDTriangleConeT(op.n)],conf).solve()
    x = cond*np.array(sol.x[:d.n])
    return np.maximum(x,0),dict(phase=phase,kmin=min(op.k),kmax=max(op.k),n=op.n,
                                 applied_cuts=len(cuts),status=str(sol.status),E_raw=d.E@x,min_weight=min(x))


def main():
    prob = Path('../stage5_probe_5a0_m1_clarabel')
    with np.load(prob/'coarse.npz') as z:
        d = Model(float(z['h']),z['J'],z['R'],z['D'])
    x = np.load(prob/'coarse_clean.npz')['x']
    r = np.unique(np.r_[0.,np.arange(.0007,.1,.0017),np.arange(.1,.9,.004),np.arange(.9,3.4,.012)])
    M = d.M(r,12)
    kd = np.r_[np.arange(.0,115,.145),np.geomspace(115,1800,245)]
    D = np.zeros((len(kd),d.n))
    D[:,d.groups[0]] = d.diagonal(kd)*(1+(kd/7)**2)[:,None]
    S = d.symbol(np.linspace(0,np.pi/d.h,401))
    cap = np.vstack([d.A,M,-S,-D]), np.r_[np.ones(1+len(r)),np.zeros(len(kd)+len(S))]
    cond = 1/np.maximum(1,M.max(0))
    cuts = np.empty((0,d.n))
    runs = []
    training = dict(source='coarse_clean.npz')
    candidates = []
    # Re-center on the phase with the worst negative direction and expand
    # the coupled bandwidth when that direction persists.
    lo,hi = .155,68.
    for step in range(4):
        offsets = np.mod([.123+.137*step,.571+.113*step],1)
        audits = [cut(d,x,step+2,phase,.005/(step+1),500.*(step+1)) for phase in offsets]
        vals = M@x
        runs.append(dict(training=training,E_clipped=d.E@x,A=d.A@x,M_max=max(vals),
                         r_peak=r[np.argmax(vals)],diag_scaled=min(D@x),symbol=min(S@x),
                         mesh=[a for c,a in audits],contact=sweep(d,x,3+step,offsets[0])))
        print(step,training,runs[-1]['E_clipped'],runs[-1]['contact'],flush=True)
        candidates.append(x.tolist())
        if step==3:
            break
        more, worst = min(audits,key=lambda ca:ca[1]['K_min'])
        if worst['K_min']<0:
            lo *= .66
            hi *= 1.35
        cuts = np.vstack([cuts,*[c for c,a in audits]])
        x,training = optimize(d,cap,cond,cuts,worst['phase'],lo,hi)
    out = dict(method='Clarabel',diagnostic_only=True,trial_count=len(runs),dictionary='coarse.npz',
               radius_count=len(r),diagonal_count=len(kd),symbol_count=len(S),
               candidates=candidates,runs=runs,full_spectrum_certified_for_sdp=False)
    Path('.work/sdp.log').write_text(json.dumps(out,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
