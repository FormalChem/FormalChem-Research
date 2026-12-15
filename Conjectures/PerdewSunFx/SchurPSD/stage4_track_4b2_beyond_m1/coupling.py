"""Matched full finite-dictionary separation, followed by frozen holdout.

Keep the seed rays and every new ray in both arms. Reprice every directed
complex Mellin block against each arm's new LP prices. A positive contact
coefficient is charged for each factor. This is column generation with a
finite round budget, not a solve over an infinite continuum.
"""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

from gates import ROOT, PS
from rings import search, score
sys.path.insert(0,str(ROOT.parent/'stage4_probe_m1_infimum'))
import dual_exchange as de
import holdout


def baseline():
    # Rebuild even when ignored historical .npz files exist elsewhere.
    work = ROOT/'.work'
    work.mkdir(exist_ok=True)
    de.fit(1,str(work/'coarse'),65)
    de.fit(2,str(work/'fine'),55,str(work/'coarse'))
    return dict(np.load(work/'fine.npz'))


class Exchange:
    def __init__(self,z):
        self.mo = de.Mellin()
        self.ar = de.Archive()
        self.k, self.tt, self.uu = z['k'],z['tt'],z['uu']
        t = np.repeat(self.tt,len(self.uu))
        u = np.tile(self.uu,len(self.tt))
        self.t,self.u = t,u
        scale = np.maximum(.0005,t*t)
        self.b = -t**3/scale
        self.base = np.vstack([de.base_rows(v,self.uu,self.k,self.ar) for v in self.tt])/scale[:,None]
        self.c0 = np.r_[1.,de.hat_cost(self.k),self.ar.cost]
        self.T = np.vstack([self.mo.features(v,self.uu) for v in self.tt])/scale[:,None]
        self.phase = np.exp(1j*np.outer(np.log(t),self.mo.omega))
        self.tags = []
        self.cols = []
        self.add(list(zip(z['ids'],z['v'])))
        E = t**3*z['price']
        i = E>0
        self.specs,self.report = search(t[i],u[i],E[i])
        self.windows = np.column_stack([score(t,u,spec) for spec in self.specs])
        self.initial = np.unique(np.r_[np.flatnonzero(i|(u==0)|(t==1)),np.arange(0,len(t),83)])
        self.hist = {name:[] for name in ('M1','coupled')}
        self.ids = {key:self.initial.copy() for key in self.hist}

    def add(self,batch):
        if not batch:
            return
        vec = np.stack([np.outer(v.conj(),v).ravel() for j,v in batch])
        idx = [j for j,v in batch]
        cols = (self.T@vec.T.real)*self.phase[:,idx].real-(self.T@vec.T.imag)*self.phase[:,idx].imag
        self.tags.extend(batch)
        self.cols.extend(cols.T.copy())

    def price(self,weights):
        sub = weights>0
        d = self.mo.d
        B = (self.T[sub].T @ (weights[sub,None]*self.phase[sub])).T.reshape(-1,d,d)
        B = (B+B.conj().transpose(0,2,1))/2
        B[:,0,0] += 1.
        ev,V = np.linalg.eigh(B)
        cuts = sorted([(ev[j,k],j,V[j,:,k]) for j in range(len(B)) for k in range(2)
                       if ev[j,k]<-1.e-8],key=lambda x:x[0])
        return float(ev.min()),[(j,v) for val,j,v in cuts[:5]]

    def solve(self,arm,rays,nw):
        ids = self.ids.get(arm,self.initial)
        M = np.column_stack([rays,self.b[:,None]*self.windows[:,:nw]])
        c = np.r_[self.c0,[abs(v[0])**2 for j,v in self.tags],np.ones(nw)]
        s = 1/np.maximum(1.,abs(M).max(axis=0))
        s[:rays.shape[1]] = 1.
        for _ in range(80):
            sol = linprog(s*c,A_ub=csr_matrix(M[ids]*s),b_ub=self.b[ids],method='highs',
                          options=dict(threads=1, primal_feasibility_tolerance=1.e-9,
                                       dual_feasibility_tolerance=1.e-9,small_matrix_value=1.e-12))
            if not sol.success:
                raise RuntimeError(sol.message)
            x = sol.x*s
            r = M@x-self.b
            bad = np.flatnonzero(r>1.e-8)
            if not len(bad):
                break
            ids = np.unique(np.r_[ids[sol.slack<5.e-6],bad[np.argsort(r[bad])[-240:]]])
        else:
            raise ArithmeticError('incomplete training separation')
        self.ids[arm] = ids[sol.slack<5.e-6]
        y = np.zeros_like(r)
        y[ids] = -sol.ineqlin.marginals
        eig,mode = self.price(y)
        coeff = x[rays.shape[1]:]
        Q = np.zeros((len(self.mo.omega),self.mo.d,self.mo.d),complex)
        for (j,v),wt in zip(self.tags,x[len(self.c0):rays.shape[1]]):
            Q[j] += wt*np.outer(v.conj(),v)
        aux = np.zeros(len(self.specs))
        aux[:nw] = coeff
        scores = ((-self.b*y)@self.windows).reshape(3,-1)
        stat = dict(cost=float(sol.fun), rays=len(self.tags), pricing_min=eig,
                    deficit_scaled=float(r.max()), window_weights=aux.reshape(3,-1).sum(1).tolist(),
                    max_window_score=scores.max(1).tolist())
        active = [(spec,float(weight)) for spec,weight in zip(self.specs,coeff) if weight>0]
        z = dict(k=self.k,X=x[:len(self.c0)],Q=Q,omega=self.mo.omega)
        recheck = self.c0@z['X'] + Q[:,0,0].sum().real + sum(coeff)
        if abs(recheck-sol.fun)>1.e-9:
            raise ArithmeticError('objective mismatch')
        return stat,mode,(z,active,float(recheck))

    def compare(self,rounds):
        final = {}
        for it in range(rounds+1):
            rays = np.column_stack([self.base,*self.cols])
            batch = []
            for key in self.hist:
                stat,mode,final[key] = self.solve(key,rays,0 if key=='M1' else len(self.specs))
                self.hist[key].append(stat)
                batch.extend(mode)
                if it%4==0 or it==rounds:
                    print('joint pricing',it,key,stat,flush=True)
            if it==rounds or not batch:
                break
            self.add(batch)
        # Frozen pool ablation isolates the ring increment on the final pool.
        ablation,_,_ = self.solve('Jordan',rays,len(self.specs)//3)
        return final,ablation


def check_grid(z,active,ts,us):
    r = holdout.evaluate(z,ts,us)
    check = 0.
    if active:
        t,u = np.meshgrid(ts,us,indexing='ij')
        for spec,w in active:
            s = score(t,u,spec,112,10801)
            check = max(check, float(np.max(abs(w*t**3*(s-score(t,u,spec))))))
            r -= w*t**3*s
    return r, check


def validate(entry):
    z,active,cost = entry
    k,t,u,v = holdout.mesh(z,5)
    theta = np.unique(np.r_[np.geomspace(1.6e-11,.1278,70),np.linspace(.12833,.99991,315),
                             1.-np.geomspace(1.e-10,.007,23),1.])
    radii = np.unique(np.r_[0,k[:-1]+.3177*np.diff(k),k[:-1]+.8395*np.diff(k),
                             np.geomspace(1.e-7,.11,110),np.geomspace(90.,2e6,30)])
    lift = np.zeros_like(k)
    alpha = 0.
    records = []
    all_grids = []
    def after(r,ts,us):
        return (r-np.interp(us,k,lift,right=0.)-ts[:,None]**6*np.interp(ts[:,None]*us,k,lift,right=0.)
                -alpha*ts[:,None]**3*(1+ts[:,None])*us)
    for j,(ts,us) in enumerate(((t,k),(v,u),(theta,radii))):
        r,diff = check_grid(z,active,ts,us)
        all_grids.append((r,ts,us))
        rem = after(r,ts,us)
        step = np.maximum(rem.max(axis=0),0)
        if j==0:
            lift[:-1] += step[:-1]
        else:
            idx = np.searchsorted(k,us,side='right')-1
            ok = idx<len(k)-1
            add = np.zeros_like(k)
            np.maximum.at(add,idx[ok],step[ok])
            np.maximum.at(add,idx[ok]+1,step[ok])
            lift[:-1] += add[:-1]
        gaps = after(r,ts,us)
        a,b = np.nonzero(gaps>0)
        if len(a):
            if np.any(us[b]==0):
                lift[0] += float(max(gaps[:,0]))
            pos = us[b]>0
            x,y = ts[a[pos]],us[b[pos]]
            if len(x):
                alpha += float(max(gaps[a[pos],b[pos]]/(x**3*(1+x)*y)))
        records.append(dict(shape=list(r.shape), raw=holdout.where(r,ts,us),
                         frozen_before_increment=holdout.where(rem,ts,us),
                         max_single_term_quadrature_change=diff))
    alpha += 1.e-12
    lift[:-1] += 1.e-15*np.maximum(0,1-k[:-1]/2)
    worst = -np.inf
    for r,ts,us in all_grids:
        worst = max(worst,float(after(r,ts,us).max()))
    radial = float(de.hat_cost(k)@lift[:-1])
    if not np.isfinite(worst) or worst>1.e-12:
        raise ArithmeticError('finite repair')
    return dict(raw_cost=cost, active_windows=active, grids=records, final_max=worst,
                radial_cost=radial,alpha_cost=alpha, finite_cost=cost+alpha+radial)


def run(z,rounds=16):
    fit = Exchange(z)
    final,ablation = fit.compare(rounds)
    result = dict(scope='projection_only', grid=[len(fit.tt),len(fit.uu)],block_size=fit.mo.d,
                  frequencies=fit.mo.omega.tolist(), columns_per_arm_per_step=5, repricing_rounds=rounds,
                  seed_cost=float(z['objective']), search=fit.report, allocations=['Jordan','mixed','projection'],
                  history=fit.hist, last_pool_without_ring=ablation)
    del fit
    data = {}
    for arm in final:
        data[arm] = validate(final[arm])
        print('holdout',arm,data[arm],flush=True)
    value = data['coupled']['finite_cost']
    result.update(holdout=data, training_gain=final['M1'][2]-final['coupled'][2],
                  ring_gain_same_pool=ablation['cost']-final['coupled'][2],
                  finite_gain=data['M1']['finite_cost']-value, finite_minus_PS=value-PS,
                  finite_minus_109363=value-1.09363, continuum_certificate=False)
    return result
