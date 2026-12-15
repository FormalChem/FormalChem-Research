"""Compare candidate columns on frozen Step 313 support. LP scores are local only."""
import sys
import json
import time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0,'../stage5_probe_5a0_m1_clarabel')
from dual_probe import Archive, gaussian, yukawa, whiten, base_rows, hat_cost, raw


def screen():
    tic = time.monotonic()
    ar = Archive()
    z = np.load('../stage5_track_5a_push/.work/continued/priced.npz')
    tt,uu,k = z['tt'],z['uu'],z['k']
    rows,y = z['sub'],z['price']
    it,iu = divmod(rows,len(uu))
    t = tt[it]
    sc = np.maximum(.0005,t*t)
    slices = [(a,np.flatnonzero(it==j)) for j,a in enumerate(tt) if j in it]
    def build(f,p,W):
        T = np.empty((len(rows),W.shape[1]**2))
        for a,I in slices:
            m = W.T@f(a,uu[iu[I]],p)@W
            T[I] = m.reshape(len(I),-1)*(a*a/sc[I,None])
        return T
    def columns(T,V,w):
        Q = (V.conj()[:,:,None]*V[:,None,:]).reshape(len(V),-1)
        Z = np.outer(np.log(t),w)
        return np.cos(Z)*(T@Q.real.T)-np.sin(Z)*(T@Q.imag.T),Q[:,0].real
    base = np.empty((len(t),len(z['X'])))
    b = -t**3/sc
    slow = np.array([2.**-15,-1/8])
    for a,I in slices:
        base[I] = base_rows(a,uu[iu[I]],k,ar)/sc[I,None]
        b[I] -= (slow@yukawa(a,uu[iu[I]],np.array([1/256]))@slow)*a*a/sc[I]
    c = np.r_[1.,hat_cost(k),ar.cost]
    initial = z['X']
    e6 = lambda a,u,p: gaussian(a,u,p,6)
    e8 = lambda a,u,p: gaussian(a,u,p,8)
    stored = {}
    for s,(f,p) in enumerate([(raw,ar.p),(gaussian,ar.p),(yukawa,ar.y),(e6,ar.p)]):
        h = str(s)
        T = build(f,p,z['W'+h])
        use = z['w'+h]>1.e-7
        B,cost = columns(T,z['v'+h][use],z['omega'][z['ids'+h][use]])
        base = np.column_stack([base,B])
        c = np.r_[c,cost]
        initial = np.r_[initial,z['w'+h][use]]
        if s>=2:
            stored[s] = T
    upper = 1.2*initial + 1.e-6
    upper[:len(k)] = initial[:len(k)] + 1.e-4
    lower = .8*initial
    lower[:len(k)] = np.maximum(0.,initial[:len(k)]-1.e-4)
    def local(B,cost):
        M = np.column_stack([base,B])
        bounds = np.column_stack([np.r_[lower,np.zeros(len(cost))],np.r_[upper,np.full(len(cost),.01)]])
        r = linprog(np.r_[c,cost],M,b,bounds=bounds,method='highs-ipm',
                    options={'threads':1,'primal_feasibility_tolerance':1e-9,
                             'dual_feasibility_tolerance':1e-9,'ipm_optimality_tolerance':1e-10})
        if not r.success:
            raise ArithmeticError(r.message)
        return r.fun+slow[0]**2, r.x[len(c):].sum()
    ref,_ = local(np.empty((len(t),0)),np.array([]))
    def probe(T,w):
        dim = int(np.sqrt(T.shape[1]))
        P = np.exp(1j*np.outer(w,np.log(tt)))
        G = np.zeros((len(tt),T.shape[1]))
        for a,I in slices:
            G[it[I[0]]] = y[I]@T[I]
        R = (P@G).reshape(-1,dim,dim)
        H = .5*(R+R.conj().transpose(0,2,1))
        H[:,0,0] += 1.
        eig,V = np.linalg.eigh(H)
        chosen = []
        for j in np.argsort(eig[:,0]):
            if all(abs(w[j]-w[l])>=.5 for l in chosen):
                chosen.append(j)
            if len(chosen)==16:
                break
        obj,mass = local(*columns(T,V[chosen,:,0],w[chosen]))
        return dict(dim=dim,minimum=eig[chosen[0],0],omega=w[chosen[0]],restricted_C=obj,
                    restricted_gain=ref-obj,column_weight=mass)
    data = dict(step=int(z['step']),support_rows=len(y),ref_local=ref,
                max_new_weight_per_column=.01,columns_per_dictionary=16,
                full_grid_checked=False,results={})
    w = np.arange(0,48.01,.125)
    for key,idx,f,p in [('E6_26',3,None,None),('E6_48',3,None,None),('E6_48_fine',3,None,None),
                        ('Y_48',2,None,None),('Y_extra',None,yukawa,np.sort(np.r_[ar.y,.0625,.75,3.5,10,25,80,180,1000.])),
                        ('E8_48',None,e8,ar.p),('E6_widths',None,e6,np.r_[.0125,ar.p,1600.])]:
        T = stored[idx] if idx else build(f,p,whiten(f,p))
        result = probe(T,z['omega'] if key=='E6_26' else np.arange(0,48.01,.0625) if key.endswith('fine') else w)
        data['results'][key] = result
        data['seconds'] = time.monotonic()-tic
        print(key,result,data['seconds'],flush=True)
        Path('.work/screen.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    screen()
