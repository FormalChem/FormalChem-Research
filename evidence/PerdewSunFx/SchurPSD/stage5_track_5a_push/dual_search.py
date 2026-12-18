"""Untrusted column generation. Price full Hermitian E6 and Y blocks.
The slowest Y channel is constrained in the cone, not inferred from grid rows:
an isolated base ray, fixed weight one, with every other ray zero there.
At every phase its directed contact is exactly -2^-18. Even the next rate's
absolute contact is budgeted, using an extra LP/SDP row. Recheck after rounding.
"""
import sys
import os
from pathlib import Path
import time
import json
os.environ.setdefault('RAYON_NUM_THREADS','2')
import numpy as np
import scipy.sparse as sp
import highspy as hs
import clarabel as cb

PROBE = Path('../stage5_probe_5a0_m1_clarabel')
sys.path.insert(0, str(PROBE))
from dual_probe import Archive, mesh, raw, gaussian, yukawa, whiten, base_rows, hat_cost

RATE, CONTACT, AMP = 1/256, 2**-15, -1/8
WORK = Path('.work/plain')


def price(iters, order=6, resume=None):
    start = time.monotonic()
    ar = Archive()
    if not (RATE < min(ar.y) and CONTACT*AMP < 0):
        raise ArithmeticError('isolated negative slowest contact')
    seed = np.load(PROBE/'polished.npz')
    k, om = seed['k'], seed['omega']
    tt, uu = mesh(k)
    t = np.repeat(tt, len(uu))
    scale = np.maximum(.0005, t*t)
    W = [seed['W'+i] for i in '012']
    funcs = [(raw, ar.p), (gaussian, ar.p), (yukawa, ar.y)]
    if order not in (4,6):
        raise ValueError('Laguerre order')
    if order == 6:
        def e6(a, x, p):
            return gaussian(a, x, p, 6)
        funcs.append((e6, ar.p))
        W.append(whiten(e6, ar.p))
    ds = [w.shape[1] for w in W]
    basecost = np.r_[1., hat_cost(k), ar.cost]
    n0 = len(basecost)
    A = np.zeros((len(t)+1, n0+900), order='F')
    b = np.r_[-t**3/scale, 25.]
    A[-1,n0-1] = abs(ar.a[-1][2][1,0])
    T = [np.empty((len(t), d*d)) for d in ds]
    slow = np.array([CONTACT, AMP])
    for i, a in enumerate(tt):
        sl = slice(i*len(uu), (i+1)*len(uu))
        A[sl,:n0] = base_rows(a, uu, k, ar)/scale[sl,None]
        extra = slow @ yukawa(a, uu, np.array([RATE])) @ slow
        b[sl] -= extra*a*a/scale[sl]
        for j,(f,p) in enumerate(funcs):
            mat = W[j].T @ f(a, uu, p) @ W[j]
            T[j][sl] = mat.reshape(len(uu), -1)*(a*a/scale[sl,None])

    def columns(kind, ix, Q):
        angle = np.log(t)[:,None]*om[ix]
        c = (T[kind]@Q.real.T)*np.cos(angle)-(T[kind]@Q.imag.T)*np.sin(angle)
        tail = np.zeros(len(ix))
        if kind == 2:
            tail = abs(W[2][1]@Q.reshape(-1,ds[2],ds[2])[:,:,0].T)
        return np.vstack([c,tail])

    def reduced(kind, sub, price):
        angle = np.log(t[sub])[:,None]*om
        mult = price[:,None]*np.column_stack((np.cos(angle),np.sin(angle)))
        M = (mult.T@T[kind][sub]).reshape(2,len(om),ds[kind],ds[kind])
        H = M[0]+1j*M[1]
        H = (H + H.conj().transpose(0,2,1))*.5
        H[:,0,0] += 1.
        return H

    if resume is not None:
        # Resume the active rays only; rebuild all sampled constraints,
        # including the same isolated negative ray and tail budget.
        old = np.load(resume/'priced.npz')
        hist = json.loads((resume/'pricing.log').read_text())
        first = hist[-1]['step']
        start -= hist[-1]['seconds']
        if not np.array_equal(k, old['k']) or not np.array_equal(om,old['omega']):
            raise ValueError('resume mesh')
        sub = old['sub']
        tags = []
        seed_w = []
        for i in range(len(W)):
            s = str(i)
            if not np.array_equal(W[i],old['W'+s]):
                raise ValueError('resume dictionary')
            tags.extend((i,j,v) for j,v in zip(old['ids'+s],old['v'+s],strict=True))
            seed_w.extend(old['w'+s])
        seed_x = np.r_[old['X'],seed_w]
    else:
        first = 0
        # Clarabel active-subspace step. Rotate large E rays with an inverse
        # regularized reduced matrix and include a fresh negative eigenvector.
        # Y stays linear here so its absolute contact budget is affine.
        tags, w0, psd, eigenspaces = [], [], [], []
        sub = seed['sub']
        for i in range(3):
            H = reduced(i,sub,seed['price'])
            e,U = np.linalg.eigh(H)
            w = seed['w'+str(i)]
            chosen = np.argsort(-w)[:[8,5,0][i]]
            for l,(j,v) in enumerate(zip(seed['ids'+str(i)],seed['v'+str(i)])):
                if l not in chosen:
                    tags.append((i,j,v))
                    w0.append(w[l])
                    continue
                d = U[j]@((U[j].conj().T@v)/(np.maximum(e[j],0)+.0001))
                V = np.linalg.qr(np.stack([v,d,U[j,:,0]],axis=1))[0].T
                psd.append((i,j,V))
                eigenspaces.extend([w[l]*np.vdot(v,v).real,0.,0.,0.,0.,0.])
        cost = list(basecost)
        for kind in range(3):
            idx = [l for l,q in enumerate(tags) if q[0]==kind]
            ix = np.array([tags[l][1] for l in idx])
            v = np.stack([tags[l][2] for l in idx])
            Q = (v.conj()[:,:,None]*v[:,None,:]).reshape(len(v),-1)
            A[:,n0+np.array(idx)] = columns(kind,ix,Q)
            cost.extend(Q[:,0].real)
        nlin = len(cost)
        tri = np.tril_indices(3)
        diag = np.sqrt(1.+(tri[0]!=tri[1]))
        for i,j,V in psd:
            Q = np.array([np.outer(V[l].conj(),V[r]) for l,r in zip(*tri)])
            Q = ((Q+Q.conj().transpose(0,2,1))*diag[:,None,None]/2).reshape(6,-1)
            A[:,len(cost):len(cost)+6] = columns(i,np.full(6,j),Q)
            cost.extend(Q[:,0].real)
        n = len(cost)
        cost = np.array(cost)
        x = np.r_[seed['X'],w0,eigenspaces]
        rows = np.unique(np.r_[len(t), sub, np.flatnonzero(A[:,:n]@x-b > -2e-6)])
        hist = []
        print('ready',ds, len(rows), n, time.monotonic()-start, flush=True)
        for step in range(5):
            settings = cb.DefaultSettings()
            settings.verbose = False
            settings.max_threads = 2
            settings.direct_solve_method = 'faer'
            settings.tol_gap_abs = settings.tol_gap_rel = settings.tol_feas = 1e-9
            cones = [cb.NonnegativeConeT(len(rows)+nlin)]+[cb.PSDTriangleConeT(3) for _ in psd]
            mat = sp.vstack([sp.csc_matrix(A[rows,:n]), -sp.eye(n)],format='csc')
            sol = cb.DefaultSolver(sp.csc_matrix((n,n)),cost,mat,np.r_[b[rows],np.zeros(n)],cones,settings).solve()
            x = np.array(sol.x)
            r = A[:,:n]@x-b
            hist.append(dict(solver='Clarabel',status=str(sol.status),blocks=len(psd),step=step,
                             C=cost@x+CONTACT**2,max_scaled=max(r),seconds=time.monotonic()-start))
            print(hist[-1],flush=True)
            if max(r)<1e-7:
                break
            rows = np.unique(np.r_[len(t),sub,rows[r[rows]>-1e-6],np.argsort(r)[-200:]])
        for l,(i,j,V) in enumerate(psd):
            tags.append((i,j,V[0]))  # Keep the incumbent when the restricted SDP has not converged.
            M = np.zeros((3,3))
            M[tri] = x[nlin+6*l:nlin+6*l+6]/diag
            e,R = np.linalg.eigh(M+np.tril(M,-1).T)
            for ev,v in zip(e,R.T):
                if ev>1e-10:
                    tags.append((i,j,v@V))
    lp = hs.Highs()
    for key,val in [('output_flag',False),('threads',1),('solver','simplex'),('presolve','off'),
                    ('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-9)]:
        lp.setOptionValue(key,val)
    lp.addCols(n0,basecost,np.zeros(n0),np.full(n0,np.inf),0,[],[],[])
    ids = np.empty(0,int)
    def add(batch):
        for i in range(len(W)):
            group = [(a,j,v) for a,j,v in batch if a==i]
            if not group:
                continue
            V = np.stack([q[2] for q in group])
            Q = (V.conj()[:,:,None]*V[:,None,:]).reshape(len(group),-1)
            C = columns(i,np.array([q[1] for q in group]),Q)
            idx = n0+len(tags)
            A[:,idx:idx+len(group)] = C
            M = sp.csc_matrix(C[ids])
            lp.addCols(len(group),Q[:,0].real,np.zeros(len(group)),np.full(len(group),np.inf),
                       M.nnz,M.indptr,M.indices,M.data)
            tags.extend(group)
    def extend(which):
        nonlocal ids
        extra = np.setdiff1d(which,ids)
        if len(extra):
            mat = sp.csr_matrix(A[extra,:n0+len(tags)])
            lp.addRows(len(extra),np.full(len(extra),-np.inf),b[extra],mat.nnz,mat.indptr,mat.indices,mat.data)
            ids = np.r_[ids,extra]
        return len(extra)
    batch,tags = tags,[]
    add(batch)
    if resume is not None:
        rows = np.flatnonzero(A[:,:len(seed_x)]@seed_x-b > -4e-7)
    extend(np.r_[rows,sub,len(t)])
    for it in range(first,iters+1):
        for ex in range(80):
            lp.run()
            if lp.getModelStatus()!=hs.HighsModelStatus.kOptimal:
                lp.setBasis()
                lp.setOptionValue('primal_feasibility_tolerance',5e-9)
                lp.setOptionValue('dual_feasibility_tolerance',5e-9)
                lp.run()
                if lp.getModelStatus()!=hs.HighsModelStatus.kOptimal:
                    # Degenerate active sets can stall dual simplex. Retry
                    # the same sampled model with a fresh primal basis.
                    print('simplex retry',it,ex,lp.getModelStatus(),flush=True)
                    lp.setOptionValue('simplex_strategy',4)
                    lp.setBasis()
                    lp.run()
                    lp.setOptionValue('simplex_strategy',1)
                    if lp.getModelStatus()!=hs.HighsModelStatus.kOptimal:
                        raise ArithmeticError(lp.getModelStatus())
            s = lp.getSolution()
            x = np.array(s.col_value)
            price = -np.array(s.row_dual)
            r = A[:,:len(x)]@x-b
            if r[-1]>1e-7:
                raise ArithmeticError('tail constraint')
            if max(r)<5e-8:
                break
            grid = r[:-1].reshape(len(tt),len(uu))
            wi = grid.argmax(0)*len(uu)+np.arange(len(uu))
            bad = np.flatnonzero(r>5e-8)
            if not extend(np.r_[wi[r[wi]>5e-8], bad[np.argsort(r[bad])[-160:]]]):
                if max(r)<4e-7:
                    break
                raise ArithmeticError(max(r))
        else:
            raise ArithmeticError('exchange')
        mask = (price>0)&(ids<len(t))
        sub = ids[mask]
        cand, rotations = [], []
        mins = {}
        w = x[n0:]
        for i in range(len(W)):
            H = reduced(i,sub,price[mask])
            e,V = np.linalg.eigh(H)
            mins['E'+str([2,4,0,6][i]) if i!=2 else 'Y'] = e.min()
            for j,l in zip(*np.where(e[:,:2] < -1e-8)):
                cand.append((e[j,l],i,j,V[j,:,l]))
            # Inverse iteration on occupied rays. Trust the LP to reweight
            # both the new directions and their old versions.
            tuned = []
            for l,(kind,j,v) in enumerate(tags):
                if kind!=i or w[l]<1.e-8:
                    continue
                U = V[j]
                damp = max(2e-6, -1.3*e[j,0], .0005/(it+1))
                z = U@((U.conj().T@v)/(e[j]+damp))
                z /= np.linalg.norm(z)
                gain = np.vdot(z,H[j]@z).real
                if gain< -1.e-10:
                    tuned.append((gain*w[l],i,j,z))
            rotations.extend(sorted(tuned,key=lambda q:q[0])[:[4,3,2,4][i]])
        info = dict(solver='HiGHS',step=it,C=lp.getObjectiveValue()+CONTACT**2,
                    min_eig=mins,rows=len(ids),active=len(sub),rays=len(tags),max_scaled=max(r),
                    slowest_contact=CONTACT*AMP,next_abs=b[-1]+r[-1],seconds=time.monotonic()-start)
        if resume is not None and it==first:
            info['rebuild_from_step'] = first
        hist.append(info)
        if it%5==0 or it==iters:
            print(info,flush=True)
            data = dict(X=x[:n0], k=k, omega=om, order=order, price=price[mask],sub=sub)
            for i in range(len(W)):
                use = [l for l,q in enumerate(tags) if q[0]==i and w[l]>1e-15]
                data['W'+str(i)] = W[i]
                data['ids'+str(i)] = np.array([tags[l][1] for l in use],int)
                data['v'+str(i)] = np.array([tags[l][2] for l in use]).reshape(-1,ds[i])
                data['w'+str(i)] = w[use]
            np.savez(WORK/'snapshot.npz',**data)
            (WORK/'snapshot.npz').replace(WORK/'priced.npz')
            (WORK/'pricing.log').write_text(json.dumps(hist,allow_nan=False)+'\n')
        if it==iters or not cand:
            break
        if it%4==3 or resume is not None:
            basis = lp.getBasis()
            drop = np.array([l for l in range(len(tags)-(12 if resume else 20))
                             if basis.col_status[n0+l]==hs.HighsBasisStatus.kLower and w[l]==0],int)
            if len(drop):
                lp.deleteCols(len(drop),n0+drop)
                keep = np.delete(np.arange(len(tags)),drop)
                A[:,n0:n0+len(keep)] = A[:,n0+keep]
                tags = [tags[l] for l in keep]
            drop = np.array([l for l,j in enumerate(ids) if j!=len(t) and r[j]<(-3.e-7 if resume else -2.e-6)
                             and basis.row_status[l]==hs.HighsBasisStatus.kBasic],int)
            if len(drop):
                lp.deleteRows(len(drop),drop)
                ids = np.delete(ids,drop)
        cand.sort(key=lambda q:q[0])
        add([(i,j,v) for e,i,j,v in rotations]+[(i,j,v) for kind in range(len(W)) for e,i,j,v in
             [z for z in cand if z[1]==kind][:([1,2,2,5][kind])]])


if __name__=='__main__':
    price(int(sys.argv[1]) if len(sys.argv)>1 else 80, resume=Path(sys.argv[2]) if len(sys.argv)>2 else None)
