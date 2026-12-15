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
WORK = Path(sys.argv[3])


def price(iters, order=6, resume=None):
    start = time.monotonic()
    ar = Archive()
    if not (RATE < min(ar.y) and CONTACT*AMP < 0):
        raise ArithmeticError('isolated negative slowest contact')
    seed = np.load(PROBE/'polished.npz')
    k, om = seed['k'], np.arange(0., 20.01, .125)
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
        c = (T[kind]@Q.real.copy().T)*np.cos(angle)-(T[kind]@Q.imag.copy().T)*np.sin(angle)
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

    old = np.load(resume/'priced.npz')
    hist = json.loads((resume/'pricing.log').read_text())
    first = hist[-1]['step']
    start -= hist[-1]['seconds']
    if not np.array_equal(k,old['k']) or not np.isin(old['omega'],om).all():
        raise ValueError('resume mesh')
    sub = old['sub']
    tags,seed_w = [],[]
    for i in range(len(W)):
        s = str(i)
        if not np.array_equal(W[i],old['W'+s]):
            raise ValueError('resume dictionary')
        jj = np.searchsorted(om,old['omega'][old['ids'+s]])
        tags.extend((i,j,v) for j,v in zip(jj,old['v'+s],strict=True))
        seed_w.extend(old['w'+s])
    seed_x = np.r_[old['X'],seed_w]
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
    rows = np.flatnonzero(A[:,:len(seed_x)]@seed_x-b > -1.e-8)
    extend(np.r_[rows,sub,len(t)])
    for it in range(first,iters+1):
        t0 = time.monotonic()
        ptime, pivots = 0.,0
        for ex in range(80):
            lp.setOptionValue('simplex_strategy',4 if ex==0 and it>first else 1)
            ctime = time.monotonic()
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
            ptime += time.monotonic()-ctime
            pivots += lp.getInfo().simplex_iteration_count
            s = lp.getSolution()
            x = np.array(s.col_value)
            price = -np.array(s.row_dual)
            r = A[:,:len(x)]@x-b
            if r[-1]>1e-7:
                raise ArithmeticError('tail constraint')
            if max(r)<(5e-8 if it%5==0 else 2.e-7):
                break
            basis = lp.getBasis()
            drop = np.array([l for l,j in enumerate(ids) if j!=len(t) and r[j]<-5.e-7
                             and basis.row_status[l]==hs.HighsBasisStatus.kBasic],int)
            if len(drop):
                lp.deleteRows(len(drop),drop)
                ids = np.delete(ids,drop)
            grid = r[:-1].reshape(len(tt),len(uu))
            wi = grid.argmax(0)*len(uu)+np.arange(len(uu))
            bad = np.flatnonzero(r>5e-8)
            if not extend(np.r_[wi[r[wi]>1e-6], bad[np.argsort(r[bad])[-60:]]]):
                if max(r)<4e-7:
                    break
                raise ArithmeticError(max(r))
        else:
            raise ArithmeticError('exchange')
        mask = (price>0)&(ids<len(t))
        sub = ids[mask]
        cand, rotations = [], []
        mins, locs, orig, Hs = {}, {}, {}, []
        w = x[n0:]
        for i in range(len(W)):
            H = reduced(i,sub,price[mask])
            e,V = np.linalg.eigh(H)
            Hs.append((H,e,V))
            mins['E'+str([2,4,0,6][i]) if i!=2 else 'Y'] = e.min()
            label = ['E2','E4','Y','E6'][i]
            locs[label] = om[np.argmin(e[:,0])]
            orig[label] = np.min(e[:161:2])
            for j,l in zip(*np.where(e[:,:2] < -1e-8)):
                cand.append((e[j,l],i,j,V[j,:,l]))
            # Inverse iteration on occupied rays. Trust the LP to reweight
            # both the new directions and their old versions.
            tuned = []
            for l,(kind,j,v) in enumerate(tags):
                if kind!=i or w[l]<1.e-8:
                    continue
                U = V[j]
                damp = max(5e-6, -1.35*e[j,0], .0005/(it+1))
                z = U@((U.conj().T@v)/(e[j]+damp))
                z /= np.linalg.norm(z)
                gain = np.vdot(z,H[j]@z).real
                if gain< -1.e-10:
                    tuned.append((gain*w[l],i,j,z))
            rotations.extend(sorted(tuned,key=lambda q:q[0])[:[2,2,1,3][i]])
        info = dict(solver='HiGHS',step=it,C=lp.getObjectiveValue()+CONTACT**2,
                    min_eig=mins,argmin=locs,original_mesh_min=orig,ex=ex,pivots=pivots,ptime=ptime,rows=len(ids),active=len(sub),rays=len(tags),max_scaled=max(r),
                    slowest_contact=CONTACT*AMP,next_abs=b[-1]+r[-1],seconds=time.monotonic()-start)
        if resume is not None and it==first:
            info['rebuild_from_step'] = first
        hist.append(info)
        print(it,info['C'],len(ids),ex,pivots,round(ptime,3),round(time.monotonic()-t0,3),round(info['seconds'],2),min(mins.values()),list(map(float,locs.values())),flush=True)
        if it%5==0 or it==iters or info['C']<1.09242:
            data = dict(X=x[:n0], k=k, omega=om, order=order, tt=tt, uu=uu,step=it, price=price[mask],sub=sub)
            for i in range(len(W)):
                use = [l for l,q in enumerate(tags) if q[0]==i and w[l]>1e-15]
                data['W'+str(i)] = W[i]
                data['ids'+str(i)] = np.array([tags[l][1] for l in use],int)
                data['v'+str(i)] = np.array([tags[l][2] for l in use]).reshape(-1,ds[i])
                data['w'+str(i)] = w[use]
            np.savez(WORK/'snapshot.npz',**data)
            (WORK/'snapshot.npz').replace(WORK/'priced.npz')
            (WORK/'pricing.log').write_text(json.dumps(hist,allow_nan=False)+'\n')
        if it==iters or not cand or info['C']<1.09242 or (WORK/'stop').exists():
            break
        live_weights = w
        if len(tags):
            basis = lp.getBasis()
            drop = np.array([l for l in range(len(tags)-3)
                             if basis.col_status[n0+l]==hs.HighsBasisStatus.kLower and w[l]==0],int)
            if len(drop):
                lp.deleteCols(len(drop),n0+drop)
                keep = np.delete(np.arange(len(tags)),drop)
                move = np.flatnonzero(keep != np.arange(len(keep)))
                for j in move:
                    A[:,n0+j] = A[:,n0+keep[j]]
                tags = [tags[l] for l in keep]
                live_weights = w[keep]
            drop = np.array([l for l,j in enumerate(ids) if j!=len(t) and r[j]<-1.e-7
                             and basis.row_status[l]==hs.HighsBasisStatus.kBasic],int)
            if len(drop):
                lp.deleteRows(len(drop),drop)
                ids = np.delete(ids,drop)
        cand.sort(key=lambda q:q[0])
        if it%50==40:
            import project
            add(project.subspace(tags, np.r_[x[:n0],live_weights], Hs, A, b, sub, columns, n0, basecost, hist, it, start))

        add([(i,j,v) for e,i,j,v in rotations]+[(i,j,v) for kind in range(len(W)) for e,i,j,v in
             [z for z in cand if z[1]==kind][:([0,1,1,2][kind])]])


if __name__=='__main__':
    price(int(sys.argv[1]) if len(sys.argv)>1 else 80, resume=Path(sys.argv[2]) if len(sys.argv)>2 else None)
