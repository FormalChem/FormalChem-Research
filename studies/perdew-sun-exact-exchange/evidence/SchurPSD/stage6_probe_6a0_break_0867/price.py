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
from active import solve
from lazy import Grid
import ctypes
for path in {line.split()[-1] for line in open('/proc/self/maps') if 'openblas' in line}:
    lib = ctypes.CDLL(path)
    for name in ('scipy_openblas_set_num_threads64_', 'scipy_openblas_set_num_threads', 'openblas_set_num_threads'):
        if hasattr(lib, name):
            getattr(lib, name)(2)

WORK = Path(sys.argv[3])
DIM = int(sys.argv[4]) if len(sys.argv)>4 else 2
QSIZE = DIM*(DIM+1)//2
MODE = sys.argv[5] if len(sys.argv)>5 else 'full'


def price(iters, order=6, resume=None):
    start = time.monotonic()
    ar = Archive()
    if not (RATE < min(ar.y) and CONTACT*AMP < 0):
        raise ArithmeticError('isolated negative slowest contact')
    seed = np.load(PROBE/'polished.npz')
    k, om = seed['k'], np.arange(0., 48.01, .125)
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
        W.append(np.load(resume/'priced.npz')['W3'])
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
        angle = np.log(tt)[:,None]*om[ix]
        shape = len(tt),len(uu),len(ix)
        c = T[kind]@Q.real.copy().T
        c.reshape(shape)[:] *= np.cos(angle)[:,None,:]
        temp = T[kind]@Q.imag.copy().T
        temp.reshape(shape)[:] *= np.sin(angle)[:,None,:]
        c -= temp
        tail = np.zeros(len(ix))
        if kind == 2:
            tail = abs(W[2][1]@Q.reshape(-1,ds[2],ds[2])[:,:,0].T)
        return np.vstack([c,tail])

    def reduced(kind, sub, price):
        angle = np.log(tt)[:,None]*om
        mult = np.column_stack((np.cos(angle),np.sin(angle)))
        group = sp.csr_matrix((price,(sub//len(uu),np.arange(len(sub)))),shape=(len(tt),len(sub)))
        M = (mult.T@(group@T[kind][sub])).reshape(2,len(om),ds[kind],ds[kind])
        H = M[0]+1j*M[1]
        H = (H + H.conj().transpose(0,2,1))*.5
        H[:,0,0] += 1.
        return H

    old = np.load(resume/'priced.npz')
    hist = json.loads((resume/'pricing.log').read_text())
    first = hist[-1]['step']
    hist = []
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
    base = old['X']
    y = old['price']
    tri = np.tril_indices(DIM)
    diag = np.sqrt(1.+(tri[0]!=tri[1]))
    smooth = [None]*len(W)
    if int(old["step"])!=first:
        raise ValueError("inconsistent pricing checkpoint")
    history = {}
    for it in range(first+1,iters+1):
        tic = time.monotonic()
        tags2, w2, spaces, extras = [], [], [], []
        for i in range(len(W)):
            H = reduced(i,sub,y)
            if smooth[i] is None:
                smooth[i] = H
            else:
                smooth[i] = .8*smooth[i]+.2*H
            current = H
            H = smooth[i] if it%4!=0 else H
            shifted = []
            e,U = np.linalg.eigh(H)
            all_groups = {}
            for (kind,j,v),w in zip(tags,seed_w,strict=True):
                if kind==i and w>1.e-12:
                    all_groups.setdefault(j,[]).append(v*np.sqrt(w))
            for j,group in all_groups.items():
                V = np.array(group)
                if i==2:
                    unused,sv,B = np.linalg.svd(V,full_matrices=False)
                    V = sv[:,None]*B
                else:
                    # Align the first ray with the contact, leaving a PSD
                    # remainder without contact, then diagonalize the remainder.
                    if np.linalg.norm(V[:,0])>1.e-6 and it%2==0:
                        u = V[:,0]/np.linalg.norm(V[:,0])
                        v = u.conj()@V
                        V = V-u[:,None]*v
                        unused,sv,B = np.linalg.svd(V,full_matrices=False)
                        V = np.vstack([v,sv[:,None]*B])
                    else:
                        unused,sv,B = np.linalg.svd(V,full_matrices=False)
                        V = sv[:,None]*B
                for ix,v in enumerate(V):
                    weight = np.vdot(v,v).real
                    if weight<(1.e-6 if i==2 else 2.e-6):
                        continue
                    v = v/np.sqrt(weight)
                    if ix<2 and weight>2.e-4:
                        for alt in (j-1,j+1,j-3,j+3,j-6,j+6):
                            if 0<=alt<len(om):
                                gain = np.vdot(v,H[alt]@v).real
                                if gain<0:
                                    shifted.append((gain*weight,i,alt,v))
                    damp = max(4.e-6, -1.15*e[j,0])
                    d = U[j]@((U[j].conj().T@v)/(e[j]+damp))
                    if i!=2 and weight>.0005 and ix<(4 if om[j]==0 else (2 if weight>.02 else 1)):
                        delta = U[j]@((U[j].conj().T@v)*e[j]/(abs(e[j])+[1.e-4,1.e-5,1.e-3][it%3]))
                        basis = [v,delta if it%3 else d] if DIM==2 else [v,d,delta if it%4 else current[j]@v]
                        if MODE=="fast" and DIM==3:
                            ref = history.get((i,j,ix))
                            history[i,j,ix] = v
                            if ref is not None and it%4 in (0,1) and abs(np.vdot(ref,v))>.92:
                                basis = [v,delta if it%4 else d,ref*np.vdot(ref,v)]
                        P = np.linalg.qr(np.stack(basis,axis=1))[0].T
                        spaces.append((i,j,P,weight))
                    else:
                        tags2.append((i,j,v))
                        w2.append(weight)
                        if weight>.0004 and ix<4:
                            d /= np.linalg.norm(d)
                            gain = np.vdot(d,H[j]@d).real
                            if gain<0:
                                extras.append((gain*weight,i,j,d))
            for gain,kind,j,v in sorted(shifted,key=lambda z:z[0])[:4]:
                tags2.append((kind,j,v))
                w2.append(0.)
            for j in np.argsort(e[:,0])[:[2,2,3,6][i]]:
                if e[j,0]<-1.e-8:
                    tags2.append((i,j,U[j,:,0]))
                    w2.append(0.)
        for gain,i,j,v in sorted(extras,key=lambda q:q[0])[:8]:
            tags2.append((i,j,v))
            w2.append(0.)
        nlin = n0+len(tags2)
        n = nlin+QSIZE*len(spaces)
        grid = Grid(A[:,:n0],T,tt,uu,om,n) if MODE in ("lazy","fast") else None
        if grid is None and n>A.shape[1]:
            previous=A[:,:n0].copy()
            A=np.empty((len(t)+1,n+128),order="F")
            A[:,:n0]=previous
        x0 = np.r_[base,w2,np.zeros(n-nlin)]
        cost = np.r_[basecost,np.zeros(n-n0)]
        for i in range(len(W)):
            inds = [n0+l for l,(kind,j,v) in enumerate(tags2) if kind==i]
            ix = [tags2[l-n0][1] for l in inds]
            mats = [np.outer(tags2[l-n0][2].conj(),tags2[l-n0][2]) for l in inds]
            for l,(kind,j,P,weight) in enumerate(spaces):
                if kind!=i:
                    continue
                off = nlin+QSIZE*l
                x0[off] = weight
                Q = np.array([np.outer(P[a].conj(),P[d]) for a,d in zip(*tri)])
                mats.extend((Q+Q.conj().transpose(0,2,1))*diag[:,None,None]/2)
                inds.extend(range(off,off+QSIZE))
                ix.extend([j]*QSIZE)
            if not inds:
                continue
            Q = np.array(mats).reshape(len(mats),-1)
            if grid is None:
                A[:,inds] = columns(i,np.array(ix),Q)
            else:
                tail = np.zeros(len(inds))
                if i==2:
                    tail = abs(W[2][1]@Q.reshape(-1,ds[2],ds[2])[:,:,0].T)
                grid.block(i,inds,ix,Q,tail)
            cost[inds] = Q[:,0].real
        if grid is not None:
            grid.screened = MODE=="fast"
        mat = grid if grid is not None else A[:,:n]
        print('start',it,n,len(spaces),cost@x0+CONTACT**2,time.monotonic()-tic,flush=True)
        x,rows,pvec,gap,err,viol,nits = solve(mat,b,cost,x0,sub[y>1.e-6],y[y>1.e-6],len(spaces),verbose=it==first+1,d=DIM)
        mask = (rows<len(t)) & (pvec>1.e-10)
        sub,y = rows[mask],pvec[mask]
        C = cost@x+CONTACT**2
        base = x[:n0]
        tags = list(tags2)
        seed_w = list(x[n0:nlin])
        for l,(i,j,P,weight) in enumerate(spaces):
            M = np.zeros((DIM,DIM))
            M[tri] = x[nlin+QSIZE*l:nlin+QSIZE*l+QSIZE]/diag
            e,R = np.linalg.eigh(M+np.tril(M,-1).T)
            for ev,v in zip(e,R.T):
                if ev>1.e-12:
                    tags.append((i,j,v@P))
                    seed_w.append(ev)
        mins = {}
        for i,name in enumerate(['E2','E4','Y','E6']):
            mins[name] = np.linalg.eigvalsh(reduced(i,sub,y)).min()
        info = dict(solver='NT-blend',step=it,C=C,min_eig=mins,rows=len(rows),active=len(sub),rays=len(tags),
                    blocks=len(spaces),gap=gap,err=err,max_scaled=viol,iterations=nits,
                    slowest_contact=CONTACT*AMP,next_abs=(grid.tail if grid is not None else A[-1,:n])@x,seconds=time.monotonic()-start)
        print('solution',it,C,viol,err,gap,min(mins.values()),nits,time.monotonic()-tic,flush=True)
        hist.append(info)
        if viol>5.e-7 or err>5.e-6:
            print('insufficient accuracy',flush=True)
            break
        data = dict(X=base,k=k,omega=om,order=order,tt=tt,uu=uu,step=it,price=y,sub=sub)
        for i in range(len(W)):
            use = [l for l,q in enumerate(tags) if q[0]==i and seed_w[l]>1e-12]
            data['W'+str(i)] = W[i]
            data['ids'+str(i)] = np.array([tags[l][1] for l in use],int)
            data['v'+str(i)] = np.array([tags[l][2] for l in use]).reshape(-1,ds[i])
            data['w'+str(i)] = np.array(seed_w)[use]
        np.savez(WORK/'snapshot.npz',**data)
        (WORK/'snapshot.npz').replace(WORK/'priced.npz')
        (WORK/'pricing.log').write_text(json.dumps(hist,allow_nan=False)+'\n')
        if it%2==0:
            np.savez(WORK/f'round{it}.npz',**data)
        if C<=1.09214 or (WORK/'stop').exists():
            break

if __name__=='__main__':
    price(int(sys.argv[1]),resume=Path(sys.argv[2]))
