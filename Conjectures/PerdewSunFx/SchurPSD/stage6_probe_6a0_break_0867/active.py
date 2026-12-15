"""Numerical restricted SDP predictor-corrector with incremental row exchange.
Search only. Uses Nesterov-Todd scaling in each real symmetric coefficient block.
"""
import time
import numpy as np
from scipy.linalg import cho_factor,cho_solve


def solve_once(A,b,c,init,rows,blocks,d=2,steps=85):
    start = time.monotonic()
    tri = np.tril_indices(d)
    i,j = tri
    w = np.sqrt(1.+(i!=j))
    q = len(i)
    n = A.shape[1]
    l = n-q*blocks
    def pack(a):
        return (a[:,i,j]*w).ravel()
    def mat(a):
        v = np.empty((blocks,d,d))
        v[:,i,j] = v[:,j,i] = a.reshape(blocks,q)/w
        return v
    def tr(a):
        return a.swapaxes(-1,-2)
    def sym(a):
        return .5*(a+tr(a))
    bj = np.arange(blocks)[:,None,None]
    cols = l+np.arange(blocks*q).reshape(blocks,q)
    x = init.copy()
    x[:l] = np.maximum(x[:l],.0001)
    x[l:] += pack(np.tile(np.eye(d)*.01,(blocks,1,1)))
    full = np.ascontiguousarray(A[rows])
    s = np.maximum(b[rows]-full@x,.01)
    y = np.full(len(rows),1./len(rows))
    z = c+full.T@y
    z[:l] = np.maximum(c[:l],.01)
    e,U = np.linalg.eigh(mat(z[l:]))
    Z = np.tile(np.eye(d),(blocks,1,1))
    best = None
    score = np.inf
    def maxstep(a,da,f,df,m,rho):
        h = np.linalg.eigvalsh(m/Dsq[:,:,None]/Dsq[:,None,:]).min()
        return min(1.,rho/max(1.e-30,-h,-np.min(da/a),-np.min(df/f)))
    checked = -1
    for it in range(steps):
        X = mat(x[l:])
        z[l:] = pack(Z)
        rp = b[rows]-full@x-s
        rd = c+full.T@y-z
        gap = s@y+x@z
        mu = gap/(len(rows)+l+d*blocks)
        err = gap+np.max(abs(rd))+np.max(abs(rp))
        if err < 3.e-5 and (it >= checked+4 or err<5.e-9):
            checked = it
            r = A.partial(x,b) if hasattr(A,'partial') and A.pool is not None else A@x-b
            r[rows] = -1.
            bad = np.flatnonzero(r>4.e-8)
            if len(bad):
                grid = r[:-1].reshape(-1,431)
                ii = np.argmax(grid,axis=0)*431+np.arange(431)
                jj = np.argmax(grid,axis=1)+np.arange(len(grid))*431
                add = np.unique(np.r_[ii[r[ii]>2.e-8],jj[r[jj]>2.e-8],bad[np.argsort(r[bad])[-180:]]])
                rows = np.r_[rows,add]
                full = np.vstack([full,A[add]])
                s = np.r_[s,np.maximum(1.e-7,np.minimum(1.e-3,r[add]))]
                y = np.r_[y,np.minimum(1.e-6,mu/s[-len(add):])]
                score = np.inf
                continue
        if err<score:
            score = err
            best = (x.copy(),rows.copy(),y.copy(),gap,err,it)
        if err<5.e-9 or (it>20 and err>score*100.):
            break
        try:
            L = np.linalg.cholesky(X)
            ev,U = np.linalg.eigh(sym(tr(L)@Z@L))
            D = np.sqrt(np.maximum(ev,1.e-32))
            Dsq = np.sqrt(D)
            R = (L@U)/Dsq[:,None,:]
            V = np.linalg.inv(R)
            W = tr(V)@V
            K = (W[bj,i[:,None],i]*W[bj,j[:,None],j]+W[bj,i[:,None],j]*W[bj,j[:,None],i])*w[:,None]*w/2
            scale = y/s
            M = full*np.sqrt(scale)[:,None]
            B = M.T@M
            B[cols[:,:,None],cols[:,None,:]] += K
            B.flat[0:l*(n+1):n+1] += z[:l]/x[:l]
            diag = 1/np.sqrt(B.diagonal())
            B *= diag[:,None]
            B *= diag
            try:
                fac = cho_factor(B,lower=True,check_finite=False)
            except np.linalg.LinAlgError:
                B.flat[::n+1] += 2.e-14
                fac = cho_factor(B,lower=True,check_finite=False)
        except np.linalg.LinAlgError:
            break
        def direction(tau=0.,aff=None):
            dc = np.eye(d)*((tau/D)[:,:,None])
            f = (tau-y*rp)/s
            g = tau/x[:l]
            if aff is not None:
                dx,ds,dy,dz,aa,bb = aff
                dc -= (aa@bb+bb@aa)/(D[:,:,None]+D[:,None,:])
                f -= ds*dy/s
                g -= dx[:l]*dz/x[:l]
            rhs = -c-full.T@f
            rhs[:l] += g
            rhs[l:] += pack(tr(V)@dc@V)
            dx = diag*cho_solve(fac,diag*rhs,check_finite=False)
            p = full@dx
            ds = rp-p
            dy = f-y+scale*p
            dz = g-z[:l]-z[:l]*dx[:l]/x[:l]
            aa = sym(V@mat(dx[l:])@tr(V))
            bb = dc-np.eye(d)*D[:,:,None]-aa
            return dx,ds,dy,dz,aa,bb
        aff = direction()
        dx,ds,dy,dz,aa,bb = aff
        ap = maxstep(s,ds,x[:l],dx[:l],aa,1.)
        ad = maxstep(y,dy,z[:l],dz,bb,1.)
        ga = (s+ap*ds)@(y+ad*dy)+(x[:l]+ap*dx[:l])@(z[:l]+ad*dz)
        ga += np.sum((np.eye(d)*D[:,:,None]+ap*aa)*(np.eye(d)*D[:,:,None]+ad*bb))
        sigma = np.clip(ga/gap,0.,.92)**3
        dx,ds,dy,dz,aa,bb = direction(mu*max(1.e-5,sigma),aff)
        ap = maxstep(s,ds,x[:l],dx[:l],aa,.98)
        ad = maxstep(y,dy,z[:l],dz,bb,.98)
        x += ap*dx
        s += ap*ds
        y += ad*dy
        z[:l] += ad*dz
        Z += ad*sym(tr(V)@bb@V)
    if best is None:
        raise ArithmeticError('no SDP iterate')
    return best


def solve(A,b,c,init,sub,price,blocks,verbose=False,d=2):
    start = time.monotonic()
    r = b-A@init
    if getattr(A,'screened',False):
        A.pool = np.unique(np.r_[sub,np.flatnonzero(r<.00025),len(b)-1])
        if verbose:
            print('pool',len(A.pool),flush=True)
        A.dense = A[A.pool]
    rows = np.unique(np.r_[sub,len(b)-1,np.flatnonzero(r<1.e-6)])
    best,score = None,np.inf
    for k in range(5):
        x,rs,y,gap,err,it = solve_once(A,b,c,init,rows,blocks,d=d)
        rows = rs
        r = A@x-b
        violation = r.max()
        if verbose:
            print('solve',k,it,len(rows),c@x,gap,err,violation,round(time.monotonic()-start,3),flush=True)
        if err+violation<score:
            score = err+violation
            best = x,rs,y,gap,err,violation,k
        if violation<8.e-8 and err<1.e-6:
            break
        bad = np.flatnonzero(r[:-1]>4.e-8)
        if not len(bad):
            if err>1.e-6 and k<2:
                continue
            break
        if getattr(A,'screened',False):
            A.pool = np.unique(np.r_[A.pool,np.flatnonzero(r>-.00002)])
            A.dense = A[A.pool]
        grid = r[:-1].reshape(-1,431)
        i = np.argmax(grid,axis=0)*431+np.arange(431)
        j = np.argmax(grid,axis=1)+np.arange(len(grid))*431
        rows = np.unique(np.r_[len(b)-1,rows,
                               i[r[i]>2.e-8],j[r[j]>2.e-8],bad[np.argsort(r[bad])[-300:]]])
    return best
