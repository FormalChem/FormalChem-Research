"""Propose PSD directions by solving a convex local model for the active factor gradients."""
import time
import numpy as np
from scipy.linalg import cho_factor,cho_solve


def qp(G,g,B,c,ref):
    # min y' G y / 2 + g'y, y>=0, c+B'y>=0.
    n,m = B.shape
    y = np.maximum(ref,1.e-6)
    x = np.maximum(c+B.T@y,1.e-5)
    z = np.full(m,.001)
    s = np.full(n,.001)
    best,err = None,np.inf
    for it in range(50):
        r = c+B.T@y-x
        h = g+G@y-B@z-s
        gap = y@s+x@z
        res = gap+max(abs(r))+max(abs(h))
        if res<err:
            best,err = y.copy(),res
        if res<1.e-9 or (it>18 and res>err*500):
            break
        mu = gap/(m+n)
        M = B*np.sqrt(z/x)
        D = G+M@M.T
        D.flat[::n+1] += s/y
        scale = 1./np.sqrt(D.diagonal())
        D *= scale
        D *= scale[:,None]
        try:
            fac = cho_factor(D,lower=True,check_finite=False)
        except np.linalg.LinAlgError:
            D.flat[::n+1] += 1.e-13
            fac = cho_factor(D,lower=True,check_finite=False)
        def step(tau=0.,aff=None):
            a = tau/y
            b = (tau-z*r)/x
            if aff is not None:
                dy,dx,dz,ds = aff
                a -= dy*ds/y
                b -= dx*dz/x
            rhs = a+B@b-g-G@y
            dy = scale*cho_solve(fac,scale*rhs,check_finite=False)
            p = B.T@dy
            dx = p+r
            dz = b-z-z/x*p
            ds = a-s-s/y*dy
            return dy,dx,dz,ds
        def length(a,da,b,db,f):
            return min(1.,f/max(1.e-30,-np.min(da/a),-np.min(db/b)))
        aff = step()
        dy,dx,dz,ds = aff
        ap = length(y,dy,x,dx,1.)
        ad = length(z,dz,s,ds,1.)
        ga = (x+ap*dx)@(z+ad*dz)+(y+ap*dy)@(s+ad*ds)
        sigma = np.clip(ga/gap,0.,.95)**3
        dy,dx,dz,ds = step(mu*max(sigma,1.e-5),aff)
        ap = length(y,dy,x,dx,.98)
        ad = length(z,dz,s,ds,.98)
        y += ap*dy
        x += ap*dx
        z += ad*dz
        s += ad*ds
    return best,err


def propose(t,om,sub,y,basecost,base,A,b,T,tags,weights,reduced,lam):
    tic = time.monotonic()
    # Keep the highest priced rows. Include all spectral factors in the
    # fixed part and vary their leading singular directions in the model.
    pick = np.argsort(-y)[:510]
    rows = sub[pick]
    n = len(rows)
    B = A[rows,:len(base)]
    g = -B@base
    G = np.zeros((n,n))
    terms = []
    for i in range(len(T)):
        H = reduced(i,sub,y)
        e,U = np.linalg.eigh(H)
        d = H.shape[1]
        F = T[i][rows].reshape(n,d,d)
        for j in sorted({j for kind,j,v in tags if kind==i}):
            V = np.array([v*np.sqrt(w) for (kind,o,v),w in zip(tags,weights)
                          if kind==i and j==o and w>1.e-10])
            if not len(V):
                continue
            u,sv,P = np.linalg.svd(V,full_matrices=False)
            use = np.flatnonzero(sv>1.e-3)[:10]
            if not len(use):
                continue
            V = (P[use]*sv[use,None]).T.copy()
            phase = np.exp(1j*om[j]*np.log(t[rows]))
            # Each row contains (J_k V) in the curvature eigenbasis.
            D = (.5*phase[:,None,None])*(F@V)
            D += (.5*phase.conj()[:,None,None])*(F.swapaxes(1,2)@V)
            invsqrt = 1./np.sqrt(np.maximum(e[j],0)+lam)
            R = U[j].conj().T*invsqrt[:,None]
            E = (R@D).reshape(n,-1)
            L = R[:,0,None]*V[0]
            terms.append((i,j,V,R,E,L))
            X = np.ascontiguousarray(E).view(float)
            G += 2*(X@X.T)
            g += 2*X@np.ascontiguousarray(L).view(float).ravel()
    ref,err = qp(G,g,B,basecost,y[pick])
    print('tangent',lam,n,err,time.monotonic()-tic,flush=True)
    out = {}
    for i,j,V,R,E,L in terms:
        dv = -R.conj().T@((ref@E).reshape(L.shape)+L)
        for k in range(V.shape[1]):
            v = V[:,k]
            a = np.linalg.norm(v)
            if a>1.e-5:
                out[i,j,k] = (v/a,dv[:,k]/a)
    return out
