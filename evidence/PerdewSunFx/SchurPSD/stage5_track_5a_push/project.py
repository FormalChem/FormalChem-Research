"""Active subspaces for Hermitian columns, PSD over real combinations of complex directions."""
import time
import clarabel as cb
import numpy as np
import scipy.sparse as sp


def subspace(tags,x,Hs,A,b,sub,columns,n0,basecost,hist,it,start):
    # At each occupied frequency take a leading singular vector, its
    # preconditioned negative gradient and the corresponding lowest mode.
    n = len(x)
    use = np.r_[np.arange(n0),n0+np.flatnonzero(x[n0:]>1.e-9)]
    rows = np.unique(np.r_[len(b)-1,sub,np.flatnonzero(A[:,:n]@x-b > -6.e-9)])
    cost = list(basecost)
    cost.extend(abs(tags[l-n0][2][0])**2 for l in use[n0:])
    nlin = len(cost)
    mats = [A[np.ix_(rows,use)]]
    tri = np.tril_indices(3)
    diag = np.sqrt(1.+(tri[0]!=tri[1]))
    spaces = []
    for i in (0,1,3):
        H,e,U = Hs[i]
        for j in sorted({j for kind,j,v in tags if kind==i}):
            V = np.array([v*np.sqrt(w) for (kind,o,v),w in zip(tags,x[n0:]) if
                          kind==i and o==j and w>1.e-10])
            if not len(V) or np.linalg.norm(V)<.045:
                continue
            v = np.linalg.svd(V,full_matrices=False)[2][0]
            d = U[j]@((U[j].conj().T@v)/(np.maximum(e[j],0)+.0001))
            P = np.linalg.qr(np.stack([v,d,U[j,:,0]],axis=1))[0].T
            Q = np.array([np.outer(P[l].conj(),P[r]) for l,r in zip(*tri)])
            Q = ((Q+Q.conj().transpose(0,2,1))*diag[:,None,None]/2).reshape(6,-1)
            mats.append(columns(i,np.full(6,j),Q)[rows])
            spaces.append((i,j,P))
            cost.extend(Q[:,0].real)
    n = len(cost)
    settings = cb.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 2
    settings.direct_solve_method = 'faer'
    settings.tol_gap_abs = settings.tol_gap_rel = settings.tol_feas = 1.e-9
    cones = [cb.NonnegativeConeT(len(rows)+nlin)]+[cb.PSDTriangleConeT(3) for _ in spaces]
    mat = sp.vstack([sp.csc_matrix(np.hstack(mats)),-sp.eye(n)],format='csc')
    sol = cb.DefaultSolver(sp.csc_matrix((n,n)),np.array(cost),mat,np.r_[b[rows],np.zeros(n)],cones,settings).solve()
    vec = np.array(sol.x)
    hist.append(dict(solver='Clarabel',status=str(sol.status),blocks=len(spaces),step=it,
                     restricted_C=sol.obj_val+2**-30,rows=len(rows),seconds=time.monotonic()-start))
    print(hist[-1],flush=True)
    out = []
    for l,(i,j,P) in enumerate(spaces):
        M = np.zeros((3,3))
        M[tri] = vec[nlin+6*l:nlin+6*l+6]/diag
        e,R = np.linalg.eigh(M+np.tril(M,-1).T)
        for ev,v in zip(e,R.T):
            if ev>1.e-7:
                out.append((i,j,v@P))
    return out
