"""Mellin column pricing + adaptive row exchange. All LP data are floating point."""
import os
import sys
import time
import resource
import signal
import json
import warnings
from pathlib import Path
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csr_matrix

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / 'stage4_probe_m1_infimum'))
from dual_exchange import Archive, vals, meshes, base_rows, hat_cost, local_serial
from build_cert_10938 import laguerre_half_fact as lag, rational, modulation

local_serial()
warnings.filterwarnings('ignore', category=OptimizeWarning, message='Unrecognized options.*')
ARCHIVE = BASE / 'stage3_track_b2_lean_cert/fine_12_13_trim.json'
WORK = Path('.work')
LIMIT = 7 * 1024**2


def raw(t, u, p):
    # Directed kernel at (1,t), divided by t^2. First index is unscaled.
    a = p[:, None]
    b = p * t**2
    s = a * b / (a + b)
    d = 1 + 3 * len(p)
    U = u[:, None]
    mat = np.zeros((len(u), d, d))
    x = s.ravel() * U**2
    gauss = 2*U*(s.ravel()/np.pi)**1.5*np.exp(-x)
    for n in range(5):
        f = (gauss * lag(n, x)).reshape(len(u), len(p), len(p))
        for i in range(max(0, n-2), min(n, 2)+1):
            j = n-i
            mat[:, 1+i::3, 1+j::3] = f*((s/a)**i*(s/b)**j)
    for m in range(3):
        for i, j, v in [(slice(1+m, None, 3), 0, p), (0, slice(1+m, None, 3), b)]:
            z = U**2*v
            mat[:, i, j] = 2*U*(v/np.pi)**1.5*np.exp(-z)*lag(m, z)
    return mat


def whiten(p):
    G = raw(1., np.array([1.e-10]), p)[0, 1:, 1:]/2.e-10
    G = (G+G.T)/2
    norm = 1/np.sqrt(G.diagonal())
    e, V = np.linalg.eigh(G * norm[:, None] * norm)
    keep = e > 1e-6*max(e)
    W = np.zeros((len(G)+1, 1+sum(keep)))
    W[0, 0] = 1
    W[1:, 1:] = norm[:, None]*V[:, keep]/np.sqrt(e[keep])
    return W


def rss():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss


def save_json(file, obj):
    Path(file).write_text(json.dumps(obj, allow_nan=False, separators=(',', ':'))+'\n')


def warm_exchange(mat, b, c, ids, shape):
    """Retain the simplex basis between violated-row additions (SciPy 1.18)."""
    from types import SimpleNamespace
    from scipy.optimize._highspy import _core
    lp = _core._Highs()
    for key, v in [('output_flag',False), ('threads',1), ('primal_feasibility_tolerance',1.e-9),
                   ('dual_feasibility_tolerance',1.e-9), ('solver','simplex')]:
        lp.setOptionValue(key, v)
    lp.addCols(len(c),c,np.zeros_like(c),np.full_like(c,np.inf),0,[],[],[])
    todo = ids
    for ex in range(80):
        X = csr_matrix(mat[todo])
        lp.addRows(len(todo),np.full(len(todo),-np.inf),b[todo],X.nnz,X.indptr,X.indices,X.data)
        lp.run()
        if lp.getModelStatus()!=_core.HighsModelStatus.kOptimal:
            raise ArithmeticError(lp.modelStatusToString(lp.getModelStatus()))
        z = lp.getSolution()
        x = np.asarray(z.col_value)
        r = mat@x-b
        bad = np.flatnonzero(r>5e-8)
        if not len(bad):
            sol = SimpleNamespace(x=x,fun=c@x,slack=-r[ids],
                                  ineqlin=SimpleNamespace(marginals=np.asarray(z.row_dual)))
            return sol,r,ids,ex
        grid = r.reshape(shape)
        wi = grid.argmax(axis=0)*shape[1]+np.arange(shape[1])
        wj = grid.argmax(axis=1)+np.arange(shape[0])*shape[1]
        todo = np.setdiff1d(np.r_[wi[r[wi]>5e-8],wj[r[wj]>5e-8],
                                  bad[np.argsort(r[bad])[-210:]]],ids)
        if not len(todo):
            raise ArithmeticError('infeasible active row')
        ids = np.r_[ids,todo]
    raise ArithmeticError('row exchange limit')


def fit(extended):
    start = time.monotonic()
    ar = Archive()
    W = whiten(ar.p)
    d = W.shape[1]
    tag = 'extended' if extended else 'compatible'
    # Canonical cloud driver needs |omega log t| <= 5 on [1/2,2].
    omega = np.arange(0., 7.01, .5)
    if extended:
        omega = np.r_[omega, 8., 9., 10., 12.]
    k, tt, _ = meshes(2)
    k = np.unique(np.r_[k, np.arange(.035, .14, .003), np.arange(.5, 1.5, .025)])
    k = np.unique(np.round(k*2**32)/2**32)
    k = k[np.r_[np.diff(k) > 1.e-7, True]]
    tt = np.unique(np.r_[tt, np.arange(.19, .25, .002), .9999])
    uu = np.unique(np.r_[k, k[:-1]+.5*np.diff(k)])
    t = np.repeat(tt, len(uu))
    u = np.tile(uu, len(tt))
    scale = np.maximum(.0005, t*t)
    b = -t**3/scale
    c0 = np.r_[1., hat_cost(k), ar.cost]
    P = np.empty((len(t), len(c0)))
    T = np.empty((len(t), d*d))
    for i, a in enumerate(tt):
        sl = slice(i*len(uu), (i+1)*len(uu))
        P[sl] = base_rows(a, uu, k, ar)/scale[sl, None]
        T[sl] = ((W.T @ raw(a, uu, ar.p) @ W).reshape(len(uu), -1)
                 * (a*a/scale[sl, None]))
    ph = np.outer(np.log(t), omega)
    co, si = np.cos(ph), np.sin(ph)
    tags, cols = [], []

    def add(batch):
        if not batch:
            return
        mat = np.stack([np.outer(v.conj(), v).ravel() for j, v in batch])
        ix = [j for j, v in batch]
        C = (T @ mat.real.T) * co[:, ix]
        if extended:
            C -= (T @ mat.imag.T) * si[:, ix]
        tags.extend(batch)
        cols.extend(C.T.copy())

    if extended:
        z = np.load(WORK/'compatible.npz')
        add([(j, v) for j, v, w in zip(z['ids'], z['v'], z['w']) if w>1e-12])
    ids = np.unique(np.r_[np.arange(0, len(t), 53), np.flatnonzero((t == 1)|(u == 0))])
    hist = []
    print(tag, 'mesh', len(tt), len(uu), len(k), 'dimension', d, 'rss', rss(), flush=True)
    for it in range(1, 151):
        c = np.r_[c0, [abs(v[0])**2 for j, v in tags]]
        mat = np.column_stack([P, *cols])
        if extended:
            sol,r,ids,ex = warm_exchange(mat,b,c,ids,(len(tt),len(uu)))
        else:
            for ex in range(80):
                sol = linprog(c, A_ub=csr_matrix(mat[ids]), b_ub=b[ids], bounds=(0, None),
                              method='highs', options={'threads': 1, 'primal_feasibility_tolerance': 1e-9,
                                                      'dual_feasibility_tolerance': 1e-9})
                if not sol.success:
                    raise ArithmeticError(sol.message)
                r = mat@sol.x-b
                bad = np.flatnonzero(r>5e-8)
                if not len(bad):
                    break
                # Both u- and theta-direction maximizers, and the worst joint pairs.
                grid = r.reshape(len(tt), len(uu))
                wi = grid.argmax(axis=0)*len(uu)+np.arange(len(uu))
                wj = grid.argmax(axis=1)+np.arange(len(tt))*len(uu)
                ids = np.unique(np.r_[ids[sol.slack<2e-5], wi[r[wi]>5e-8],
                                       wj[r[wj]>5e-8], bad[np.argsort(r[bad])[-210:]]])
            else:
                raise ArithmeticError('row exchange limit')
        price = np.zeros(len(t))
        price[ids] = -sol.ineqlin.marginals
        sub = np.flatnonzero(price>0)
        D = (T[sub].T@(price[sub, None]*np.column_stack([co[sub], si[sub]]))).T.reshape(-1,d,d)
        new = []
        for j in range(len(omega)):
            M = D[j]+1j*D[len(omega)+j] if extended else D[j]
            H = (M+M.conj().T)*.5
            H[0, 0] += 1.
            ev, V = np.linalg.eigh(H)
            new.extend((ev[i], j, V[:, i]) for i in range(2))
        new.sort(key=lambda z:z[0])
        eig = float(new[0][0])
        w = sol.x[len(c0):]
        stop = ('min_pricing_eig' if eig > -1e-5 else 'rounds' if it == 150 else
                'rss' if rss() >= LIMIT else None)
        elapsed = time.monotonic()-start
        hist.append(dict(round=it, objective=sol.fun, min_pricing_eig=eig, exchanges=ex,
                         max_residual=max(r*scale), active_rows=len(sub), elapsed_s=round(elapsed,3)))
        if it % 10 == 0 or it == 1 or stop:
            print(tag, hist[-1], 'rss', rss(), flush=True)
        # Save each completed iterate so an external timeout needs no further pricing.
        np.savez(WORK/(tag+'.tmp.npz'), k=k, X=sol.x[:len(c0)], w=w, W=W, omega=omega,
                 ids=np.array([j for j,v in tags], dtype=int), v=np.array([v for j,v in tags]))
        os.replace(WORK/(tag+'.tmp.npz'), WORK/(tag+'.npz'))
        save_json(WORK/(tag+'_pricing.json'), dict(history=hist, stop_reason=stop or 'wall_time',
                  rss_KiB=rss(), grid=[len(tt),len(uu)], knots=len(k), omega=list(omega),
                  whitened_dimension=d))
        if stop:
            break
        if len(tags)>155:
            use = np.unique(np.r_[np.flatnonzero(w>1e-12), np.arange(len(tags)-32,len(tags))])
            tags = [tags[i] for i in use]
            cols = [cols[i] for i in use]
        add([(j,v) for e,j,v in new[:9] if e < -1.e-8])
        ids = ids[(sol.slack<2.e-6)|(price[ids]>0)]
        del mat


if __name__ == '__main__':
    if sys.argv[1] not in ('compatible','extended'):
        raise SystemExit('expected compatible or extended')
    signal.alarm(1200)
    fit(sys.argv[1]=='extended')
