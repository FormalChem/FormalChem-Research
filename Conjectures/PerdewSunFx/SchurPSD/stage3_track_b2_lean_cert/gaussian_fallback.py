"""Search a smaller noncontact fallback for the existing bilinear proof."""
from pathlib import Path
import sys
import json
import warnings
from fractions import Fraction as F
from scipy.optimize import linprog, OptimizeWarning
from scipy import sparse
import numpy as np

here = Path(__file__).resolve().parent
work = here/'.work'
src = here.parent/'m1_push_1174'
lean = here.parent/'lean'/'PerdewSunSchurPSD'
sys.path.insert(0,str(src))
import gen_lean_m1 as old

warnings.filterwarnings('ignore',category=OptimizeWarning)
Q = old.UNIT
K = list(range(0,17))+list(range(18,33,2))+list(range(36,65,4))+[72,80,88,96]
H = 65536
slabs = [(Q*i//32,Q*j//32) for i,j in zip([1,2,4,8,12,16,20,24,28],[2,4,8,12,16,20,24,28,32])]


def lp(c,A,b,bounds):
    active = np.unique(np.r_[np.linspace(0,len(b)-1,360,dtype=int),np.arange(len(b)-200,len(b))])
    for _ in range(40):
        sol = linprog(c,A_ub=sparse.csr_matrix(A[active]),b_ub=b[active],bounds=bounds,
                      options={'threads':1,'primal_feasibility_tolerance':1e-9})
        if not sol.success: raise ValueError(sol.message)
        res = A@sol.x-b
        res[active] = -np.inf
        bad = np.flatnonzero(res>1e-8)
        if not len(bad):
            return sol,active
        active = np.unique(np.r_[active,bad[np.argsort(res[bad])[-120:]]])
    raise ValueError('row exchange')


def search(widths,margin):
    w = np.array(widths,dtype=float)
    knots = np.array(K)/64.
    ts = np.unique(np.r_[np.geomspace(1/32,.2,16),np.linspace(.2,1,71)])
    us = np.unique(np.r_[knots,np.linspace(0,1.5,190),np.geomspace(.001,.28,32)])
    t,u = (v.ravel() for v in np.broadcast_arrays(ts[:,None],us))
    def hats(x):
        i = np.clip(np.searchsorted(knots,x,side='right')-1,0,len(K)-2)
        slope = (x-knots[i])/(knots[i+1]-knots[i])
        out = np.zeros((len(x),len(K)))
        out[np.arange(len(x)),i] = 1-slope
        out[np.arange(len(x)),i+1] = slope
        return out[:,:-1]
    fixed = np.column_stack([-u*(1+t),-hats(u)/t[:,None]**3-hats(u*t)*t[:,None]**3])
    c = np.zeros(len(K))
    c[0] = 1.
    c[1:] += 4*np.pi/6*np.diff(knots)*(2*knots[:-1]+knots[1:])
    c[2:] += 4*np.pi/6*np.diff(knots)[:-1]*(knots[:-2]+2*knots[1:-1])
    rhs = -1-margin*(.25+.75*t*t)*np.clip((1.45-u)/.2,0,1)
    mats = np.array([old.pair_term_f(p,q,t,u)/t**3 for p in w for q in w])
    dirs = np.eye(len(w))
    cols = fixed
    penalty = .000035
    for step in range(36):
        add = np.array([np.outer(v,v).ravel() for v in dirs[cols.shape[1]-len(K):]])
        cols = np.column_stack([cols,(add@mats).T])
        sol,rows = lp(np.r_[c,np.full(len(dirs),penalty)],cols,rhs,(0,None))
        gram = (mats[:,rows]@sol.ineqlin.marginals).reshape((len(w),len(w)))
        vals,V = np.linalg.eigh((gram+gram.T)/2)
        if vals[-1] < penalty+1e-8 or step==35: break
        dirs = np.vstack([dirs,V.T[vals>penalty+1.e-8]])
    G = (dirs.T*sol.x[len(K):])@dirs
    ev,V = np.linalg.eigh(G)
    C = np.rint(128*np.sqrt(np.maximum(0,ev[::-1]))[:,None]*V.T[::-1]).astype(int)
    C = C[np.any(C!=0,axis=1)]
    G = C.T@C
    d = G.ravel()@mats/16384
    floor = [max(1/H,(1-.57*k)/32768) for k in knots[:-1]]
    sol,rows = lp(c,fixed,rhs-d,[(0,None)]+[(a,None) for a in floor])
    alpha = int(np.ceil((sol.x[0]+.00015)*4096))
    h = np.ceil((sol.x[1:]+.000018)*H).astype(int).tolist()+[0]
    return dict(w=widths,C=C.tolist(),alpha=alpha,knots=K,h=h,margin=margin)


def objective(z):
    return F(z['alpha'],4096)+4*F(314159265359,10**11)*sum(F((b-a)*((2*a+b)*c+(2*b+a)*d),6*64*64*H)
        for a,b,c,d in zip(K,K[1:],z['h'],z['h'][1:]))


def matrix(z):
    C = np.array(z['C'])
    return [[int(v)*(Q//16384) for v in row] for row in C.T@C]


def tail(z):
    G = matrix(z)
    w = z['w']
    cost = 0
    for i,p in enumerate(w):
        for j,q in enumerate(w):
            v = G[i][j]
            cost += (max(0,v)+max(0,-v)/18)/Q*(2*q/p)**2.5
    return z['alpha']/4096-2*cost/32768


def cover(z):
    G = matrix(z)
    k = [n*Q//64 for n in K]
    h = [n*Q//H for n in z['h']]
    trees = []
    counts = []
    for tl,th in slabs:
        slab = []
        leaves = 0
        for ul,uh in zip(k,k[1:]+[2*Q]):
            tr,c,_ = old.build_tree(z['w'],G,z['alpha']*Q//4096,k,h,tl,th,ul,uh)
            slab.append((ul,uh,tr))
            leaves += c
        trees.append(slab)
        counts.append(leaves)
    return trees,counts


if __name__=='__main__':
    for w in [(3,7,13),(3,7,17),(3,6,12,22),(3,7,13,23),(2,4,8,16),(3,6,11,19),(3,5,9,16),(2,4,7,13,21)]:
        z = search(w,.002)
        name = '_'.join(map(str,w))
        (work/('g'+name+'.json')).write_text(json.dumps(z))
        print(w,'objective',float(objective(z)),'tail',tail(z),'rank',len(z['C']),flush=True)
