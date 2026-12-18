"""Optimize the exact worst diagonal and phase analytically, then search the edge ratios."""
from functools import lru_cache
from math import factorial
import json

import mpmath as mp
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

from quartic import EDGES


def divdiff(nodes):
    nodes = sorted(nodes)
    t = [mp.exp(v) for v in nodes]
    for k in range(1,len(nodes)):
        t = [mp.exp(x)/factorial(k) if nodes[i+k]==x else (t[i+1]-t[i])/(nodes[i+k]-x)
             for i,x in enumerate(nodes[:-k])]
    return t[0]


def weight(h,n):
    h = tuple(mp.mpf(str(x)) for x in h)
    @lru_cache(None)
    def w(idx):
        nodes = [h[k] for k in idx]
        if n is None:
            avg = 6*divdiff(nodes)
        else:
            a = sorted(mp.exp(x/n) for x in nodes)
            # [a0,...,a3] x^(n+3) = h_n(a0,...,a3).
            t = [v**(n+3) for v in a]
            for k in range(1,4):
                t = [mp.binomial(n+3,k)*x**(n+3-k) if a[i+k]==x
                     else (t[i+1]-t[i])/(a[i+k]-x) for i,x in enumerate(a[:-k])]
            avg = t[0]/mp.binomial(n+3,3)
        return avg-mp.exp(sum(nodes)/4)
    return lambda *idx:w(tuple(sorted(idx)))


def constants(w):
    # No exponentially small coefficients are converted directly to floats.
    lw = lambda *idx:float(mp.log(w(*idx)))
    v = [lw(i,i,*[j for j in range(3) if j!=i]) for i in range(3)]
    same = [lw(i,i,j,j) for i,j in EDGES]
    diag = [[lw(i,i,i,j),lw(i,j,j,j)] for i,j in EDGES]
    return np.array(v),np.array(same),np.array(diag)


def ratio(const, free):
    v,same,ends = const
    p = np.array([free[0],free[1],0.])
    edge_entries = ends+p[:,None]
    dg = np.logaddexp([edge_entries[0,0],edge_entries[0,1],edge_entries[1,1]],
                      [edge_entries[1,0],edge_entries[2,0],edge_entries[2,1]])
    scaled = np.eye(3)
    for t,(i,j) in enumerate(EDGES):
        scaled[i,j] = scaled[j,i] = .5*np.exp(same[t]+p[t]-(dg[i]+dg[j])/2)
    lc = logsumexp(np.r_[same+2*p-np.log(2),v+[p[0]+p[1],p[0]+p[2],p[1]+p[2]]])
    vec = np.exp(v+(p.sum()-dg-lc)/2)
    return float(vec@np.linalg.solve(scaled,vec))


def run():
    mp.mp.dps = 105
    rng = np.random.default_rng(85717)
    for n in (None,1,2,3,4,7,12,24,50,250,10000):
        for scale in (.1,1,5,10,25,50,100,350):
            for midpoint in (.0001,.02,.25,.5,.85,.9999):
                h = [-scale,-midpoint*scale,0]
                const = constants(weight(h,n))
                bound = max(45,scale)
                starts = np.vstack((np.zeros(2), rng.uniform(-bound,bound,(18,2))))
                samples = [ratio(const,x) for x in starts]
                x = starts[np.argmax(samples)]
                sol = minimize(lambda z:-ratio(const,z),x,method='Nelder-Mead',
                               bounds=[(-bound,bound)]*2,options={'maxiter':180})
                r = -sol.fun
                print(json.dumps(dict(n=n,h=h,ratio=r,log_p=sol.x.tolist(),calls=sol.nfev)),flush=True)
                if r>1+1e-9:
                    raise ArithmeticError('ratio above one: independently verify before interpreting')


if __name__=='__main__':
    run()
