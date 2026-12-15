"""Quartic Schur ratio on the positive projective edge orthant. CPU only."""
from functools import lru_cache
from pathlib import Path
import argparse
import json
import sys

import mpmath as mp
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

R2 = Path(__file__).resolve().parent.parent / "general_m_frontier_r2"
sys.path.insert(0, str(R2))
from quartic import EDGES, Poly, quintic
from reduced_search import weight as r2_weight


def weights(alpha, beta, n):
    # Shift each tuple separately to retain relative precision on the low edge.
    h = (mp.mpf(0), -alpha, -alpha-beta)

    @lru_cache(None)
    def entry(idx):
        shift = max(h[i] for i in idx)
        w = r2_weight(tuple(h[i]-shift for i in idx), n)
        return mp.exp(shift)*w(0,1,2,3)

    return lambda *idx: entry(tuple(sorted(idx)))


def polynomials(w):
    # det M has a positive mixed-discriminant expansion. Compute c*det M
    # directly, independent of the subtracted adjugate term in quintic().
    p = [Poly({tuple(int(i==j) for j in range(3)): mp.mpf(1)}) for i in range(3)]
    d = [Poly() for _ in range(3)]
    c = Poly()
    off = []
    for e,(i,j) in enumerate(EDGES):
        d[i] += p[e].scaled(w(i,i,i,j))
        d[j] += p[e].scaled(w(i,j,j,j))
        half = w(i,i,j,j)/2
        off.append(p[e].scaled(half))
        c += (p[e]*p[e]).scaled(half)
    for i in range(3):
        j,k = [a for a in range(3) if a!=i]
        u,v = [e for e,pair in enumerate(EDGES) if i in pair]
        c += (p[u]*p[v]).scaled(w(i,i,j,k))
    det = d[0]*d[1]*d[2] + (off[0]*off[1]*off[2]).scaled(2)
    for e,(i,j) in enumerate(EDGES):
        det -= d[3-i-j]*off[e]*off[e]
    q = det*c
    assert all(v>=0 for v in q.values())
    return quintic(w), q


def direct(w, logp):
    p = [mp.exp(a) for a in [*logp,0]]
    m = mp.matrix(3)
    c = mp.mpf(0)
    v = mp.matrix([w(i,i,*[a for a in range(3) if a!=i]) for i in range(3)])
    for e,(i,j) in enumerate(EDGES):
        m[i,i] += p[e]*w(i,i,i,j)
        m[j,j] += p[e]*w(i,j,j,j)
        m[i,j] = m[j,i] = p[e]*w(i,i,j,j)/2
        c += p[e]*m[i,j] + v[3-i-j]*p[(e+1)%3]*p[(e+2)%3]
    # Correlation scaling also works when the absolute scales differ by exp(1000).
    axes = [mp.sqrt(m[i,i]) for i in range(3)]
    z = mp.matrix([v[i]*mp.sqrt(mp.fprod(p)/c)/axes[i] for i in range(3)])
    corr = mp.matrix([[m[i,j]/(axes[i]*axes[j]) for j in range(3)] for i in range(3)])
    return mp.fdot(z,mp.lu_solve(corr,z))


def estimate(n, a, b, refine):
    # Affects both the divided differences and cancellation in quintic coefficients.
    mp.mp.dps = 130 + int(float(a+b)*.57) + max(0, int(-6*mp.log10(min(a,b))))
    w = weights(a,b,n)
    gap,den = polynomials(w)
    keys = [k for k in den if den[k]>0]
    xy = np.array([k[:2] for k in keys],float)
    ld = np.array([float(mp.log(den[k])) for k in keys])
    lg = np.array([float(mp.log(abs(gap[k]))) if gap[k] else -np.inf for k in keys])
    sg = np.array([int(mp.sign(gap[k])) for k in keys])

    def loggap(t):
        q = xy@t
        aa = lg+q
        scale = np.max(aa)
        terms = np.exp(aa-scale)
        s = np.dot(sg,terms)
        if s < 1.e-9*sum(terms):
            # Cancellation-sensitive objectives use the original arbitrary-precision coefficients.
            u,v = map(mp.mpf,t)
            g = mp.fsum(gap[k]*mp.exp(k[0]*u+k[1]*v) for k in keys)
            if g<=0:
                rr=direct(w,(u,v))
                raise ArithmeticError(('nonpositive evaluated gap',n,str(a),str(b),t.tolist(),mp.nstr(1-rr,50)))
            return float(mp.log(g))-logsumexp(ld+q)
        return scale+np.log(s)-logsumexp(ld+q)

    # Include perturbations on both collision faces and spectral-separation scales.
    width = max(36.,float(a+b)/2+8, -float(mp.log(min(a,b)))*1.5+6)
    knots = np.unique(np.r_[[-width,-width/2,-width/4,-8,0,8,width/4,width/2,width]])
    candidates = np.array([(x,y) for x in knots for y in knots])
    ranks = sorted(range(len(candidates)),key=lambda i:loggap(candidates[i]))
    starts = [candidates[ranks[0]],np.zeros(2)]
    for i in ranks:
        if all(np.max(abs(candidates[i]-s))>width/4 for s in starts):
            starts.append(candidates[i])
        if len(starts)>=4:
            break
    runs = [minimize(loggap,s,method='Nelder-Mead',options=dict(maxiter=230,xatol=2.e-7,fatol=1.e-13,initial_simplex=np.array([s,s+[1,0],s+[0,1]]))) for s in starts]
    sol = min(runs,key=lambda s:s.fun)
    t = tuple(map(mp.mpf,sol.x))
    polished = False
    if refine:
        # The gradient and Hessian of log of a homogeneous polynomial are
        # the mean exponent and its covariance (signed terms are allowed).
        def derivatives(poly,monomials):
            weights=[poly[k]*z for k,z in zip(keys,monomials)]
            mass=mp.fsum(weights)
            av=[mp.fsum(k[i]*z for k,z in zip(keys,weights))/mass for i in (0,1)]
            cov=mp.matrix([[mp.fsum(k[i]*k[j]*z for k,z in zip(keys,weights))/mass-av[i]*av[j]
                            for j in (0,1)] for i in (0,1)])
            return mp.matrix(av),cov
        for _ in range(15):
            powers=[[mp.exp(j*z) for j in range(5)] for z in t]
            mons=[powers[0][k[0]]*powers[1][k[1]] for k in keys]
            g,h=derivatives(gap,mons)
            gg,hh=derivatives(den,mons)
            try:
                step=mp.lu_solve(h-hh,g-gg)
            except ZeroDivisionError:
                break
            if max(abs(z) for z in step)>3:
                break
            t=tuple(s-d for s,d in zip(t,step))
            if max(abs(z) for z in step)<mp.mpf('1e-65'):
                polished=True
                break
    r=direct(w,t)
    x,y=map(mp.exp,t)
    terms=[x**k[0]*y**k[1] for k in keys]
    s=mp.fsum(gap[k]*v for k,v in zip(keys,terms))/mp.fsum(den[k]*v for k,v in zip(keys,terms))
    assert s>0 and abs((1-r)-s)<mp.mpf('1e-55')*s
    return dict(n=n or 'infinity',alpha=mp.nstr(a,8),beta=mp.nstr(b,8),rho_lower=mp.nstr(r,75),one_minus_ratio=mp.nstr(s,55),
                log_p12_over_p23=mp.nstr(t[0],40),log_p13_over_p23=mp.nstr(t[1],40),digits=mp.mp.dps,
                mp_stationary=polished,starts=len(starts),negative_coefficients=sum(v<0 for v in gap.values()))


def cases():
    roots=['1e-10','0.1','1','8','50','300']
    grid={(a,b) for a in roots for b in roots}
    for s in ('1e-20','1e-6','4','30','100','1000'):
        grid.add((s,s))
    for v in [('1e-24','1'),('1','1e-24'),('50','1000'),('1000','50'),('300','1000'),('1000','300')]:
        grid.add(v)
    return sorted(grid,key=lambda z:(float(z[0]),float(z[1])))


if __name__=='__main__':
    names=argparse.ArgumentParser()
    names.add_argument('n',type=str)
    args=names.parse_args()
    n=None if args.n=='inf' else int(args.n)
    for a,b in cases():
        mp.mp.dps=110
        out=estimate(n,mp.mpf(a),mp.mpf(b),True)
        print(json.dumps(out),flush=True)
