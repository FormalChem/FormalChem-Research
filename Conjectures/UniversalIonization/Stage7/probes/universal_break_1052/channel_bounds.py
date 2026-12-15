"""Bochner exchange search and integer verification for four or five channels."""
import json
import sys
from fractions import Fraction as F
from math import comb, factorial
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.signal import find_peaks

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'universal_slope_3ch'
sys.path.insert(0, str(OLD))
from optimize import basis
from verify import S, elementary, enc, plus, neg, mul, ceil

POWERS = ['4.3', '4.4', '4.45', '4.5', '4.55', '4.6', '4.65', '4.7', '4.8']


def search(power, n):
    s = float(power)
    source = min(OLD.glob('candidate_*_extended.json'),
                 key=lambda f: abs(float(f.name.split('_')[1]) - s))
    old = json.loads(source.read_text())
    terms = {(l, kind, float(v)) for l, kind, v, _ in old['terms']}
    for l in range(n):
        terms.update((l, 'cos', float(v)) for v in [*range(0, 47, 2), *range(48, 101, 5)])
        if l:
            terms.update((l, 'exp', v) for v in [abs(s-1-2*l), s+1+2*l, 1., 3., 6., 12., 24.])
    terms = sorted(terms)
    channels = np.array([l for l, _, _ in terms])
    u, t = np.meshgrid(np.linspace(0, 3, 43), np.linspace(-1, 1, 9))
    u, t = u.ravel(), t.ravel()
    uf, tf = np.linspace(0, 3, 3501), np.linspace(-1, 1, 181)
    ku, bu = basis(s, n, uf, terms)
    ang = np.polynomial.legendre.legvander(tf, n-1)
    for it in range(48):
        k, b = basis(s, n, u, terms)
        leg = np.polynomial.legendre.legvander(t, n-1)
        lhs = np.column_stack((b*leg[:, channels], np.ones_like(t)))
        rhs = (k*leg).sum(axis=1)
        sol = linprog([0.]*len(terms)+[-1.], A_ub=lhs, b_ub=rhs, bounds=(0,None),
                      options={'primal_feasibility_tolerance':1e-8,'dual_feasibility_tolerance':1e-8})
        if not sol.success:
            sol = linprog([0.]*len(terms)+[-1.], A_ub=lhs, b_ub=rhs, bounds=(0,None),
                          method='highs-ipm', options={'presolve':False})
        if not sol.success:
            raise ArithmeticError(sol.message)
        weights = sol.x[:-1]
        residual = ku.copy()
        for l in range(n):
            idx = channels == l
            residual[:,l] -= bu[:,idx] @ weights[idx]
        val = residual @ ang.T
        amin = val.argmin(axis=1)
        low = val[np.arange(len(uf)), amin]
        idx = np.r_[0, find_peaks(-low)[0], len(uf)-1]
        idx = idx[low[idx] < sol.x[-1]-1e-6]
        if not len(idx):
            break
        u, t = np.r_[u,uf[idx]], np.r_[t,tf[amin[idx]]]
    # A mesh optimum is only a search heuristic. Only certify() publishes a bound.
    return dict(s=power, channels=n, kappa=str(F(int((min(low)-0.00015)*100000),100000)),
                terms=[[l,k,str(v),f'{w:.10f}'] for (l,k,v),w in zip(terms,weights) if w>1e-9])


def certify(obj):
    s, k, n = F(obj['s']), F(obj['kappa']), obj['channels']
    terms = [(l,t,F(v),F(w)) for l,t,v,w in obj['terms']]
    assert 1<s<=2*n+1 and n in (4,5) and 0<k<1
    assert all(0<=l<n and t in ('exp','cos') and v>=0 and w>=0 for l,t,v,w in terms)
    assert 2*S < 8**19*factorial(19)
    p = s-1
    raw = [(0,'exp',p,(1-k)/2),(0,'exp',-(s+1),F(1,2)),(0,'exp',-p,-k/2)]
    for l in range(1,n):
        raw += [(l,'exp',p-2*l,F(1,2)),(l,'exp',-(s+1+2*l),F(1,2))]
    raw += [(l,t,-v if t=='exp' else v,-w) for l,t,v,w in terms]
    tail = enc((1-k)/2)
    for rate,w in [(2*p,k/2),(p,sum(w for _,_,_,w in terms))]+[
            (v,F(1,2)) for l in range(1,n) for v in (2*l,p+s+1+2*l)]:
        tail=plus(tail,neg(mul(enc(w),elementary('exp',-3*rate))))
    assert tail[0]>0
    # P_l(2x-1) in degree-(n-1) Bernstein basis via its monomial coefficients.
    B = [[enc(sum(F((-1)**(l-h)*comb(l,h)*comb(l+h,h)*comb(j,h),comb(n-1,h))
                  for h in range(min(j,l)+1))) for j in range(n)] for l in range(n)]
    coords=[(l,t,v,enc(w)) for l,t,v,w in raw]
    @lru_cache(None)
    def ordinates(x):
        a=[(0,0)]*n
        for l,t,v,w in coords:
            a[l]=plus(a[l],mul(w,elementary(t,v*x)))
        return [sum(mul(a[l],B[l][j])[0] for l in range(n)) for j in range(n)]
    def positive(v,m,depth=0):
        if min(v)>m: return True
        if min(v[0],v[-1])<=m or depth>=16: return False
        rows=[v]
        while len(rows[-1])>1:
            rows.append([(x+y)//2 for x,y in zip(rows[-1],rows[-1][1:])])
        return (positive([r[0] for r in rows],m,depth+1)
                and positive([r[-1] for r in reversed(rows)],m,depth+1))
    static=enc(sum(abs(w)*v*v for l,t,v,w in raw if t=='cos' or v<=0))[1]
    grow=[(v,enc(abs(w)*v*v)) for l,t,v,w in raw if t=='exp' and v>0]
    todo=[(F(0),F(3),0)]
    count=depthmax=0
    while todo:
        a,b,d=todo.pop()
        M=static+sum(mul(w,elementary('exp',v*b))[1] for v,w in grow)
        loss=M*(b-a)**2/8
        penalty=ceil(loss.numerator,loss.denominator)
        if all(positive(ordinates(x),penalty) for x in (a,b)):
            count+=1
            depthmax=max(depthmax,d)
        else:
            if d>=21: raise ArithmeticError((a,b))
            mid=(a+b)/2
            todo.extend([(a,mid,d+1),(mid,b,d+1)])
    return dict(compact_leaves=count, max_depth=depthmax, tail_lower=str(F(tail[0],S)))

if __name__=='__main__':
    n=int(sys.argv[1])
    for power in sys.argv[2:] or POWERS:
        path=HERE/f'channel_{n}_{power}.json'
        if path.exists():
            obj=json.loads(path.read_text())
        else:
            obj=search(power,n)
        for step in range(8):
            try:
                proof=certify(obj)
                break
            except ArithmeticError:
                obj['kappa']=str(F(obj['kappa'])-F(1,10000))
        else:
            raise ArithmeticError((n,power))
        obj['proof']=proof
        path.write_text(json.dumps(obj,indent=1)+'\n')
        print(n,power,obj['kappa'],proof,flush=True)
