"""Reweight PSD directions and box constraints on hard boxes (including Farkas).

The LP samples are for finding multipliers only. They are never inputs to
the proof: the scalar inequalities must hold on the full continuous ranges.
"""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack, vstack
from geometry import (constraints, factor_row, factors, product, CROSS, DIAG,
                      D, geometry, LIMIT, U, supports)


def refit(mask, box, order, cert, slack=0.003):
    directions = []
    scales = []
    for kind, v, _, form in factors(mask, box, cert):
        v = np.array(v, dtype=float)
        norm = max(abs(v))
        if not norm:
            scales.append(0)
            directions.append({})
            continue
        scale = 1/norm
        row, _, mult = factor_row(kind, v*scale, form)
        denom = 12*(D if kind == 'local' else 1)
        directions.append({k: x*mult/denom for k, x in row.items()})
        scales.append(scale)
    for (_, a), (_, b), div in constraints(box, order):
        directions.append({k: v/div for k, v in product(a,b).items()})
    # Variables are the nonconstant coefficients of g, the 28 scalar
    # constants, the common virial coefficient, and the row multipliers.
    rr, cc, vv = zip(*((k,i,x) for i,r in enumerate(directions) for k,x in r.items() if x))
    mat = coo_matrix((vv, (rr,cc)), shape=(435,len(directions))).tocsr()
    ix = [0,*range(1,29),*DIAG,*CROSS]
    eq = hstack([-eye(435, 464), mat[ix]])
    rhs = np.zeros(435)
    bounds = [(None,None)]*57 + [(0,0)]*378 + [(None,None)]*29 + [(0,None)]*len(directions)
    cost = np.zeros(len(bounds))
    cost[464:] = 1
    # Cap the target below -U8 to avoid unbounded rays on infeasible boxes.
    q = np.linspace(*np.array(box).T/D, 41).T
    extra = []
    for step in range(12):
        rows = [(i, u) for i, points in enumerate(q) for u in points] + extra
        edges, xs = map(np.array, zip(*rows))
        inv = xs**-3
        col = np.column_stack([edges+1, edges+29, edges+435, np.full(len(rows),463)])
        data = np.column_stack([xs, xs**2, -np.ones(len(rows)), -2*(inv**2-inv)])
        ineq = coo_matrix((data.ravel(), (np.repeat(np.arange(len(rows)),4), col.ravel())),
                          shape=(len(rows),len(bounds)))
        target = np.zeros(len(bounds))
        target[0] = 1
        target[435:463] = 1
        result = linprog(cost, vstack([ineq, target[None,:]]),
                         np.r_[inv**2-2*inv, LIMIT/U-slack], eq, rhs,
                         bounds, method='highs', options={'presolve': True})
        if not result.success:
            if slack > 0.00002:
                return refit(mask, box, order, cert, 0.00002)
            raise ValueError(f'{mask} LP {result.message}')
        z = result.x
        n = len(scales)
        fit = ({j: np.sqrt(w)*scales[j] for j,w in enumerate(z[464:464+n]) if w>0},
               {j: w for j,w in enumerate(z[464+n:]) if w>0}, z[463])
        terms, g, v = geometry(mask, box, order, cert, 0, fit)
        margin = LIMIT - g[0] - 81*sum(max(0, g[j]) for j in CROSS)
        for level in range(3):
            scalars = supports(g, v, box, level)
            gap = margin - sum(s[0] for s in scalars)
            if gap > 0:
                return terms, v, scalars, gap/U
        for i, (_,x,y,_) in enumerate(scalars):
            roots = np.roots([2*y/U,x/U,0,0,0,6*(U+v)/U,0,0,-6*(U+2*v)/U])
            extra.extend((i, a.real) for a in roots if abs(a.imag)<1e-8 and box[i][0]<a.real*D<box[i][1])
    raise ValueError(f'{mask}: LP did not give a strict integer bound, gap={gap/U}')
