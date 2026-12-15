"""Exact certificates for every n and the continuous limit on multi-label log-spectral boxes."""
from fractions import Fraction as Q
from functools import lru_cache
from math import floor,log2,sqrt
from pathlib import Path
from itertools import product
import json
import sys

import clarabel
import numpy as np
from scipy import sparse

from intervals import exponential, quartic_weight
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'general_m_frontier'))
import gauge


@lru_cache(None)
def layout(d):
    return gauge.model(4,d)


def target_bounds(grid, lo, hi, rad):
    # For a fixed word, monotonicity in integer n follows from leave-one-out Jensen
    # conditional on a uniform Dirichlet vector; n=None denotes its limit.
    _,_,eqs = layout(len(grid))
    extra = 2*(exponential(rad).bounds()[1]-1)  # max grid label is zero
    return [(4*(quartic_weight(tuple(sorted(grid[i] for i in w)),hi).bounds()[0]-extra),
             4*(quartic_weight(tuple(sorted(grid[i] for i in w)),lo).bounds()[1]+extra))
            for w,_ in eqs]


def margin_data(blocks,eqs,bounds,scales,axis):
    centers = [(a+b)/2 for a,b in bounds]
    errors = [Q(0)]*len(scales)
    for (a,b),(_,row) in zip(bounds,eqs):
        error = (b-a)/(2*sum(c*scales[i] for i,c in row.items()))
        for i in row:
            errors[i] = error
    costs = [[sum(errors[i] for i in row) for row in block] for block in blocks]
    return centers,errors,costs


def solve(grid,lo,hi,rad):
    blocks,words,eqs = layout(len(grid))
    bounds = target_bounds(grid,lo,hi,rad)
    row_of = {i:r for r,(_,row) in enumerate(eqs) for i in row}
    count = len(words)
    ends = len(eqs)+count
    mat = sparse.lil_matrix((ends,count+1))
    rhs = np.zeros(ends)
    scales = [None]*count
    axis = []
    for block in blocks:
        # Use rational dyadic coordinate scaling, including exact row-sum bounds.
        v = []
        for j in block.diagonal():
            a,b = bounds[row_of[j]]
            v.append(Q(2)**round(log2(float((a+b)/8))/2))
        axis.append(v)
        for i,j in product(range(len(v)),repeat=2):
            scales[block[i,j]] = v[i]*v[j]
    center,_,costs = margin_data(blocks,eqs,bounds,scales,axis)
    for r,(ctr,(_,row)) in enumerate(zip(center,eqs)):
        rhs[r] = 1
        for i,c in row.items():
            mat[r,i] = float(c*scales[i]/ctr)
    r = len(eqs)
    cones = [clarabel.ZeroConeT(r)]
    for block,penalty in zip(blocks,costs):
        for j in range(len(block)):
            for i in range(j+1):
                mat[r,block[i,j]] = -1 if i==j else -sqrt(2)
                if i==j:
                    mat[r,-1] = 1
                    rhs[r] = -float(penalty[i])
                r += 1
        cones.append(clarabel.PSDTriangleConeT(len(block)))
    p = np.zeros(count+1)
    p[-1] = -1
    settings = clarabel.DefaultSettings()
    settings.max_threads = 1
    settings.verbose = False
    sol = clarabel.DefaultSolver(sparse.csc_matrix((count+1,count+1)),p,mat.tocsc(),
                                 rhs,cones,settings).solve()
    if sol.x[-1]<1e-10:
        return None
    g = [Q(format(x,'.15g'))*s for x,s in zip(sol.x,scales)]
    for ctr,(_,row) in zip(center,eqs):
        i = max(row,key=lambda j:scales[j]*row[j])
        g[i] += (ctr-sum(c*g[j] for j,c in row.items()))/row[i]
    cert = dict(grid=list(map(str,grid)),lo=lo,hi=hi,radius=str(rad),grams=list(map(str,g)),
                axes=[list(map(str,v)) for v in axis])
    return dict(**cert,verified=verify(cert))


def verify(cert):
    grid = tuple(map(Q,cert['grid']))
    bounds = target_bounds(grid,cert['lo'],cert['hi'],Q(cert['radius']))
    blocks,words,eqs = layout(len(grid))
    axis = [list(map(Q,v)) for v in cert['axes']]
    g = list(map(Q,cert['grams']))
    scales = [None]*len(g)
    for b,ax in zip(blocks,axis):
        assert all(v>0 for v in ax)
        for i,j in product(range(len(ax)),repeat=2):
            scales[b[i,j]] = ax[i]*ax[j]
    center,err,cost = margin_data(blocks,eqs,bounds,scales,axis)
    for ctr,(_,row) in zip(center,eqs):
        assert sum(c*g[i] for i,c in row.items())==ctr
    pivots = []
    for b,penalty in zip(blocks,cost):
        mat = [[g[v]/scales[v] - (penalty[i] if i==j else 0)
                for j,v in enumerate(row)] for i,row in enumerate(b)]
        vals = gauge.ldl(mat)
        if vals is None:
            raise ValueError('rational positivity failed')
        pivots.extend(vals)
    return dict(blocks=len(blocks),equations=len(eqs),scaled_minimum_LDL_pivot=float(min(pivots)))


def cover(grid,rad,lo=1,hi=None):
    record = solve(grid,lo,hi,rad)
    if record is not None:
        print(json.dumps(record),flush=True)
        return
    if lo==hi:
        raise ValueError(f'uncovered domain {grid} {rad} {lo} {hi}')
    split = (max(2,lo*2) if hi is None else (lo+hi)//2)
    cover(grid,rad,lo,split)
    cover(grid,rad,split+1,hi)


if __name__=='__main__':
    grids = ([((-50,-25,0),Q(1,10**27))] if '--large' in sys.argv else
             [((-2,-1,0),Q(1,10000)),((-4,-3,-2,-1,0),Q(1,1000000)),
              ((-8,-3,0),Q(1,100000))])
    for grid,rad in grids:
        cover(tuple(map(Q,grid)),rad)

