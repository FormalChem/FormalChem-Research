"""Exact Rayleigh–Ritz upper endpoints for the unshifted He4 radial eigenvalues."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import time

from he4_radial import HE4, add, derivative, multiply, scale

UPPER = {0: tuple(map(Q,("-10.41","-7.68"))), 1: (Q("-6.80"),)}
PRECISION = 10**8


def integrate(poly, span):
    return sum(coef*span**(j+1)/(j+1) for j,coef in enumerate(poly))


def minus_tau(grid,trial,ell,tau,problem,angular_scale):
    n = len(trial)
    result = [[Q(0) for _ in trial] for _ in trial]
    for k,(lo,hi) in enumerate(zip(grid,grid[1:])):
        distance = hi-lo
        r = [lo,1]
        r2 = multiply(r,r)
        a = add([problem.beta],r2)
        g0,g1 = problem.screen(lo),problem.screen(hi)
        field = [g0-tau-Q(1,2),(g1-g0)/distance]
        v = [[row[k],(row[k+1]-row[k])/distance] for row in trial]
        u = [multiply(r,row) for row in v]
        ud = [derivative(row) for row in u]
        for i in range(n):
            for j in range(i+1):
                pair = multiply(v[i],v[j])
                terms = add(scale(multiply(a,ud[i],ud[j]),Q(1,2)),
                            multiply(field,r2,pair),
                            scale(multiply(r,pair),-problem.Z*problem.beta),
                            scale(multiply(a,pair),angular_scale*Q(ell*(ell+1),2)))
                result[i][j] += integrate(terms,distance)
    for i in range(n):
        for j in range(i):
            result[j][i] = result[i][j]
    return result


def negative_definite(m):
    pivots = []
    for i,row in enumerate(m):
        pivot = row[i]
        assert pivot < 0, (i,float(pivot))
        pivots.append(pivot)
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                m[j][k] -= m[j][i]*m[i][k]/pivot
    return pivots


def replay(data,problem=HE4,upper=UPPER,angular_scale=Q(1)):
    start = time.monotonic()
    grid = list(map(Q,data["grid"]))
    assert grid[0]==0 and sorted(set(grid))==grid and set(problem.knots)<=set(grid)
    result = []
    for ell,endpoints in upper.items():
        trial = [[Q(a,PRECISION) for a in row] for row in data["v"][str(ell)]]
        assert len(trial)==len(endpoints)
        assert all(len(row)==len(grid) and row[-1]==0 for row in trial)
        for k,tau in enumerate(endpoints):
            pivots = negative_definite(minus_tau(grid,trial[:k+1],ell,tau,problem,angular_scale))
            result.append(dict(ell=ell,k=k,strict_upper=str(tau),
                               last_ldl_pivot=float(pivots[-1])))
    print(json.dumps(dict(status="replayed",levels=result,intervals=len(grid)-1,
                          seconds=time.monotonic()-start),indent=2))


def propose(problem=HE4,upper=UPPER,angular_scale=Q(1),mesh_count=450):
    import numpy as np
    from scipy.linalg import eigh_tridiagonal
    mesh = .35*np.sinh(np.linspace(0,np.arcsinh(128/.35),mesh_count))
    grid = sorted({Q(round(x*10**7),10**7) for x in mesh}|set(problem.knots))
    edges = np.array(grid,dtype=float)
    r = edges[1:-1]
    a = float(problem.beta)
    dx = np.diff(edges)
    mid = (edges[1:]+edges[:-1])/2
    mass = (dx[:-1]+dx[1:])/2
    weight = (a+mid**2)/dx
    diag = .5*(weight[1:]+weight[:-1])/mass - .5-problem.Z*a/r
    diag += np.interp(r,np.array(problem.knots,dtype=float),np.array(problem.field,dtype=float))
    off = -.5*weight[1:-1]/np.sqrt(mass[:-1]*mass[1:])
    vectors = {}
    for ell,endpoints in upper.items():
        angular = float(angular_scale)*ell*(ell+1)/2*(1+a/r**2)
        e,V = eigh_tridiagonal(diag+angular,off,select="i",select_range=(0,len(endpoints)-1),
                                lapack_driver="stebz")
        result = []
        for vec in V.T:
            y = vec/(np.sqrt(mass)*r)
            y0 = y[0]/(1-problem.Z*r[0]) if ell==0 else 0.
            rounded = np.rint(np.r_[y0,y,0.]*PRECISION).astype(int)
            result.append(rounded.tolist())
        vectors[str(ell)] = result
        print("numerical radial levels",ell,e,flush=True)
    return dict(grid=list(map(str,grid)),v=vectors)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--propose",action="store_true")
    args = parser.parse_args()
    if args.propose:
        args.output.write_text(json.dumps(propose(),separators=(",",":"))+"\n")
    replay(json.loads(args.output.read_text()))
