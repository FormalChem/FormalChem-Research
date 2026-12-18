"""Propose and replay rational Riccati radial-index bounds for the He4 screen."""
import argparse
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import zip_longest
import json
from math import comb
from pathlib import Path
import time

from he4_geometry import BETA, FIELD, KN

THRESHOLDS = ((0,0,Q("-10.5"),-10.42), (0,1,Q("-7.71"),-7.70),
              (1,0,Q("-6.90"),-6.85))
X = [0,1]
@dataclass(frozen=True)
class RadialProblem:
    Z: int
    beta: Q
    knots: tuple
    field: tuple

    def screen(self,r):
        k = bisect_right(self.knots,r)-1
        if k == len(self.knots)-1:
            return self.field[-1]
        lo,hi = self.knots[k:k+2]
        left,right = self.field[k:k+2]
        return left+(r-lo)*(right-left)/(hi-lo)


HE4 = RadialProblem(2,BETA,KN,FIELD)


def add(*terms):
    return [sum(row) for row in zip_longest(*terms,fillvalue=0)]


def scale(poly,k):
    return [k*x for x in poly]


def multiply(*terms):
    result = [1]
    for row in terms:
        new = [0]*(len(result)+len(row)-1)
        for i,x in enumerate(result):
            for j,y in enumerate(row):
                new[i+j] += x*y
        result = new
    return result


def derivative(poly):
    return [i*z for i,z in enumerate(poly) if i] or [0]


def affine(poly,lo,width):
    return [width**k*sum(poly[j]*comb(j,k)*lo**(j-k) for j in range(k,len(poly)))
            for k in range(len(poly))]


def bernstein(poly,lo,hi,max_depth=8):
    degree = len(poly)-1
    powers = affine(poly,lo,hi-lo)
    coefficients = [sum(powers[j]*Q(comb(i,j),comb(degree,j)) for j in range(i+1))
                    for i in range(degree+1)]
    def recursive(row,depth):
        if min(row) >= 0:
            return 1
        if min(row[0],row[-1]) < 0 or depth == 0:
            return 0
        left,right = [row[0]],[row[-1]]
        while len(row)>1:
            row = [(a+b)/2 for a,b in zip(row,row[1:])]
            left.append(row[0])
            right.append(row[-1])
        lcount = recursive(left,depth-1)
        rcount = recursive(right[::-1],depth-1) if lcount else 0
        return lcount+rcount if lcount and rcount else 0
    return recursive(coefficients,max_depth)


def tail(ell,tau,alpha,problem,end):
    a = [problem.beta,0,1]
    tail_field = min((problem.screen(end),*
                      (value for r,value in zip(problem.knots,problem.field) if r>end)))
    return add(scale(multiply(X,a),-2*problem.Z*problem.beta),
               scale(multiply(X,X,a),2*(tail_field-tau)),[0,0,0,0,-1],
               scale(multiply(a,a),ell*(ell+1)-alpha*(alpha-1)))


def residual(ell,tau,cuts,lo,zlo,hi,zhi,problem):
    a = [problem.beta,0,1]
    screen = problem.screen
    z1 = (zhi-zlo)/(hi-lo)
    z = [zlo-z1*lo,z1]
    gp = (screen(hi)-screen(lo))/(hi-lo)
    g = [screen(lo)-gp*lo-tau,gp]
    p = multiply(*[[-cut,1] for cut in cuts])
    pd = derivative(p)
    pdd = derivative(pd)
    base = add(scale(a,-2*problem.Z*problem.beta),scale(multiply(X,a,g),2),[0,0,0,-1])
    numerator = add(scale(add(pd,multiply(z,p)),2*(ell+1)),
                    multiply(X,add(pdd,scale(multiply(z,pd),2),
                                   multiply(add(derivative(z),multiply(z,z)),p))))
    return add(multiply(base,p,p),scale(multiply(a,a,p,numerator),-1))


def replay_level(level,ell,ncut,tau,problem=HE4):
    cuts = list(map(Q,level["cuts"]))
    assert cuts == sorted(set(cuts)) and len(cuts) == ncut and all(c>0 for c in cuts)
    grid = [(Q(r),Q(z)) for r,z in level["knots"]]
    table = dict(grid)
    end, z_end = grid[-1]
    alpha = Q(level["tail_power"])
    assert grid[0][0] == 0 and all(a<b for (a,_),(b,_) in zip(grid,grid[1:]))
    assert all(r in table for r in problem.knots if r < end)
    assert table[0] == -Q(problem.Z)/(ell+1)+sum(1/c for c in cuts)
    for c in cuts:
        assert c < end and table[c] == -Q(ell+1)/c-sum(1/(c-d) for d in cuts if d!=c)
    assert z_end == (alpha-ell-1)/end-sum(1/(end-c) for c in cuts)
    assert all(t>=0 for t in affine(tail(ell,tau,alpha,problem,end),end,1))
    counts = []
    for (lo,zlo),(hi,zhi) in zip(grid,grid[1:]):
        counts.append(bernstein(residual(ell,tau,cuts,lo,zlo,hi,zhi,problem),lo,hi))
        assert counts[-1], (ell,tau,lo,hi)
    return dict(ell=ell if isinstance(ell,int) else str(ell),cuts=ncut,tau=str(tau),knots=len(grid),bernstein_leaves=sum(counts),
                end=str(end),tail_power=str(alpha))


def proposal(ell,ncut,tau,raised,problem=HE4):
    from math import exp,log
    import numpy as np
    from scipy.integrate import solve_ivp
    knots = np.array(problem.knots,dtype=float)
    values = np.array(problem.field,dtype=float)
    def numeric_g(r):
        return np.interp(r,knots,values)
    def ode(s,state):
        r = exp(s)
        a = float(problem.beta)+r*r
        weighted_v = 2*((numeric_g(r)-raised)*r*r-float(problem.Z*problem.beta)*r)/a-(r*r/a)**2
        weighted_v += ell*(ell+1)
        u,rate = state
        return rate,rate+weighted_v*u

    def zero(s,state):
        return state[0]

    start = 1e-6
    k = ell+1
    correction = -problem.Z/k
    solution = solve_ivp(ode,(log(start),log(180)),[1+correction*start,k+(k+1)*correction*start],
                         rtol=2e-12,atol=1e-12,max_step=.02,dense_output=True,events=zero)
    rounded = lambda value: Q(round(float(value)*10**10),10**10)
    cuts = [Q(round(exp(s)*10**15),10**15) for s in solution.t_events[0]]
    assert len(cuts) == ncut, (ell,ncut,tau,raised,cuts)
    max_knot = Q(0)
    ends = (6,8,10,12,16,24,32,48,64,100,150,160,170)
    for end in ends:
        u,rate = solution.sol(log(end))
        alpha = rounded(rate/u)
        if all(t>=0 for t in affine(tail(ell,tau,alpha,problem,Q(end)),Q(end),1)):
            max_knot = Q(end)
            break
    assert max_knot, (ell,tau)
    grid = {Q(0):-Q(problem.Z)/k+sum(1/c for c in cuts)}
    grid[max_knot] = (alpha-k)/max_knot-sum(1/(max_knot-c) for c in cuts)
    for c in cuts:
        grid[c] = -Q(k)/c-sum(1/(c-d) for d in cuts if d!=c)

    def add(r):
        if r in grid:
            return
        near = next((c for c in cuts if abs(r-c)<Q(1,1000)),None)
        if near is None or abs(r-near)>Q(1,2000):
            u,rate = solution.sol(log(float(r)))
            value = (rate/u-k)/float(r)-sum(1/float(r-c) for c in cuts)
        if near is not None:
            f = float(near)
            a = float(problem.beta)+f*f
            charge = float(problem.Z*problem.beta)
            angular = float(ell*(ell+1))
            potential = ((numeric_g(f)-raised-charge/f)/a
                         - f*f/(2*a*a)+angular/(2*f*f))
            j = int(np.searchsorted(knots,f))
            slope = (values[j]-values[j-1])/(knots[j]-knots[j-1]) if j<len(knots) else 0.
            derivative = ((slope+charge/f**2)/a
                          -2*f*(numeric_g(f)-raised-charge/f)/a**2
                          -f/a**2+2*f**3/a**3-angular/f**3)
            delta = float(r-near)
            regular = 2*potential*delta/3+derivative*delta**2/2
            limit = regular-float(k)/float(r)-sum(1/float(r-c) for c in cuts if c!=near)
            blend = min(1.,max(0.,2-2000*abs(delta)))
            value = limit if abs(r-near)<=Q(1,2000) else blend*limit+(1-blend)*value
        grid[r] = rounded(value)

    for r in problem.knots[1:]:
        if r<max_knot:
            add(r)
    for r in np.expm1(np.linspace(0,np.log1p(float(max_knot)/.16),90))*.16:
        rq = rounded(r)
        if 0<rq<max_knot and all(abs(rq-c)>Q(1,5000) for c in cuts):
            add(rq)
    ordered = sorted(grid)
    todo = [(a,b,0) for a,b in zip(ordered,ordered[1:])]
    while todo:
        a,b,depth = todo.pop()
        if bernstein(residual(ell,tau,cuts,a,grid[a],b,grid[b],problem),a,b):
            continue
        if depth >= 14:
            raise ValueError((ell,tau,a,b,float(a),float(b)))
        mid = (a+b)/2
        add(mid)
        todo.extend([(a,mid,depth+1),(mid,b,depth+1)])

    # Greedily merge intervals within each affine segment of the screen.
    ordered = sorted(grid)
    required = {r for r in problem.knots if r<max_knot}|set(cuts)|{max_knot}
    result = [ordered[0]]
    while result[-1] != max_knot:
        i = bisect_right(ordered,result[-1])
        j = i
        while ordered[j] not in required:
            j += 1
        a = result[-1]
        for b in reversed(ordered[i:j+1]):
            if bernstein(residual(ell,tau,cuts,a,grid[a],b,grid[b],problem),a,b,2):
                result.append(b)
                break
        else:
            result.append(ordered[i])
    return dict(cuts=[str(c) for c in cuts],tail_power=str(alpha),
                knots=[[str(r),str(grid[r])] for r in result])


def replay(path):
    start = time.monotonic()
    infos = json.loads(Path(path).read_text())
    assert len(infos) == len(THRESHOLDS)
    radial = [replay_level(info,ell,ncut,tau)
              for info,(ell,ncut,tau,_) in zip(infos,THRESHOLDS)]
    print(json.dumps(dict(status="replayed",radial=radial,seconds=time.monotonic()-start),indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data")
    parser.add_argument("--propose",action="store_true")
    args = parser.parse_args()
    if args.propose:
        data = [proposal(*threshold) for threshold in THRESHOLDS]
        Path(args.data).write_text(json.dumps(data,indent=2)+"\n")
    replay(args.data)
