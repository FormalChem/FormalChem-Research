"""Exact rational four-radius certificate with a positive semidefinite angular support."""
import argparse
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import time

BETA = Q(4)
B = Q("1.85")
D = Q("1.56")
RATE = Q(".30")
TARGET = Q(25)
KN = tuple(map(Q, ("0", ".12", ".27", ".43", ".62", ".85", "1.12", "1.45",
                   "1.85", "2.35", "3", "4", "5.5")))
FIELD = tuple(map(Q, ("0", "-.25", "-.55", "-.9", "-1.6", "-2.45", "-3.4",
                      "-4.3", "-5.05", "-5.7", "-6.1", "-6.45", "-6.65")))
PAIRS = tuple(combinations(range(4), 2))
MAX_R = Q(400)
PRECISION = 10**7
OUTER_C = Q(15, 13)
assert OUTER_C**2 <= Q(4, 3)


def screen(r):
    k = bisect_right(KN, r)-1
    if k == len(KN)-1:
        return FIELD[-1]
    return FIELD[k]+(FIELD[k+1]-FIELD[k])*(r-KN[k])/(KN[k+1]-KN[k])


def moment_tangent(x):
    if x < B:
        return -x/(2*D*B), -1/(2*D*B)
    return (x-B)**2-1/(2*D), 2*(x-B)


def cube_bracket(q, grid=PRECISION):
    assert q > 0
    target = q.numerator*grid**3//q.denominator
    high = 1 << ((target.bit_length()+2)//3)
    low = 0
    while high-low>1:
        middle = (high+low)//2
        if middle**3<=target:
            low = middle
        else:
            high = middle
    if high**3<=target:
        low = high
    assert low**3<=target<(low+1)**3
    return Q(low,grid), Q(low+1,grid)


def tangent_triangle(a, b, beta):
    total = a+b
    numerator = a*a+b*b+beta
    y = numerator/total
    denom = numerator/total**2
    return y, 2*a/total-denom, 2*b/total-denom


def pos_support(box, K=None, subset=(), outer=False):
    lo, hi = zip(*box)
    mid = tuple((a+b)/2 for a,b in box)
    dmom, slope = moment_tangent(mid[0])
    const = RATE*(dmom-slope*mid[0])
    line = [Q(-2)]*4
    line[0] += RATE*slope
    quad = [Q(0)]*4
    if outer:
        for i in range(1,4):
            line[i] += OUTER_C

    for i,j in PAIRS:
        a,b = mid[i],mid[j]
        if i in subset and j in subset:
            coef = cube_bracket(K[i][j])[0]
            p,q = cube_bracket(BETA+a*a+b*b)
            scale = 2*coef/q
            dx,dy = scale*a,scale*b
            # Coefficients of tangent are rounded down. The maximum error
            # on the negative sides is explicitly subtracted.
            const += Q(3,2)*coef*p*p-dx*a-dy*b
            const -= 2*coef*(1/p-1/q)*(a*(a-lo[i])+b*(b-lo[j]))
        else:
            beta = BETA
            if outer and i > 0:
                # Only the constant numerator remains after the three-body bound.
                total = hi[i]+hi[j]
                y = 2*beta/total-beta*(a+b)/total**2
                dx = dy = -beta/total**2
            else:
                y,dx,dy = tangent_triangle(a,b,Q(0))
                total = hi[i]+hi[j]
                y += 2*beta/total-beta*(a+b)/total**2
                dx -= beta/total**2
                dy -= beta/total**2
            const += y-dx*a-dy*b
        line[i] += dx
        line[j] += dy

    for i in subset:
        quad[i] = -sum(K[i][j] for j in subset)/2
    for i in range(4):
        interior = KN[bisect_right(KN,lo[i]):bisect_right(KN,hi[i])]
        const += min(line[i]*r+quad[i]*r*r-screen(r) for r in (lo[i],hi[i],*interior))
    return const


def tail_bound():
    # Inner-to-outer homogeneous terms >= q_j-q_1.
    # The other three pairs contribute >= OUTER_C*(q2+q3+q4).
    # All screen knots are nonpositive. Complete the square in q1.
    assert all(g <= 0 for g in FIELD)
    return (OUTER_C-1)*MAX_R-5*B-Q(25)/(4*RATE)-RATE/(2*D)


def normalize(box):
    lo, hi = map(list, zip(*box))
    for i in range(1,4):
        lo[i] = max(lo[i],lo[i-1])
    for i in range(2,-1,-1):
        hi[i] = min(hi[i],hi[i+1])
    return tuple(zip(lo,hi))


def split(box, axis):
    low,high = box[axis]
    mid = (low+high)/2
    return [normalize(box[:axis]+(sub,)+box[axis+1:]) for sub in ((low,mid),(mid,high))]


def gram(factors):
    return tuple(tuple(sum(Q(v[i]*v[j], PRECISION**2) for v in factors)
                       for j in range(4)) for i in range(4))


def propose(box, subset, warm=None):
    import numpy as np
    from scipy.optimize import minimize
    center = np.array([float((lo+hi)/2) for lo,hi in box])[list(subset)]
    ij = np.triu_indices(len(subset), 1)
    a,b = center[ij[0]],center[ij[1]]
    w = (4+a*a+b*b)**(2/3)
    kinetic = center**2

    def fun(x):
        v = np.exp(x)
        third = v**3
        cross = w*v[ij[0]]*v[ij[1]]
        remainder = -.5*(kinetic@third)*sum(third)
        grad = -1.5*third*(kinetic*sum(third)+kinetic@third)
        np.add.at(grad, ij[0], 1.5*cross)
        np.add.at(grad, ij[1], 1.5*cross)
        return -(1.5*sum(cross)+remainder), -grad

    shell = np.median(center)
    scale = ((4+2*shell**2)/(np.sqrt(8/3)*shell)**3)**(1/6)
    initial = np.full(len(subset), np.log(scale))
    if warm and all(warm[i] for i in subset):
        initial = np.log(np.array([warm[i]/PRECISION for i in subset]))/3
    opt = minimize(fun, initial, jac=True, method="L-BFGS-B",
                   bounds=[(-10,8)]*len(subset),
                   options={"maxiter":25,"ftol":1e-8,"gtol":1e-6})
    vec = [0]*4
    for i,v in zip(subset,np.exp(3*opt.x)):
        vec[i] = max(1,round(v*PRECISION))
    return [vec]


def propose_full(box):
    """Generate a factorization of a dual PSD support from a trial angle minimizer."""
    import numpy as np
    from scipy.optimize import minimize
    r = np.array([float((lo+hi)/2) for lo,hi in box])
    i,j = np.triu_indices(4,1)
    ri,rj = r[i],r[j]
    w = 4+ri**2+rj**2
    product = ri*rj
    gap = (ri-rj)**2
    tetra = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],dtype=float)
    square = np.array([[1,0,.03],[0,1,.02],[-1,0,.04],[0,-1,.02]],dtype=float)
    def angles(x):
        v = x.reshape(4,3)
        norm = np.linalg.norm(v,axis=1)
        u = v/norm[:,None]
        z = np.sum(u[i]*u[j],axis=1)
        d = np.sqrt(np.maximum(1e-20,gap+2*product*(1-z)))
        delta = w*product/d**3
        return u,z,d,delta,norm

    def objective(x):
        u,z,d,delta,norm = angles(x)
        grad = np.zeros_like(u)
        np.add.at(grad,i,delta[:,None]*u[j])
        np.add.at(grad,j,delta[:,None]*u[i])
        grad = (grad-u*np.sum(u*grad,axis=1)[:,None])/norm[:,None]
        return w@(1/d),grad.ravel()

    best = min((minimize(objective,x.ravel(),jac=True,method="L-BFGS-B",
                         options={"maxiter":70,"ftol":1e-11,"gtol":1e-7})
                for x in [tetra,square]),key=lambda sol:sol.fun)
    u,z,d,delta,norm = angles(best.x)
    M = np.zeros((4,4))
    M[i,j] = M[j,i] = delta
    np.fill_diagonal(M,-np.sum(M*(u@u.T),axis=1))
    vals,vectors = np.linalg.eigh(M)
    factors = np.sqrt(np.maximum(vals,0))[:,None]*vectors.T/r[None,:]
    factors = np.rint(factors*PRECISION).astype(int).tolist()
    return [row for row in factors if any(row)]


def search(output, maximum):
    root = ((Q(0),MAX_R),)*4
    active = [(root,"",None)]
    accepted = []
    lowest = None
    processed = 0
    fail = None
    start = time.monotonic()
    assert tail_bound() >= TARGET
    while active and processed < maximum:
        box,path,parent = active.pop()
        processed += 1
        low = pos_support(box, outer=True)
        source = "outer"
        factors = []
        if low < TARGET:
            low = pos_support(box)
            source = "triangle"
        if low < TARGET:
            mid = [(a+b)/2 for a,b in box]
            options = [tuple(i for i,r in enumerate(mid) if 3*r >= mid[-1]), tuple(range(4)), (1,2,3)]
            subsets = list(dict.fromkeys(s for s in options if len(s) >= 2))
            if parent:
                prev_subset, prev_factors = parent
                bound = pos_support(box, gram(prev_factors), prev_subset)
                if bound >= TARGET:
                    low, source, factors = bound, list(prev_subset), prev_factors
            if low < TARGET and max(float(b-a)/(float(a)+1) for a,b in box) < .9:
                for subset in subsets:
                    trial = propose(box, subset, parent[1][0] if parent and parent[0]==subset and len(parent[1])==1 else None)
                    support = gram(trial)
                    bound = pos_support(box, support, subset)
                    if bound > low:
                        low, source, factors = bound, list(subset), trial
                    if low >= TARGET:
                        break
                if low < TARGET and max(float(b-a)/(float(a)+1) for a,b in box) < .28:
                    trial = propose_full(box)
                    support = gram(trial)
                    if all(support[i][j]>0 for i,j in PAIRS):
                        bound = pos_support(box, support, tuple(range(4)))
                        if bound > low:
                            low, source, factors = bound, list(range(4)), trial
        if low >= TARGET:
            accepted.append([path, source, factors])
            lowest = low if lowest is None else min(lowest,low)
            continue
        if len(path) >= 75:
            fail = {"box":[[str(x),str(y)] for x,y in box], "lower":float(low), "path":path}
            break
        axis = max(range(4),key=lambda i:(box[i][1]-box[i][0])/(1+box[i][0]))
        if factors:
            parent = (tuple(source),factors)
        children = split(box,axis)
        active.extend((boxes,path+str(2*axis+j),parent) for j,boxes in reversed(list(enumerate(children))))
        if processed % 5000 == 0:
            print(processed,len(accepted),len(active),round(time.monotonic()-start,2),flush=True)
    info = dict(status="certified" if not active and fail is None else "partial",
                target=str(TARGET), tail_bound=str(tail_bound()), processed=processed,
                leaves=len(accepted), max_depth=max((len(x[0]) for x in accepted),default=0),
                smallest_slack=float(lowest-TARGET) if lowest is not None else None,
                unvisited=len(active), fail=fail, seconds=time.monotonic()-start,
                records=accepted)
    Path(output).write_text(json.dumps(info,separators=(",",":"))+"\n")
    print({k:v for k,v in info.items() if k!="records"},flush=True)


def replay(output):
    start = time.monotonic()
    info = json.loads(Path(output).read_text())
    assert info["status"] == "certified"
    assert Q(info["target"]) == TARGET and tail_bound() >= TARGET
    records = {row[0]:row[1:] for row in info["records"]}
    assert len(records) == len(info["records"]) == info["leaves"]
    internal = {}
    for path in records:
        for i,char in enumerate(path):
            axis = int(char)//2
            assert axis < 4
            assert internal.setdefault(path[:i],axis) == axis
    active = [(((Q(0),MAX_R),)*4,"")]
    seen = set()
    lowest = None
    while active:
        box,path = active.pop()
        if path not in records:
            axis = internal[path]
            active.extend((child,path+str(2*axis+j)) for j,child in enumerate(split(box,axis)))
            continue
        assert path not in internal
        source,factors = records[path]
        if source in ("outer","triangle"):
            assert not factors
            bound = pos_support(box,outer=source=="outer")
        else:
            assert source == sorted(set(source)) and set(source) <= set(range(4))
            assert len(source) >= 2 and factors and all(len(v)==4 for v in factors)
            K = gram(factors)
            assert all(K[i][j] > 0 for i,j in combinations(source,2))
            bound = pos_support(box,K,source)
        assert bound >= TARGET, (path,bound)
        lowest = bound if lowest is None else min(lowest,bound)
        seen.add(path)
    assert seen == set(records)
    print(dict(status="replayed", leaves=len(seen), depth=max(map(len,seen)),
               smallest_slack=float(lowest-TARGET), seconds=time.monotonic()-start))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output")
    parser.add_argument("--max-nodes",type=int,default=500000)
    parser.add_argument("--replay",action="store_true")
    args = parser.parse_args()
    replay(args.output) if args.replay else search(args.output,args.max_nodes)
