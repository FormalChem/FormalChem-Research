"""Concentric-shell dual verification. Only the last convex subdivision uses
fixed-point endpoints, rounded outwards by integer arithmetic. No fitted
objective, floating-point grid, or scipy ODE result enters a bound.
"""
import argparse
import json
import sys
import subprocess
import math
import os
import re
import resource
import time
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
from math import comb

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "2"
import numpy as np
import flint
from flint import arb as A, arb_poly as P, arb_mat as M, arb_series, ctx, fmpq

ROOT = Path(__file__).resolve().parent
CASES = ("lane2", "lane3", "lane4", "p08", "p064")
ctx.prec = 256
ctx.threads = 2
X = P([0, 1])
PI = A.pi()


def check(prop, label):
    if not prop:
        raise ArithmeticError(label)


def unique(pairs):
    out = dict(pairs)
    check(len(out) == len(pairs), "duplicate key")
    return out


def rational(q):
    return A(fmpq(q.numerator, q.denominator))


def bounds(x):
    check(x.is_finite(), "nonfinite")
    # Exact outward decimal endpoints, written as quoted decimal strings.
    n, r, e = x.mid_rad_10exp(32)
    return [f"{n-r}e{e}", f"{n+r}e{e}"]


def hull(p, h):
    """Bound a polynomial in z on |z| <= h."""
    return sum((abs(c)*h**k for k, c in enumerate(p.coeffs())), A(0)).upper()


def integral(p, lo, hi):
    prim = p.integral()
    return prim(hi) - prim(lo)


def taylor(t, y, v, degree=74):
    # t y'' + 2 y' + t y^3 = 0. At zero use the regular solution.
    a = [y.mid(), v.mid()]
    b, c = [], []
    for k in range(degree-1):
        b.append(sum(a[j]*a[k-j] for j in range(k+1)))
        c.append(sum(a[j]*b[k-j] for j in range(k+1)))
        if not t:
            ak = -c[k]/((k+2)*(k+3))
        else:
            ak = -((k+1)*(k+2)*a[k+1]+t*c[k]+(c[k-1] if k else 0))/(t*(k+1)*(k+2))
        a.append(ak.mid())
    return P(a)


class Lane:
    """Residual proof for the regular n=3 solution. Energy y'^2/2+y^4/4
    decreases, hence |y|<=1. Local existence at zero also follows from
    y=1-integral_0^t u^-2 integral_0^u r^2 y(r)^3 dr du (a contraction
    on |y-1|<=1 for t<=1/4). On a panel with |p|<=1.2 and residual f,
    D+ (|y-p|+|y'-p'|) <= 4 (|y-p|+|y'-p'|)+|f|; the -2/t term dissipates.
    At 0 take the limit from positive t. All panel starts include the
    preceding endpoint error plus the recentering errors.
    """
    def __init__(self):
        y, v, err = A(1), A(0), A(0)
        self.panels = []
        for i in [0, *range(8, 221)]:
            t = A(i)/32
            h = A(1 if i else 8)/32
            p = taylor(i and t, y, v)
            check(hull(p, h) < A("1.2"), "ODE tube")
            resid = (X+t)*(p.derivative().derivative()+p**3) + 2*p.derivative()
            if i:
                eps = hull(resid, h)/t
            else:
                check(resid[0].is_zero(), "regularity")
                eps = hull(resid.right_shift(1), h)
            err = ((err + y.rad() + v.rad() + eps*h)*(4*h).exp()).upper()
            y, v = p(h), p.derivative()(h)
            # Inspect every point up to the last panel, then verify strict
            # monotonicity and opposite endpoint signs on the last panel.
            ball = A(h/2, h/2)
            if i < 220:
                check(p(ball)>err, "earlier zero")
            else:
                check(p(0)>err and y < -err and p.derivative()(ball)<-err, "last crossing")
            self.panels.append((t,h,p,err))
        check(err < A("1e-25"), ("ODE error", err))
        lo, hi = A(0), h
        for _ in range(175):
            z = (lo+hi)/2
            if p(z)>err:
                lo=z
            elif p(z)<-err:
                hi=z
            else:
                break
        self.S = t + lo.union(hi)
        self.v = p.derivative()(self.S-t)+A(0,err)
        self.mass = -4*PI*self.v/self.S
        self.raw_mass = self.mass*self.S**3
        self.err = err
        check(self.S.rad() < A("1e-21") and self.mass>0, "first root")
        # Integral checks are independent of the identity -(s^2 y')'=s^2 y^3.
        self.moments = []
        for j in range(3, 10):
            val = A(0)
            for k, (t,h,p,e) in enumerate(self.panels):
                end = self.S-t if k == len(self.panels)-1 else h
                val += integral((X+t)**2*(p+A(0,e))**j, A(0), end)
            self.moments.append(4*PI*val/self.S**3)
        check(self.moments[0].overlaps(self.mass), "Lane normalization")
        self.mass = self.mass.intersection(self.moments[0])

    def evaluate(self, r):
        for t, h, p, e in self.panels:
            a = self.S*r-t
            if a>=0 and a<=h:
                return p(a)+A(0,e)
        raise ArithmeticError("node on ambiguous panel boundary")

    def report(self):
        return dict(equation="(t^2 y')' = -t^2 y^3", initial=[1,0], degree=74,
                    panels=len(self.panels), first_zero=bounds(self.S),
                    max_state_error=bounds(self.err), slope_at_zero=bounds(self.v),
                    mass_before_scaling=bounds(self.raw_mass), mass_unit_ball=bounds(self.mass),
                    normalized_moments_3_to_9=[bounds(u) for u in self.moments])


def legendre(y, n):
    a, b = y*0+1, y
    out = [a]
    for j in range(1,n):
        out.append(b)
        a,b = b, ((2*j+1)*y*b-j*a)*(A(1)/(j+1))
    return out


def ldl(H):
    n = len(H)
    G = [[sum((a*b for a,b in zip(x,y)), Q(0)) for x in H] for y in H]
    L = [[Q(int(i==j)) for j in range(n)] for i in range(n)]
    D = []
    for i in range(n):
        for j in range(i,n):
            val = G[i][j] - sum(L[i][k]*D[k]*L[j][k] for k in range(i))
            if i==j:
                check(val>=0, "negative pivot")
                D.append(val)
            elif D[i]:
                L[j][i] = val/D[i]
            else:
                check(val==0, "nonzero column at zero pivot")
    for i in range(n):
        for j in range(n):
            check(G[i][j]==sum(L[i][k]*D[k]*L[j][k] for k in range(n)), "LDL reconstruction")
    return G, sum(x>0 for x in D)


def read_candidate(case):
    from coefficients import WITNESSES
    rec = json.loads(WITNESSES[case],object_pairs_hook=unique,parse_float=Q,
                     parse_constant=lambda s: check(False,s))
    check(rec["case"]+str(rec["N"])==case, "wrong case")
    check(rec["pri"]==5 and len(rec["mu"])==6 and min(rec["mu"])>=0, "price")
    check(len(rec["H"])==rec["L"]+1 and all(len(x)==rec["J"] and all(
        len(y)==rec["rank"] for y in x) for x in rec["H"]), "shape")
    return rec


@lru_cache(None)
def nodes(n):
    return [(A(1)+ (PI*(2*j+1)/(2*n)).cos())/2 for j in range(n)]


@lru_cache(None)
def dct(n):
    return M([[A(1)/n]*n]+[[(PI*k*(2*j+1)/(2*n)).cos()*2/n
                            for j in range(n)] for k in range(1,n)])


def cheb_polys(z,n):
    a,b = P([1]),z
    polys = [a]
    for i in range(1,n):
        polys.append(b)
        a,b = b, 2*z*b-a
    return polys


def lane_components(lane, A0, price, J):
    # Approximate *weighted* radial factors, including the density. Only
    # the following residual proof is used to trust the interpolants.
    n = 48
    samples = []
    for r in nodes(n):
        y = lane.evaluate(r)
        w = 4*PI*r**2*(A0*y)**3
        samples.append([w,w*A0*price(y)]+[w*(A0*y).sqrt()*v for v in legendre(2*y-1,J)])
    cs = (dct(n)*M(samples)).transpose().tolist()
    base = cheb_polys(2*X-1,n)
    polys = [sum((q*c.mid() for q,c in zip(base,row)), P([])) for row in cs]
    errs = [A(0)]*(2+J)
    sup = [A(0)]*(2+J)
    for k,(t,h,p,e) in enumerate(lane.panels):
        # Split the origin panel uniformly, the last panel geometrically.
        cuts = [A(0),h]
        if not k:
            cuts = [h*i/8 for i in range(9)]
        if k==len(lane.panels)-1:
            end = lane.S-t
            cuts = [end*(1-A(1)/2**i) for i in range(10)]+[end]
        for left,right in zip(cuts,cuts[1:]):
            center = ((left+right)/2).mid()
            rad = max((right-center).upper(), (center-left).upper())
            y = p(X+center)+A(0,e)
            r = (X+center+t)*(1/lane.S)
            w = 4*PI*r**2*(A0*y)**3
            local = [w,w*A0*price(y)]
            extra = A(0)
            if k==len(lane.panels)-1 and right is cuts[-1]:
                extra = hull(w,rad)*(A0*hull(y,rad)).sqrt()
                local.extend([P([])]*J)
            else:
                # q approximates sqrt(y); positivity and the squared residual
                # bound the error without assuming any series tail estimate.
                q = P(arb_series(y.coeffs(),prec=16).sqrt().coeffs())
                qlo = q(A(0,rad)).lower()
                check(qlo>0, "sqrt tube")
                extra = hull(w,rad)*A0.sqrt()*hull(q*q-y,rad)/qlo
                local.extend([w*A0.sqrt()*q*z for z in legendre(2*y-1,J)])
            for j,(v,b) in enumerate(zip(polys,local)):
                loc = v(r)
                sup[j] = sup[j].max(hull(loc,rad)).upper()
                errs[j] = errs[j].max(hull(loc-b,rad)+(extra if j>=2 else 0)).upper()
    return polys,errs,sup


class Certificate:
    def __init__(self, case, lane):
        rec = read_candidate(case)
        self.case = case
        self.N,self.J,self.L = [rec[k] for k in ("N","J","L")]
        print(case,"exact LDL",flush=True)
        self.grams,self.ranks = zip(*(ldl(H) for H in rec["H"]))
        self.grams = [M([[rational(x) for x in row] for row in g]) for g in self.grams]
        z = [rational(x) for x in rec["mu"]]
        # y=a/A0 is in [0,1]: the Lane energy estimate applies up to
        # its first zero and p0 uses (1-r)^2. Set y=0 outside the ball.
        # Thus all Bernstein terms and mu=A0*price(y) are nonnegative.
        self.price = sum((comb(5,i)*c*X**(i+1)*(1-X)**(5-i)
                          for i,c in enumerate(z)), P([]))
        if lane:
            mass = lane.mass
            mom = lane.moments
        else:
            mass = 4*PI/252
            mom = [8*PI/((2*j+1)*(2*j+2)*(2*j+3)) for j in range(3,10)]
        A0 = (self.N/mass).root(3)
        self.A0 = A0
        self.min_weight = str(min(rec["mu"]))
        self.price_max = A0*max(z)
        self.mass_check = mass*A0**3
        self.I = A0**4*mom[1]
        self.cost = A0**4*sum(self.price[i]*mom[i] for i in range(1,7))
        check(self.cost>0 and self.I>0 and (mass*A0**3).contains(self.N), "moments")
        self.error = A(0)
        if lane:
            self.polys,err,sup = lane_components(lane,A0,self.price,self.J)
            def prod(i,j):
                return sup[i]*err[j]+sup[j]*err[i]+err[i]*err[j]
            # |P_l|<=1, d<=2; positive part is 1-Lipschitz.
            self.error = (prod(0,0)+4*prod(1,0)+
                4*sum(abs(g[i,j])*prod(2+i,2+j) for g in self.grams
                      for i in range(self.J) for j in range(self.J)))/self.I
            check(self.error < A("0.0001"), ("radial residual", self.error,err))
        else:
            y = (1-X)**2
            w = 4*PI*X**2*(A0*y)**3
            self.polys = [w,w*A0*self.price(y)]+[
                w*A0.sqrt()*(1-X)*v for v in legendre(2*y-1,self.J)]
        print(case,"I",self.I.str(10),"cost/I",(self.cost/self.I).str(10),
              "radial residual",self.error.str(5),flush=True)

def cheb_tensor(c):
    """W(r)W(s) [1+d(2F-mu(r)-mu(s))] / I, r=st, d=s(1-t+2tx).
    After averaging over relative angles the jacobian is d/s dx.
    The factor s in dr and the two orientations cancel 1/(2d).
    DCT-II on degree+1 Chebyshev roots gives the exact polynomial
    coefficients (with Arb roundoff), by discrete orthogonality.
    """
    m = max(p.degree() for p in c.polys)
    ns, nt, nx = 2*m+2, m+c.L+2, 2*c.L+2
    print(c.case,"polynomial dimensions",ns,nt,nx,flush=True)
    row_s = [[p(s) for p in c.polys] for s in nodes(ns)]
    gs = M([row[2:] for row in row_s])
    op = [((gs*g)*2).tolist() for g in c.grams]
    rows = []
    for t in nodes(nt):
        angle = M([legendre(1-2*x+2*t*x*(1-x),c.L+1) for x in nodes(nx)])
        ratio = [1-t+2*t*x for x in nodes(nx)]
        gram = []
        for i,s in enumerate(nodes(ns)):
            row = [p(s*t) for p in c.polys]
            a,b = row_s[i][:2]
            vals = [sum(g[i][j]*row[2+j] for j in range(c.J)) for g in op]
            vals[0] -= a*row[1]+b*row[0]
            gram.append([v*s for v in vals]+[a*row[0]])
        angular = M([[q*r for q in v]+[1] for v,r in zip(angle.tolist(),ratio)])
        rows.append((dct(ns)*M(gram)*angular.transpose()*dct(nx).transpose()).entries())
    coeff = dct(nt)*M(rows)*(1/c.I)
    return coeff,(nt,ns,nx)


def bern_matrix(d):
    # u^k = sum_i B_i^d(u) (i choose k)/(d choose k)
    pol = cheb_polys(2*X-1,d+1)
    return M([[sum(q[k]*comb(i,k)/comb(d,k) for k in range(i+1))
               for q in pol] for i in range(d+1)])


@lru_cache(None)
def split_matrix(n, parts, degree):
    """T_k restricted to each panel, converted to Bernstein after local
    Chebyshev truncation. Tail errors are L1 means over all panels. Since
    |T_i|<=1, a column residual costs at most the sum of dropped moduli.
    """
    tail = [A(0)]*n
    rows = []
    bern = bern_matrix(degree)
    for j in range(parts):
        vals = []
        start = -(PI*j/parts).cos()
        length = -(PI*(j+1)/parts).cos()-start
        for u in nodes(n):
            z = start+u*length
            a,b = A(1),z
            col=[a]
            for _ in range(1,n):
                col.append(b)
                a,b=b,2*z*b-a
            vals.append(col)
        loc = (dct(n)*M(vals)).tolist()
        for row in loc[degree+1:]:
            for k,v in enumerate(row):
                tail[k]+=abs(v)*length/2
        rows.extend((bern*M(loc[:degree+1])*(length*parts/2)).tolist())
    return M(rows),tail


def local_tensor(coeff,shape,parts,degs):
    nt,ns,nx = shape
    (mt,et),(ms,es),(mx,ex) = [split_matrix(n,k,d) for n,k,d in zip(shape,parts,degs)]
    # Integrated |product residual| <= (1+et)(1+es)(1+ex)-1 by
    # expanding each local polynomial as exact basis plus error.
    tw = [(1+v)*(1+w)-1 for v in es for w in ex]
    terr = A(0)
    for a,row in zip(et,coeff.tolist()):
        terr += sum(abs(z)*(a+(1+a)*b) for z,b in zip(row,tw))
    print("local truncation",terr.str(8),flush=True)
    check(terr<A("0.005"),"tail")
    l1 = mt*coeff
    nd = math.prod(k*(d+1) for k,d in zip(parts,degs))
    check(nd <= 48_000_000,"tensor size")
    # Fixed point outward conversion. The only arithmetic after this step
    # is integer addition, directed halving and exact summation.
    scale = 2**32
    arr = np.empty((mt.nrows(),ms.nrows(),mx.nrows()), dtype=np.int64)
    lower = 0
    max_abs = 0
    for i,row in enumerate(l1.tolist()):
        mat = ms*M(ns,nx,row)*mx.transpose()
        vals = [int((z.upper()*scale).ceil().unique_fmpz()) for z in mat.entries()]
        max_abs = max(max_abs, max(vals),-min(vals))
        check(max_abs<2**55,"fixed point range")
        arr[i] = np.asarray(vals,dtype=np.int64).reshape(ms.nrows(),mx.nrows())
        # Convexity in the reverse direction for a lower bound: each
        # full box has positive-part integral at least the positive part of its signed integral.
        lows = [int((z.lower()*scale).floor().unique_fmpz()) for z in mat.entries()]
        check(max(max(lows),-min(lows))*(degs[1]+1)*(degs[2]+1) < 2**62,"lower sum range")
        sums=np.array(lows,dtype=np.int64).reshape(
            parts[1],degs[1]+1,parts[2],degs[2]+1).sum(axis=(1,3))
        if i%(degs[0]+1)==0:
            block = sums.astype(object)
        else:
            block += sums.astype(object)
        if (i+1)%(degs[0]+1)==0:
            lower += sum(max(0,int(x)) for x in block.flat)

    ds = [d+1 for d in degs]
    boxes = arr.reshape(parts[0],ds[0],parts[1],ds[1],parts[2],ds[2]).transpose(
        0,2,4,1,3,5).reshape(-1,*ds)
    return boxes,scale,terr,max_abs,lower


def halves(arr,axis):
    # For every Bernstein row the two half-interval control polygons are
    # the edges of de Casteljau's triangle at 1/2. Round UP at every level.
    a = arr.swapaxes(axis,1)
    left,right = np.empty_like(a),np.empty_like(a)
    for i in range(a.shape[1]):
        left[:,i] = a[:,0]
        right[:,-1-i] = a[:,-1]
        a = (a[:,1:]+a[:,:-1]+1)>>1
    return left.swapaxes(axis,1),right.swapaxes(axis,1)


def positive(boxes,scale,max_abs,goal,max_rounds=12):
    # Jensen upper: int [sum b_i B_i]_+ <= mean_i [b_i]_+, since
    # tensor Bernstein weights are nonnegative, normalized and equimass.
    # Use exact integral on one-sign boxes, refining only mixed boxes.
    size = boxes[0].size
    batch = min(256,(2**62)//((max_abs+1024)*size))
    check(batch>0,"block sum range")
    denom = boxes.size*scale
    pending = [boxes[j:j+batch] for j in range(0,len(boxes),batch)]
    settled = 0
    stages = []
    for k in range(max_rounds+1):
        mixed = []
        upper = 0
        for box in pending:
            lo = box.min(axis=(1,2,3))
            hi = box.max(axis=(1,2,3))
            settled += int(box[lo>=0].sum())
            sub = box[(lo<0)&(hi>0)]
            if len(sub):
                mixed.append(sub)
                upper += int(np.maximum(sub,0).sum())
        val = A(settled+upper)/denom
        stages.append((sum(map(len,mixed)),bounds(val)))
        print(k,stages[-1][0],val.str(9),flush=True)
        if val < goal or not mixed or k==max_rounds:
            return val,stages
        # Interleave x, s and t.
        axis = (3,2,1)[k%3]
        check(sum(z.size for z in mixed)<120_000_000,"subdivision memory limit")
        pending = []
        for z in mixed:
            pending.extend(halves(z,axis))
        settled *= 2
        denom *= 2


def compute(case,lane,parts,degs,max_rounds=12):
    start=time.monotonic()
    c=Certificate(case,lane)
    with ctx.workprec(160):
        coeff,shape=cheb_tensor(c)
        boxes,scale,terr,ma,low=local_tensor(coeff,shape,parts,degs)
        goal = (81*1174**3/(32*PI*1000**3)).root(3)-c.cost/c.I-terr-c.error
        val,stages=positive(boxes,scale,ma,goal,max_rounds)
        high=(val+terr+c.error)*c.I
        lower = (A(low)/(boxes.size*scale)-terr-c.error).max(A(0))*c.I
        check(lower<high and lower>=0,"positive-part bounds")
        upper=(c.cost.upper()+high.upper())/c.I.lower()
        numerator = int((upper.upper()*10**12).ceil().unique_fmpz())
        upper = A(numerator)/10**12
        cube=32*PI*1000**3*upper**3-81*1174**3
        print(case,"upper",upper.str(14),"cube",cube.str(9),flush=True)
        return dict(case=case,N=c.N,cutoff=c.L,radial_dimension=c.J,
          exact_LDL_ranks=c.ranks,price_nonnegative=True,price_integral=bounds(c.cost),
          price_min_Bernstein_weight=c.min_weight,price_upper=bounds(c.price_max)[1],
          normalized_mass=bounds(c.mass_check),
          A0=bounds(c.A0),density_multiplier=bounds(c.A0**3),denominator=bounds(c.I),radial_error_over_I=bounds(c.error),
          tensor_shape=shape,parts_t_s_x=parts,local_degrees=degs,
          cheb_error_over_I=bounds(terr),upper_integer_scale=scale,
          positive_part_integral=[bounds(lower)[0],bounds(high)[1]],positive_refinement=stages,
          ratio_upper=f"{numerator//10**12}.{numerator%10**12:012d}",upper_cubic_test=bounds(cube),
          coulomb_truncation_error=0,wall_seconds=round(time.monotonic()-start,3),
          status="VERIFIED" if cube<0 else "UNDECIDED")


def lean_metadata():
    logs=ROOT/"logs"
    audit=(logs/"axiom_audit.log").read_text()
    data={}
    for mod in ("CoreTangent","TwoDropletUpper","LocalizedAngularDual"):
        path=ROOT.parent/"lean"/"PerdewSunSchurPSD"/(mod+".lean")
        source=path.read_text()
        ns=re.search(r"^namespace ([.\w]+)",source,re.M)[1]
        names=[ns+"."+k for k in re.findall(r"^theorem (\w+)",source,re.M)]
        timing=(logs/(mod+".log")).read_text()
        check(names and "Exit status: 0" in timing and "warning:" not in timing,mod)
        check(f"PASS: {mod} scan" in audit and f"PASS: {mod} {len(names)}/{len(names)}" in audit and
              all(f"[verify_axioms] {k}: axioms=[" in audit for k in names),mod+" audit")
        check((logs/"axiom_audit.log").stat().st_mtime>=path.stat().st_mtime and
              (logs/(mod+".log")).stat().st_mtime>=path.stat().st_mtime,mod+" stale source")
        rss=int(re.search(r"Maximum resident set size .*: (\d+)",timing)[1])
        mm,ss=re.search(r"Elapsed .*: (\d+):([\d.]+)",timing).groups()
        check(rss*10<78*2**20,mod+" memory")
        data[mod]=dict(public_theorems=len(names),namespace=ns,wall_seconds=60*int(mm)+float(ss),
                       peak_RSS_KiB=rss,scan="PASS",audit="PASS",warnings=0)
    return dict(version="4.34.1",modules=data,status="PASS",
                angular_orders="all_natural_numbers",features_per_order="2*ell+1",
                public_theorems=sum(row["public_theorems"] for row in data.values()),
                allowed_axioms=["propext","Classical.choice","Quot.sound"],
                cloud=dict(core_mass="151/150",halo_mass="149/150",radii=[1,10000],
                           separation=10002,mean_u="4/5",mean_negative="13/163840",
                           Icloud_cube_lower="2717985/1000000",
                           numerator_upper="149256799190403553/97939584000000000",
                           strict_ratio_upper="1092011/1000000",
                           operator_classes=["FiniteRankRDM","CountableFiniteTraceRDM"]))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--arb-only",action="store_true",help="omit local Lean build and audit metadata")
    args=parser.parse_args()
    start=time.monotonic()
    data=dict(status="GATE_FAILED",track="WP-5B",arb_bits=ctx.prec,tensor_bits=160,
              python_flint=flint.__version__,threads=ctx.threads,profiles=[],
              scope="five_fixed_radial_densities",all_density="UNDECIDED",
              threshold_cube="81*1174^3/(32*pi*1000^3)",
              coordinates=dict(r="s*t",d="s-r+2*r*x",cosine="1-2*x+2*t*x*(1-x)"),
              witnesses="coefficients.py",price_basis="a*Bernstein(5,a/A0)",
              angular_basis="sqrt(a)*P_i(2*a/A0-1)",outside_support="a=0",
              angular_evaluator="angular_legendre_recurrence",uniform_bound="angular_legendre_bound",
              operator_class="FiniteRankRDM",interval_format="outward decimal endpoints",
              lean_trust="pure_kernel",shell_trust="external_Arb_and_exact_integer_arithmetic",
              gram="rational H H^T, exact LDL^T with zero-pivot checks",
              integration="Arb polynomial, shifted Chebyshev panels, directed dyadic Bernstein subdivision",
              lean=dict(status="not_run"))
    try:
        lane=Lane()
        data["lane"]=lane.report()
        for case in CASES:
            parts,degs=((8,14,22),(14,14,14)) if case=="p064" else ((6,12,12),(11,13,12))
            data["profiles"].append(compute(case,lane if case.startswith("lane") else None,
                                            parts,degs,max_rounds=6))
        test=subprocess.run([sys.executable,"-B",str(ROOT/"selftest.py")],check=True,
                            stdout=subprocess.PIPE,text=True)
        physical=json.loads(test.stdout.splitlines()[-1],object_pairs_hook=unique)
        print("physical",physical["passed"],"violations",physical["violations"])
        check(physical["passed"]==14 and physical["violations"]==0,"physical states")
        data["regression"]=physical
        if not args.arb_only:
            data["lean"]=lean_metadata()
        data["wall_seconds"]=round(time.monotonic()-start,3)
        rss=max(resource.getrusage(what).ru_maxrss for what in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))
        check(rss<8*2**20,"memory")
        data["peak_RSS_KiB"]=rss
        data["status"]="VERIFIED" if all(p["status"]=="VERIFIED" for p in data["profiles"]) else "UNDECIDED"
    finally:
        out=json.dumps(data,allow_nan=False,indent=2)+"\n"
        json.loads(out,object_pairs_hook=unique)
        (ROOT/"summary.json").write_text(out)
    print(data["status"])
    return 0 if data["status"]=="VERIFIED" else 1


if __name__=="__main__":
    raise SystemExit(main())
