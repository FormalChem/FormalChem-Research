"""One-level terminal-sibling compression estimate, with exact parent replay."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal
from fractions import Fraction as Q
import json
import math
import os
from pathlib import Path
import random

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import li5_geometry_p2 as geo
from finish_li5_cert import box_for_prefix

DATA = Path(__file__).with_name("li5_geometry_final.json")
TARGETS = (Q("38.500"), Q("38.492"))


def vertices(first, second):
    lo, hi = first
    low, high = second
    points = {(x, y) for x in first for y in second if x <= y}
    overlap = max(lo, low), min(hi, high)
    if overlap[0] <= overlap[1]:
        points.update((v, v) for v in overlap)
    return sorted(points)


def refit_intercepts(box, cert, ordered):
    """The far minor's radial Hessian is -2A [[1,-t],[-t,1]], NSD for physical t.
    Its minimum on the clipped rectangle occurs at a vertex. The close squared
    distance at cut has the opposite curvature and its maximum is at a vertex.
    """
    import numpy as np

    K = [[Q(0)] * 5 for _ in box]
    for (i, j), v in zip(geo.PAIRS, cert["K"]):
        K[i][j] = K[j][i] = v
    s = cert["s"]
    c = [(1 + geo.BETA / hi**2) / 4 for _, hi in box]
    U, V = cert["U"], cert["V"]
    z = -sum(c[i] * (sum(x*x for x in row) + s[i]**2) for i, row in enumerate(K))
    z -= sum(x*x for row in U + V for x in row)
    slopes = [Q(-3)] * 5
    for idx, (i, j) in enumerate(geo.PAIRS):
        a, b = (sum(box[k])/2 for k in (i, j))
        cap = box[i][1] + box[j][1]
        cut = cert["t_cuts"][idx]
        gamma = -2*(c[i]*(1-s[i])+c[j]*(1-s[j]))*K[i][j]
        g = gamma - 2*sum(c[k]*K[k][i]*K[k][j] for k in range(5))
        g -= 2*sum(row[i]*row[j] for row in U)
        B = sum(row[i]*row[j] for row in V)
        if cut is None:
            if g or B:
                raise ValueError("invalid triangle")
            _, u, v = geo.tangent_sum_q(a, b, Q(0))
            u -= geo.BETA / cap**2
            v -= geo.BETA / cap**2
            m = 5 / cap
        else:
            u, v = cert["d_slopes"][idx]
            if not -1 <= cut <= 1:
                raise ValueError("invalid angular cut")
            points = (vertices(box[i], box[j]) if ordered else
                      [(r, w) for r in box[i] for w in box[j]])
            A = a*a+b*b+geo.BETA
            t0, t2 = (a*a+b*b)/(2*a*b), -1/(2*a*b)
            dl = geo.sqrt_lo_q(a*a+b*b-2*a*b*cut)
            dh = a+b
            if dl <= 0 or dl >= dh:
                raise ValueError("invalid far interval")
            h = np.linspace(float(dl), float(dh), 257)
            polys = []
            for r, w in points:
                p = [-A*(r*r+w*w-2*r*w*t0), 0,
                     2*(A+2*a*(r-a)+2*b*(w-b))+A*(1+2*r*w*t2),
                     2*(g*t0-3*B*t0*t0+B-u*r-v*w), 0,
                     2*(g*t2-6*B*t0*t2), 0, -6*B*t2*t2]
                polys.append(p)
            estimate = min(float(np.min(np.polynomial.polynomial.polyval(
                h, [float(x) for x in p])/(2*h**3))) for p in polys)
            m = Q(math.floor(4000*(estimate-0.0002)), 4000)
            if cut < 1:
                if ordered:
                    dist_sq = max(r*r+w*w-2*r*w*cut for r, w in points)
                else:
                    gap = max(box[i][1]-box[j][0], box[j][1]-box[i][0])
                    dist_sq = gap**2 + 2*box[i][1]*box[j][1]*(1-cut)
                du = geo.sqrt_hi_q(dist_sq)
                m = min(m, (box[i][0]**2 + box[j][0]**2 + geo.BETA)/du
                        + geo.quad_min_on_interval(-3*B, g, B, cut, Q(1))
                        - max(u*r+v*w for r, w in points))
            # Floating proposals may overestimate the minimum. Accept only after
            # exact Bernstein replay of every vertex with the proposed intercept.
            for k in range(12):
                if all(geo.bernstein_nonneg(p[:3]+[p[3]-2*m]+p[4:], dl, dh)
                       for p in polys):
                    break
                m -= Q(2**k, 4000)
            else:
                raise ValueError("far interval did not certify")
        z += m
        slopes[i] += u
        slopes[j] += v
    return z + sum(geo.min_1d_q(i, *box[i], slope) for i, slope in enumerate(slopes))


def refit(job):
    import numpy as np
    from scipy.optimize import minimize

    box, children = job
    base = max(geo.bound_zero_barta_q(box, outer=o) for o in (False, True))
    for kind, data in children:
        if kind == "p1_gram":
            sub, fac = data
            base = max(base, geo.bound_zero_barta_q(box, geo.gram_matrix_q(fac), sub))
    dual, _ = geo.propose_dual_constc(box, np, minimize)
    _, cert, _ = geo.eval_constc_cert(box, *dual, np)
    try:
        base = max(base, geo.verify_p12_constc_q(box, cert))
    except ValueError as exc:
        if not str(exc).startswith(("Bernstein fail", "Close fail")):
            raise
    bounds = []
    for ordered in (False, True):
        try:
            base = max(base, refit_intercepts(box, cert, ordered))
        except ValueError as exc:
            if str(exc) != "far interval did not certify":
                raise
        bounds.append(base)
    return bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=DATA)
    parser.add_argument("--seed", type=int, default=20261212)
    parser.add_argument("--pairs", type=int, default=300)
    args = parser.parse_args()
    compression(args.data, args.seed, args.pairs)


def compression(datafile, seed, pairs, cost=None):
    data = json.loads(datafile.read_bytes())
    records = {p: (k, v) for p, k, v in data["records"]}
    if (len(records) != len(data["records"]) or len(records) != data["leaves"]
            or data["status"] != "certified" or Q(data["target"]) != TARGETS[0]
            or Q(data["max_r"]) != 700):
        raise ValueError("unexpected geometry certificate")
    parents = sorted(p for p in data["splits"] if p+"0" in records and p+"1" in records)
    sample = random.Random(seed).sample(parents, pairs)
    jobs = [(box_for_prefix(data["splits"], p), (records[p+"0"], records[p+"1"]))
            for p in sample]
    with ProcessPoolExecutor(max_workers=2) as pool:
        bounds = list(pool.map(refit, jobs))
    levels = [row[2] for row in geo.rad.THRESHOLDS]
    occupation = 2*levels[0] + 2*levels[1] + min(levels[2:])
    for target in TARGETS:
        for index, method in enumerate(("rectangle", "ordered polygon")):
            passed = sum(b[index] >= target for b in bounds)
            projected = len(records) - len(parents)*Q(passed, len(bounds))
            row = dict(target=str(target), margin=str(occupation+target-geo.BETA*geo.rad.U),
                method=method, passed=passed,
                sample=len(bounds), seed=seed, terminal_parents=len(parents),
                original_leaves=len(records), one_pass_projected_leaves=float(projected))
            if cost:
                leaves = math.ceil(projected)
                wall = Decimal(cost["wall_s_per_leaf"]) * leaves / (8*60)
                cpu = Decimal(cost["cpu_s_per_leaf"]) * leaves / 3600
                rss = Decimal(cost["rss_GiB"]) * 8
                go = wall <= 45 and cpu <= 6 and rss <= 32 and method == "rectangle" and target == TARGETS[0]
                row.update(decision="Go" if go else "No-Go",
                           projected_cpu_hours=str(cpu), eight_slot_wall_min=str(wall),
                           eight_workers_rss_GiB=str(rss), benchmark_size_shards=math.ceil(leaves/50),
                           recommended_shards=math.ceil(leaves/50) if go else 0)
            print(json.dumps(row))


def qlit(x):
    n = Q(x)
    if n == 0:
        return "(0 : Q)"
    return f"(raw {signed(n.numerator)} {n.denominator-1})"


def signed(x):
    return str(x) if x >= 0 else f"({x})"


def vec(values, render=qlit):
    return "(vec " + " ".join(render(x) for x in values) + ")"


def lean_list(values):
    return "[" + ", ".join(values) + "]"


def matrix(values, render=qlit):
    return vec(values, lambda row: vec(row, render))


def bernstein_witness(poly, lo, hi, depth=0, widths=None):
    h = math.lcm(lo.denominator, hi.denominator)
    a, b = int(lo*h), int(hi*h)
    # Coefficients of sum(p_i*(a+b*t)^i*(h+h*t)^(7-i)).
    w = [sum(poly[i]*math.comb(i,j)*a**(i-j)*b**j*h**(7-i)*math.comb(7-i,k-j)
             for i in range(8) for j in range(max(0,k-7+i),min(i,k)+1))
         for k in range(8)]
    if min(w) >= 0:
        scale = math.gcd(*w) or 1
        peak = sum(abs(c)*(abs(a)+7*abs(b))**i*(8*h)**(7-i) for i,c in enumerate(poly))
        point = 8 + peak + sum(c*7**i for i,c in enumerate(w))
        if widths is not None:
            x, y = a+b*point, h*(1+point)
            value, power = poly[-1], 1
            for coef in reversed(poly[:-1]):
                power *= y
                left, right = coef*power, x*value
                value = left+right
                widths["homogeneous_intermediate_bits"] = max(
                    widths["homogeneous_intermediate_bits"],
                    *(n.bit_length() for n in (power,left,right,value)))
            widths["input_coefficient_bits"] = max(widths["input_coefficient_bits"],
                *(n.bit_length() for n in poly), *(int(z//scale).bit_length() for z in w))
        return (f"(.segment {signed(a)} {signed(b)} {h-1} {scale-1} {point} "
                + lean_list(str(z//scale) for z in w)+")")
    if depth >= 8:
        raise ValueError("uncovered Bernstein interval")
    mid = (lo+hi)/2
    return f"(.split {bernstein_witness(poly,lo,mid,depth+1,widths)} {bernstein_witness(poly,mid,hi,depth+1,widths)})"


def corner_literal(poly, lo, hi, widths):
    d = math.lcm(*(Q(x).denominator for x in poly))
    coeff = [int(x*d) for x in poly]
    return "⟨⟨"+lean_list(map(signed,coeff))+f", {d-1}⟩, "+bernstein_witness(coeff,lo,hi,widths=widths)+"⟩"


def emit_leaf(path, box, kind, payload, name, widths=None):
    src = [f"-- {kind}, certificate path {path}"]
    K = [[Q(0)]*5 for _ in box]
    gmat = [[Q(0)]*5 for _ in box]
    Bmat = [[Q(0)]*5 for _ in box]
    lines = [["⟨0,0,0⟩"]*5 for _ in box]
    support = [[".triangle"]*5 for _ in box]
    c, s, quad = ([Q(0)]*5 for _ in range(3))
    slopes = [Q(-3) + (geo.OUTER_C if kind=="outer" and i>=2 else 0) for i in range(5)]
    U, V, dist, subset = [], [], [], []
    if kind == "p1_gram":
        subset, factors = payload
        dist = [[Q(x,geo.GRAM_PREC) for x in row] for row in factors]
        D = geo.gram_matrix_q(factors)
        quad = [-sum(row)/2 for row in D]
    if kind == "p12":
        cert = geo.decode_cert(payload)
        U, V, s = (cert[key] for key in ("U","V","s"))
        c = [(1+geo.BETA/hi**2)/4 for _,hi in box]
        for (i,j),v in zip(geo.PAIRS,cert["K"]):
            K[i][j] = K[j][i] = v
    for idx,(i,j) in enumerate(geo.PAIRS):
        a,b = (sum(box[k])/2 for k in (i,j))
        g = (-2*(c[i]*(1-s[i])+c[j]*(1-s[j]))*K[i][j]
             -2*sum(c[k]*K[k][i]*K[k][j] for k in range(5))
             -2*sum(row[i]*row[j] for row in U))
        B = sum(row[i]*row[j] for row in V)
        gmat[i][j], Bmat[i][j] = g,B
        if i in subset and j in subset:
            k,_ = geo.cube_bracket_q(D[i][j])
            p,q = geo.cube_bracket_q(geo.BETA+a*a+b*b)
            u,v = 2*k*a/q,2*k*b/q
            z = 3*k*p*p/2-u*a-v*b-2*k*(1/p-1/q)*(a*(a-box[i][0])+b*(b-box[j][0]))
            support[i][j] = f"(.gram {qlit(k)} {qlit(p)})"
        elif kind != "p12" or cert["t_cuts"][idx] is None:
            cap = box[i][1]+box[j][1]
            _,u,v = geo.tangent_sum_q(a,b,Q(0))
            if kind=="outer" and i>=2:
                u=v=0
            u -= geo.BETA/cap**2
            v -= geo.BETA/cap**2
            z = 5/cap
        else:
            cut,z = cert["t_cuts"][idx], cert["m_vals"][idx]
            u,v = cert["d_slopes"][idx]
            A = a*a+b*b+geo.BETA
            t,w = (a*a+b*b)/(2*a*b), -1/(2*a*b)
            dl = geo.sqrt_lo_q(a*a+b*b-2*a*b*cut)
            gap = max(box[i][1]-box[j][0], box[j][1]-box[i][0])
            du = geo.sqrt_hi_q(gap**2+2*box[i][1]*box[j][1]*(1-cut))
            cn = []
            for r in box[i]:
                for y in box[j]:
                    poly = [-A*(r*r+y*y-2*r*y*t),0,
                        2*(A+2*a*(r-a)+2*b*(y-b))+A*(1+2*r*y*w),
                        2*(g*t-3*B*t*t+B-z-u*r-v*y),0,2*(g*w-6*B*t*w),0,-6*B*w*w]
                    cn.append(corner_literal(poly,dl,a+b,widths))
            witness = f"{name}Pair{i}{j}"
            src.append(f"private noncomputable def {witness} (x y : Bool) : Corner :=\n"
                       f"  if x then (if y then {cn[3]} else {cn[2]})\n"
                       f"  else (if y then {cn[1]} else {cn[0]})")
            angular = "⟨⟨" + ", ".join(map(qlit,(z,u,v))) + "⟩, " + ", ".join(map(qlit,(cut,dl,du))) + "⟩"
            support[i][j] = f"(.angular {angular} {witness})"
        lines[i][j] = "⟨"+", ".join(map(qlit,(z,u,v)))+"⟩"
        slopes[i] += u
        slopes[j] += v
    lower = [geo.min_1d_q(i,*box[i],slopes[i],quad[i]) for i in range(5)]
    src.extend([f"private noncomputable def {name} : Leaf where",
        f"  outer := {str(kind=='outer').lower()}",
        f"  field := ⟨{vec(c)}, {matrix(K)}, {vec(s)}⟩",
        *(f"  {key} := {lean_list(vec(row) for row in data)}"
          for key,data in (("dist",dist),("dip",U),("quad",V))),
        f"  support := {matrix(support,str)}", f"  lower := {vec(lower)}",
        f"  line := {matrix(lines,str)}", f"  g := {matrix(gmat)}", f"  B := {matrix(Bmat)}",
        f"  slope := {vec(slopes)}", f"  quadCoeff := {vec(quad)}"])
    return "\n".join(src)


def boxlit(box):
    return "⟨"+vec(lo for lo,_ in box)+", "+vec(hi for _,hi in box)+"⟩"


def header(module):
    return [f"import W4Ionization.LithiumDianion.Li5Fast{module}",
        "namespace W4Ionization.LithiumDianion", "open Fast",
        "set_option Elab.async false\nset_option maxRecDepth 100000", "set_option maxHeartbeats 0",
        "private def raw (n : Int) (d : Nat) : Q := ⟨n,d+1,Nat.zero_lt_succ _⟩"]


def benchmark(out, compiler, count=50):
    data = json.loads(DATA.read_bytes())
    rows = random.Random(20261212).sample(sorted(r for r in data["records"] if r[1]=="p12"), count)
    widths = dict(input_coefficient_bits=0, homogeneous_intermediate_bits=0)
    lean = header("Core")
    for idx,(path,kind,payload) in enumerate(rows):
        box = box_for_prefix(data["splits"], path)
        name = f"leaf{idx}"
        lean.append(emit_leaf(path,box,kind,payload,name,widths))
        lean.append(f"private noncomputable def benchBox{idx} : Box := {boxlit(box)}")
        lean.append(f"theorem fastBench{idx} : checkLeaf benchBox{idx} {name} = true := by decide +kernel")
    lean.append("end W4Ionization.LithiumDianion")
    path = out/"W4Ionization/LithiumDianion/FastBench.lean"
    path.write_text("\n\n".join(lean)+"\n")
    print(json.dumps(dict(seed=20261212, **widths)), flush=True)
    dest = compiler(out, "FastBench", path, timed=True)
    print(f"leaves={count} olean_bytes={dest.stat().st_size}", flush=True)
    return dest, count, data["leaves"]


def mini_sources():
    data = json.loads(DATA.read_bytes())
    root = "0000000000000000000000000000000000000001000010000010"
    splits = data["splits"]
    records = {p:(k,w) for p,k,w in data["records"] if p.startswith(root)}
    if {kind for kind,_ in records.values()} != {"triangle","outer","p1_gram","p12"}:
        raise ValueError("mini-subtree no longer contains all four witness tiers")
    box = box_for_prefix(splits,root)
    axis,cut = splits[root]
    cut = Q(cut) if cut is not None else sum(box[axis])/2
    sources = {}
    def subtree(lean, path, bounds):
        name = "mini"+path[len(root):]
        if path in records:
            lean.append(emit_leaf(path, bounds, *records[path], name+"Leaf"))
            return "(.leaf "+name+"Leaf)"
        i,v = splits[path]
        v = Q(v) if v is not None else sum(bounds[i])/2
        low,high = geo.split_box(bounds,i,v)
        return f"(.split {i} {qlit(v)} {subtree(lean,path+'0',low)} {subtree(lean,path+'1',high)})"
    for i,ch in enumerate(geo.split_box(box,axis,cut)):
        lean = header("Core")
        tree = subtree(lean, root+str(i), ch)
        lean.extend([f"noncomputable def miniShard{i} : Tree := {tree}",
             f"theorem shard{i}_ok : checkLi5TreeAtFast "
             f"(Box.child ({boxlit(box)} : Box) {axis} {qlit(cut)} {str(bool(i)).lower()})"
             f" miniShard{i} = true := by decide +kernel",
             "end W4Ionization.LithiumDianion"])
        sources[f"Li5FastMini{i}"] = "\n\n".join(lean)+"\n"

    return sources


if __name__ == "__main__":
    main()
