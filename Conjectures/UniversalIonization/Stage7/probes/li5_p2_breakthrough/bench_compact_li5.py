"""Measure the lithium geometry certificate. Run with python3 -B.

histogram recomputes the scalar slack of the stored certificates. slice refits
parents intersecting 3 < r₁ < 143 and forest samples intact subtrees. These two
modes need SciPy. interval checks degree-three blocks and derivative enclosures.

All Lean modes use the same ordered sample and time lean inside the build queue.
kernel recomputes integer Bernstein rows, grid packs its physical inputs, and
packed instead supplies packed integer witnesses. profile separates data and
proof modules. baseline times the original data, proofs, and two corner subchecks.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
import json
import math
import os
from pathlib import Path
import random
import re
import shlex
import subprocess
import sys
import tempfile

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import bench_fast_li5 as old
import li5_geometry_p2 as geo

SEED = 20261212
ROOT = ((Q(0), Q(700)),) * 5
TARGETS = (Q("38.500"), Q("38.492"), Q("38.40"))
BINS = tuple(map(Q, ("0", ".001", ".008", ".01", ".1", "1", "10")))
parse_q = lru_cache(maxsize=32768)(Q)
minimum = lru_cache(maxsize=65536)(geo.min_1d_q)


def children(box, split):
    axis, cut = split
    return geo.split_box(box, axis, parse_q(cut) if cut is not None else None)


def certified_scalar(box, kind, payload):
    """Scalar slack of an existing record, conditional on its stored angular minors."""
    if kind == "p1_gram":
        subset, factors = payload
        return geo.bound_zero_barta_q(box, geo.gram_matrix_q(factors), subset)
    if kind in ("outer","triangle"):
        return geo.bound_zero_barta_q(box, outer=kind == "outer")
    if kind != "p12":
        raise ValueError(f"unknown witness tier {kind}")
    s = list(map(parse_q, payload["s"]))
    energy = [x*x for x in s]
    slopes = [Q(-3)] * 5
    intercept = Q(0)
    for k, (i, j) in enumerate(geo.PAIRS):
        edge = parse_q(payload["K"][k])**2
        energy[i] += edge
        energy[j] += edge
        if payload["t_cuts"][k] is None:
            a, b = (sum(box[t])/2 for t in (i,j))
            cap = box[i][1]+box[j][1]
            _, u, v = geo.tangent_sum_q(a,b,Q(0))
            u -= geo.BETA/cap**2
            v -= geo.BETA/cap**2
            z = 5/cap
        else:
            u, v = map(parse_q, payload["d_slopes"][k])
            z = parse_q(payload["m_vals"][k])
        slopes[i] += u
        slopes[j] += v
        intercept += z
    constant = intercept - sum((1+geo.BETA/hi**2)*e/4 for (_,hi),e in zip(box,energy))
    constant -= sum(parse_q(x)**2 for key in ("U","V") for row in payload[key] for x in row)
    return constant + sum(minimum(i,*box[i],slopes[i]) for i in range(5))


def histogram_chunk(items, refit=False):
    counts = Counter()
    low = None
    for box, kind, payload in items:
        slack = certified_scalar(box,kind,payload) - TARGETS[0]
        counts[bisect_right(BINS, slack)] += 1
        if refit and kind=="p12" and slack<Q(".001"):
            try:
                compact_inputs(box,payload,Counter())
                counts["rounded_tight_ok"] += 1
            except ValueError:
                counts["rounded_tight_failed"] += 1
        low = slack if low is None else min(low,slack)
    return counts, low


def tree_data():
    data = json.loads(old.DATA.read_bytes())
    records = {p:(k,v) for p,k,v in data["records"]}
    if (len(records) != len(data["records"]) or len(records) != data["leaves"]
            or data["unvisited"] or data["fails"] or data["status"] != "certified"
            or Q(data["target"]) != TARGETS[0] or Q(data["max_r"]) != 700):
        raise ValueError("unexpected geometry data")
    splits = data["splits"]
    nodes = records.keys() | splits.keys()
    if (records.keys() & splits.keys() or len(splits)+1 != len(records) or "" not in nodes
            or any(p+"0" not in nodes or p+"1" not in nodes for p in splits)):
        raise ValueError("incomplete binary tree")
    return splits,records


def histogram(refit=False):
    splits,records = tree_data()
    def chunks():
        stack = [("",ROOT)]
        batch = []
        while stack:
            path,box = stack.pop()
            if path in records:
                batch.append((box,*records[path]))
                if len(batch) == 600:
                    yield batch
                    batch = []
            else:
                stack.extend((path+str(j),ch) for j,ch in enumerate(children(box,splits[path])))
        if batch:
            yield batch
    counts = Counter()
    low = None
    with ProcessPoolExecutor(max_workers=3) as pool:
        from itertools import repeat
        for row,m in pool.map(histogram_chunk,chunks(),repeat(refit)):
            counts.update(row)
            low = m if low is None else min(low,m)
    total = sum(counts[i] for i in range(len(BINS)+1))
    if total != len(records):
        raise ValueError("incomplete traversal")
    print(json.dumps(dict(edges=list(map(str,BINS)), bins=[counts[i] for i in range(len(BINS)+1)],
                          minimum_slack=str(low), total=total,
                          **({k:counts[k] for k in ("rounded_tight_ok","rounded_tight_failed")} if refit else {}))))


def parent_bound(job):
    """Refit on the original, uncut parent, permitting a full-tree graft."""
    import numpy as np
    from scipy.optimize import minimize

    path,box,grams = job
    low = max(geo.bound_zero_barta_q(box,outer=k) for k in (True,False))
    for subset,fac in grams:
        low = max(low,geo.bound_zero_barta_q(box,geo.gram_matrix_q(fac),subset))
    basic = low
    tried = low < max(TARGETS)
    if tried:
        dual,_ = geo.propose_dual_constc(box,np,minimize)
        approx,cert,_ = geo.eval_constc_cert(box,*dual,np)
        if approx >= float(min(TARGETS)):
            # Proposal arithmetic never authorizes a merge.
            for _ in range(7):
                try:
                    low = max(low,geo.verify_p12_constc_q(box,cert))
                    break
                except ValueError as exc:
                    m = re.fullmatch(r"(?:Bernstein|Close) fail \((\d+), (\d+)\)",str(exc))
                    if not m:
                        raise
                    i = geo.PAIRS.index(tuple(map(int,m.groups())))
                    cert["m_vals"][i] -= Q(1,4000)
    width = max((h-l)/(Q(1,4)+l) for l,h in box)
    return path,basic,low,width,tried


def slice_counts(forest=False):
    splits,records = tree_data()
    sizes = {p:1 for p in records}
    for p in sorted(splits,key=len,reverse=True):
        sizes[p] = sizes[p+"0"]+sizes[p+"1"]
    # The slab has width 140 in the ambient cube. A separate, seeded sample
    # of intact subtrees measures compression in the densely refined core.
    if forest:
        frontier = []
        stack = [""]
        while stack:
            p = stack.pop()
            if sizes[p] <= 96:
                frontier.append(p)
            else:
                stack.extend((p+"0",p+"1"))
        rng = random.Random(SEED)
        roots = []
        for i in range(0,len(frontier),5):
            roots.append(rng.choice(frontier[i:i+5]))
    else:
        roots = [""]
    stack = [(p,old.box_for_prefix(splits,p)) for p in roots]
    jobs = []
    active = set()
    while stack:
        path,box = stack.pop()
        if not forest and not (box[0][0] < 143 and box[0][1] > 3):
            continue
        active.add(path)
        if path in splits:
            grams = [records[t][1] for t in (path+"0",path+"1")
                     if t in records and records[t][0]=="p1_gram"]
            jobs.append((path,box,grams))
            stack.extend((path+str(j),ch) for j,ch in enumerate(children(box,splits[path])))
    print("roots",len(roots),"active split boxes",len(jobs),flush=True)
    with ProcessPoolExecutor(max_workers=3) as pool:
        bounds = {p:(base,bound,width,tried)
                  for p,base,bound,width,tried in pool.map(parent_bound,jobs,chunksize=8)}
    for target in TARGETS:
        for method in ("basic","width_gate","unrestricted"):
            counts = {}
            for p in sorted(active,key=len,reverse=True):
                if p in records:
                    counts[p] = (1,1,0,int(records[p][0]=="p12"))
                    continue
                a,b,w,_ = bounds[p]
                bound = b if method=="unrestricted" or (method=="width_gate" and w<Q(".45")) else a
                if bound >= target:
                    counts[p] = (1,1,int(bound==b and a<target and w>=Q(".45")),int(a<target))
                else:
                    left,right = (counts.get(t,(0,sizes[t],0,0)) for t in (p+"0",p+"1"))
                    counts[p] = tuple(x+y for x,y in zip(left,right))
            n,full,early,p12 = (sum(counts[p][i] for p in roots) for i in range(4))
            full += sizes[""]-sum(sizes[p] for p in roots)
            print(json.dumps(dict(target=str(target),method=method,slice_original=len(active)-len(jobs),
                  slice_leaves=n,full_grafted=full,retained_early_p12=early,
                  original_p12=sum(k=="p12" for p,(k,_) in records.items() if p in active),
                  retained_p12=p12,tree_tiers=dict(Counter(k for k,_ in records.values())),
                  attempted=sum(r[3] for r in bounds.values()),
                  attempted_above_gate=sum(r[3] and r[2]>=Q(".45") for r in bounds.values()))),flush=True)


def input_grid(box,payload):
    slack = certified_scalar(box,"p12",payload) - TARGETS[0]
    den = 1000000 if slack < Q(".001") else 10000
    def quantize(v):
        if isinstance(v,list):
            return [quantize(x) for x in v]
        return None if v is None else Q(round(Q(v)*den),den)
    cert = {k:quantize(v) for k,v in payload.items()}
    return cert,den


def compact_inputs(box,payload,stats):
    cert,den = input_grid(box,payload)
    stats["grid_"+str(den)] += 1
    c = [(1+geo.BETA/hi**2)/4 for _,hi in box]
    K = [[Q(0)]*5 for _ in box]
    U,V,s = (cert[k] for k in ("U","V","s"))
    for (i,j),k in zip(geo.PAIRS,cert["K"]):
        K[i][j] = K[j][i] = k
    angles = []
    slopes = [Q(-3)] * 5
    polys = []
    for idx,(i,j) in enumerate(geo.PAIRS):
        a,b = (sum(box[t])/2 for t in (i,j))
        g = -2*(c[i]*(1-s[i])+c[j]*(1-s[j]))*K[i][j]
        g -= 2*sum(c[k]*K[k][i]*K[k][j] for k in range(5))
        g -= 2*sum(row[i]*row[j] for row in U)
        B = sum(row[i]*row[j] for row in V)
        cut = cert["t_cuts"][idx]
        if cut is None:
            if g or B:
                raise ValueError("quantization spoiled triangle")
            cap = box[i][1]+box[j][1]
            _,u,v = geo.tangent_sum_q(a,b,Q(0))
            u -= geo.BETA/cap**2
            v -= geo.BETA/cap**2
            angles.append(None)
        else:
            u,v = cert["d_slopes"][idx]
            m = cert["m_vals"][idx]
            dl = geo.sqrt_lo_q(a*a+b*b-2*a*b*cut,den)
            gap = max(box[i][1]-box[j][0],box[j][1]-box[i][0])
            du = geo.sqrt_hi_q(gap**2+2*box[i][1]*box[j][1]*(1-cut),den)
            if cut<1:
                cap = ((box[i][0]**2+box[j][0]**2+geo.BETA)/du +
                       geo.quad_min_on_interval(-3*B,g,B,cut,Q(1)) -
                       max(u*x for x in box[i])-max(v*x for x in box[j]))
                m = min(m,Q(math.floor(cap*den),den))
            A = a*a+b*b+geo.BETA
            t,w = (a*a+b*b)/(2*a*b),-1/(2*a*b)
            for step in range(16):
                corners = [[-A*(x*x+y*y-2*x*y*t),0,
                            2*(A+2*a*(x-a)+2*b*(y-b))+A*(1+2*x*y*w),
                            2*(g*t-3*B*t*t+B-m-u*x-v*y),0,2*(g*w-6*B*t*w),0,-6*B*w*w]
                           for x in box[i] for y in box[j]]
                if all(geo.bernstein_nonneg(p,dl,a+b) for p in corners):
                    break
                m -= Q(2**step,den)
            else:
                raise ValueError("rounded corner failed")
            if den == 1000000:
                # Rounding five radial lower bounds may consume the entire
                # margin. Reclaim a few grid units only on checked angular lines.
                gain = Q(16,den)
                if cut < 1:
                    gain = min(gain,Q(math.floor((cap-m)*den),den))
                if gain > 0:
                    raised = [p[:3]+[p[3]-2*gain]+p[4:] for p in corners]
                    if all(geo.bernstein_nonneg(p,dl,a+b) for p in raised):
                        corners,m = raised,m+gain
            polys.append((corners,dl,a+b))
            cert["m_vals"][idx] = m
            angles.append((m,u,v,cut,dl,du))
        slopes[i] += u
        slopes[j] += v
    lower = [Q(math.floor(geo.min_1d_q(i,*box[i],v)*den),den) for i,v in enumerate(slopes)]
    total = certified_scalar(box,"p12",geo.encode_cert(cert))
    total -= sum(geo.min_1d_q(i,*box[i],v)-lower[i] for i,v in enumerate(slopes))
    if total < TARGETS[0]:
        raise ValueError(f"grid {den} loses leaf at {float(total)}")
    return cert,K,c,angles,lower,polys


def pack_words(values):
    width = max(1,*(x.bit_length() for x in values))
    return f"({width}) {sum(v << (i*width) for i,v in enumerate(values))}"


def packed_corner(poly,lo,hi,stats):
    den = math.lcm(*(Q(x).denominator for x in poly))
    coeff = [int(x*den) for x in poly]
    def cover(l,h,depth):
        d = math.lcm(l.denominator,h.denominator)
        a,b = int(l*d),int(h*d)
        w = [sum(coeff[i]*math.comb(i,j)*a**(i-j)*b**j*d**(7-i)*math.comb(7-i,k-j)
                 for i in range(8) for j in range(max(0,k-7+i),min(i,k)+1)) for k in range(8)]
        if min(w)<0:
            if depth == 0:
                raise ValueError("packed corner exceeds checker depth")
            mid = (l+h)/2
            return f"(.split {cover(l,mid,depth-1)} {cover(mid,h,depth-1)})"
        scale = math.gcd(*w) or 1
        peak = sum(abs(c)*(abs(a)+7*abs(b))**i*(8*d)**(7-i) for i,c in enumerate(coeff))
        point = 8+peak+sum(c*7**i for i,c in enumerate(w))
        z,dn = coeff[-1],1
        for c in reversed(coeff[:-1]):
            dn *= d*(1+point)
            left,right = c*dn,(a+b*point)*z
            z = left+right
            stats["packed_horner_bits"] = max(stats["packed_horner_bits"],*(x.bit_length() for x in (dn,left,right,z)))
        words = [c//scale for c in w]
        stats["packed_coef_bits"] = max(stats["packed_coef_bits"],*(c.bit_length() for c in coeff+words))
        return f"(.segment {a} {b} {d-1} {scale-1} {point} (unpackWords {pack_words(words)}))"
    words = [2*v if v>=0 else -2*v-1 for v in (coeff[i] for i in (0,2,3,5,7))]
    return "⟨⟨unpackPoly "+pack_words(words)+f", {den-1}⟩, "+cover(lo,hi,8)+"⟩"


PACKED = """private def unpackWord (w z i : Nat) := (z >>> (i*w)) &&& ((1 <<< w)-1)
private def unpackWords (w z : Nat) := (List.range 8).map (unpackWord w z)
private def unpackPoly (w z : Nat) : List Int :=
  let c := fun i => let x := unpackWord w z i
                    if x%2=0 then Int.ofNat (x/2) else Int.negSucc (x/2)
  [c 0,0,c 1,c 2,0,c 3,0,c 4]"""


def emit_compact(box,payload,idx,stats,mode):
    cert,K,c,angles,lower,polys = compact_inputs(box,payload,stats)
    src = []
    def lit(x):
        q = Q(x)
        stats["input_bits"] = max(stats["input_bits"],q.numerator.bit_length(),q.denominator.bit_length())
        return old.qlit(q)
    ident = f"compact{idx}"
    src.append(f"noncomputable def {ident}Box : Box := "+
               "⟨"+old.vec([x for x,_ in box],lit)+", "+old.vec([y for _,y in box],lit)+"⟩")
    ss = [[".triangle"]*5 for _ in box]
    covers = iter(polys)
    for (i,j),angle in zip(geo.PAIRS,angles):
        if angle:
            vals = [lit(x) for x in angle]
            witness = "(fun _ _ => computedCorner)"
            if mode=="packed":
                corners,lo,hi = next(covers)
                cs = [packed_corner(poly,lo,hi,stats) for poly in corners]
                witness = f"{ident}Pair{i}{j}"
                src.append(f"private noncomputable def {witness} (x y : Bool) : Corner := " +
                           f"if x then (if y then {cs[3]} else {cs[2]}) else (if y then {cs[1]} else {cs[0]})")
            ss[i][j] = "(.angular ⟨⟨"+", ".join(vals[:3])+"⟩, "+", ".join(vals[3:])+"⟩ "+witness+")"
    src.append(f"noncomputable def {ident}Leaf : Leaf := compactP12 {ident}Box "+
               "⟨(fun i => (1+beta/sq ("+ident+"Box.hi i))/4), "+old.matrix(K,lit)+", "+old.vec(cert["s"],lit)+"⟩ "+
               " ".join(old.lean_list(old.vec(row,lit) for row in cert[k]) for k in ("U","V"))+
               " "+old.matrix(ss,str)+" "+old.vec(lower,lit))
    if mode=="grid":
        den = 1000000 if certified_scalar(box,"p12",payload)-TARGETS[0]<Q(".001") else 10000
        rows = cert["U"]+cert["V"]
        values = cert["K"]+cert["s"]+[v for a in angles for v in (a or (0,)*6)]+lower+[v for row in rows for v in row]
        ints = [int(Q(v)*den) for v in values]
        if any(Q(x,den)!=v for x,v in zip(ints,values)):
            raise ValueError("value off input grid")
        packed = pack_words([2*x if x>=0 else -2*x-1 for x in ints])
        mask = sum(1<<i for i,a in enumerate(angles) if a is None)
        src[1:] = [f"noncomputable def {ident}Leaf := gridP12 {ident}Box {den-1} {packed} {mask} "
                   +f"{len(cert['U'])} {len(cert['V'])}"]
    for corners,lo,hi in polys:
        for poly in corners:
            coeff = [Q(x) for x in poly]
            # clearRow uses denominator *products*.
            d = math.prod(q.denominator for q in coeff)
            ints = [int(q*d) for q in coeff]
            stats["cleared_bits"] = max(stats["cleared_bits"],*(x.bit_length() for x in ints))
            row_widths(ints,lo,hi,stats,8)
    return src


def row_widths(coeff,lo,hi,stats,depth):
    h = lo.denominator*hi.denominator
    a,b = int(lo*h),int(hi*h)
    num,den = [coeff[-1]],[1]
    for u in reversed(coeff[:-1]):
        def linear(x,y,row):
            l = [x*z for z in row]+[0]
            r = [0]+[y*z for z in row]
            stats["transform_bits"] = max(stats["transform_bits"],*(z.bit_length() for z in l+r))
            return [p+q for p,q in zip(l,r)]
        den = linear(h,h,den)
        terms = [z*u for z in den]
        vec = linear(a,b,num)
        num = [x+y for x,y in zip(terms,vec)]
        stats["transform_bits"] = max(stats["transform_bits"],*(z.bit_length() for z in terms+num+den+vec))
    if min(num)<0:
        if depth==0:
            raise ValueError("direct row failure")
        mid = (lo+hi)/2
        row_widths(coeff,lo,mid,stats,depth-1)
        row_widths(coeff,mid,hi,stats,depth-1)


def interval_probe():
    """Evaluate degree-three blocks and a derivative enclosure using exact rationals."""
    splits,records = tree_data()
    rows = random.Random(SEED).sample(sorted((p,k,v) for p,(k,v) in records.items() if k=="p12"),50)
    stats = Counter()
    def lower(p,a,b):
        v = Q(0)
        for z in reversed(p):
            v = z + (a if v>=0 else b)*v
        return v
    def covered(p,a,b,depth):
        stats["interval_nodes"] += 1
        # Degree ≤ 3 on both blocks. x is nonnegative.
        v = lower(p[4:],a,b)
        if lower(p[:4],a,b) + (a if v>=0 else b)**4*v >= 0:
            stats["block_pass"] += 1
            return True
        der = [j*z for j,z in enumerate(p) if j]
        if ((lower(der,a,b)>=0 and lower(p,a,a)>=0)
                or (lower([-x for x in der],a,b)>=0 and lower(p,b,b)>=0)):
            stats["derivative_pass"] += 1
            return True
        if not depth:
            return False
        mid = (a+b)/2
        return covered(p,a,mid,depth-1) and covered(p,mid,b,depth-1)
    for p,_,v in rows:
        *_,pairs = compact_inputs(old.box_for_prefix(splits,p),v,stats)
        for corners,lo,hi in pairs:
            for poly in corners:
                stats["corners"] += 1
                before = stats["interval_nodes"]
                result = covered(poly,lo,hi,8)
                stats["covered"] += int(result)
                stats["root_pass"] += int(result and stats["interval_nodes"]==before+1)
    print(json.dumps(stats))


def kernel(count,mode):
    sys.path.insert(0,str(old.DATA.parents[2]/"scripts"))
    from build_li5_fast_proto import environment, MODULE_PATH, LEAN_ROOT, REPO, measured_cost
    splits,records = tree_data()
    rows = random.Random(SEED).sample(sorted((p,k,v) for p,(k,v) in records.items() if k=="p12"),50)[:count]
    stats = Counter()
    data = old.header("Core")
    proofs = []
    if mode=="packed":
        data.append(PACKED)
    for i,(p,_,v) in enumerate(rows):
        box = old.box_for_prefix(splits,p)
        if mode == "baseline":
            data.append(old.emit_leaf(p,box,"p12",v,f"compact{i}Leaf",stats).replace(
                f"private noncomputable def compact{i}Leaf : Leaf",f"noncomputable def compact{i}Leaf : Leaf"))
            data.append(f"noncomputable def compact{i}Box : Box := {old.boxlit(box)}")
        else:
            data.extend(emit_compact(box,v,i,stats,mode))
        proofs.append(f"theorem compactOK{i} : checkLeaf compact{i}Box compact{i}Leaf = true := by decide +kernel")
    print(dict(stats),flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        ws,env = environment(out)
        env["LC_ALL"] = "C"
        folder = out/MODULE_PATH
        folder.mkdir(parents=True,exist_ok=True)
        core = "Li5FastCore"
        common = ["lean","-DwarningAsError=true"]
        cmds = [shlex.join(common+["--root="+str(LEAN_ROOT),"-o",str(folder/(core+".olean")),
                                  str(LEAN_ROOT/MODULE_PATH/(core+".lean"))])]
        if mode in ("profile","baseline"):
            modules = [("CompactData",data),("CompactProof",["import W4Ionization.LithiumDianion.CompactData",
                                                              *data[1:5],*proofs])]
        else:
            modules = [("CompactBench",data+proofs)]
        if mode == "baseline":
            # Standalone timed subchecks of exactly the same cached corners.
            part = """def cornerPart (bern : Bool) (b : Box) (l : Leaf) :=
  pairs.all fun (i,j) => match l.support i j with
  | .angular p w =>
    [false,true].all fun x => [false,true].all fun y =>
      let q := w x y
      let a := b.mid i
      let t := b.mid j
      if bern then checkIntervals q.poly p.dl (a+t) 8 q.cover else
        List.isEqv (farPoly a t (if x then b.hi i else b.lo i) (if y then b.hi j else b.lo j)
          (l.g i j) (l.B i j) p.z p.u p.v) q.poly.rationals Q.eqv
  | _ => true"""
            for name,flag in (("BernOnly","true"),("CrossOnly","false")):
                modules.append((name,["import W4Ionization.LithiumDianion.CompactData",*data[1:5],part,
                               *[f"theorem part{i} : cornerPart {flag} compact{i}Box compact{i}Leaf = true := by decide +kernel"
                                 for i in range(count)]]))
        for name,src in modules:
            path = folder/(name+".lean")
            path.write_text("\n\n".join(src+["end W4Ionization.LithiumDianion"])+"\n")
            cmds.append(shlex.join(["/usr/bin/time","-v","-o",str(out/(name+".time")),*common,
                                     "--profile","-Dprofiler.threshold=1","--root="+str(out),"-o",str(path.with_suffix(".olean")),str(path)])
                        +" >"+shlex.quote(str(out/(name+".log")))+" 2>&1")
        result = subprocess.run([REPO/"scripts/build_queue.sh","bash","-ec","\n".join(cmds)],cwd=ws,env=env)
        for name,_ in modules:
            log = out/(name+".log")
            if log.exists():
                lines = log.read_text().splitlines()
                print("\n".join(lines[-28:]),flush=True)
                if result.returncode:
                    print("\n".join(line for line in lines if "error" in line),flush=True)
        result.check_returncode()
        for name,_ in modules:
            path = folder/(name+".lean")
            cost = measured_cost(out/(name+".time"),count,len(records))
            print(name,"bytes",path.with_suffix(".olean").stat().st_size,"source",path.stat().st_size,cost,flush=True)
        if count == 50 and mode in ("kernel","grid","packed"):
            from build_li5_fast_proto import MODULE
            # The audit script elaborates all declaration checks in a single do block.
            for start in range(0,count,20):
                decls = [MODULE+f".compactOK{i}" for i in range(start,min(start+20,count))]
                subprocess.run([REPO/"scripts/verify_axioms.sh", MODULE+".CompactBench", *decls],
                               env=env, cwd=ws, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("histogram","tight","slice","forest","interval","kernel","profile","baseline","packed","grid"))
    parser.add_argument("--count",type=int,choices=range(1,51),default=50)
    args = parser.parse_args()
    if args.mode in ("kernel","profile","baseline","packed","grid"):
        kernel(args.count,args.mode)
    else:
        {"histogram":histogram,"tight":lambda: histogram(True),"slice":slice_counts,"forest":lambda: slice_counts(True),"interval":interval_probe}[args.mode]()
