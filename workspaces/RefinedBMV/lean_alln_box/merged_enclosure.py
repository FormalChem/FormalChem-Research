"""Exact integer F1 enclosure at shift (20,4), with one packed (q,x) plane per beta row."""
from pathlib import Path
import argparse
import json
import sys

BASE = Path(__file__).resolve().parent.parent
EVIDENCE = BASE if (BASE / "all_n_cubic_v3").is_dir() else BASE.parents[1] / "evidence/RefinedBMV"
sys.path.extend(str((EVIDENCE if name.startswith("all_n_cubic") else BASE) / name) for name in (
    "phase4a_design", "lean_alln/.olean_alln/python", "all_n_cubic_complete", "all_n_cubic_v3"))
from dyadic_enclosure import factor_mass
from finite_form import interior_parts, multiply, substitute_la
from generate_dyadic_box import seed, project
from generate_series import as_int, points_from_polys, sparse_series
from taylor_certificate import power_bounds, bernstein_bounds


def factors():
    _, ua, ub, z, p = map(substitute_la, interior_parts())
    return {"G": (multiply(z, ub), 9, 1, 36), "H": (multiply(ua, ub), 2, 2, 4),
            "P": (p, 10, 2, 72), "Q": ({(0,0,0,0,0,0,4,0): 1}, 0, 0, 1)}


def rounded(part, shift, qshift, denominator, kmax, lmax, d, bits, majorant):
    if majorant:
        part = {key: abs(c)*(-1)**key[-1] for key, c in part.items()}
    source, den = sparse_series(part, shift, kmax, d)
    assert den == denominator
    fixture = [(label, {str(i): c for i,c in points_from_polys(row,d).items()})
               for label, row in sorted(source.items())]
    trace = {"K": kmax, "jet": d, "factors": {"f": fixture}}
    return seed(trace, lmax, bits, {"f": qshift}, majorant)["f"]


def product(rows, square, last, indices, selected):
    norm = lambda n: sum(abs(v) for row in rows[n] for v in row.values())
    width = ((norm(square)**2*norm(last)).bit_length()+8)//8*8
    width = max(8, width)
    left = [as_int(row, width) for row in rows[square]]
    right = [as_int(row, width) for row in rows[last]]
    size = max(selected)+1
    squares = []
    for k in range(size):
        r = sum(left[i]*left[k-i]*(1 if 2*i == k else 2) for i in range(k//2+1))
        squares.append(as_int(project(r,width,indices),width))
    return {k: project(sum(squares[i]*right[k-i] for i in range(k+1) if right[k-i]),
                       width,indices) for k in selected}


def check(pairs, d, bits, emit=None, replay=None, shards=None, caps=None):
    kmax, lmax = caps or (max(pairs), max(l for row in pairs.values() for l in row))
    if any(k > kmax or any(l > lmax for l in ls) for k, ls in pairs.items()):
        raise ValueError("selected pair is outside the certified rectangle")
    stride = 2*d+1
    indices = [l*stride+j for l in range(lmax+1) for j in range(d+1)]
    cols = list(range(lmax+1))
    parts = factors()
    def both(data, inds):
        return [product(data, a,b,inds,pairs) for a,b in (("G","H"),("P","Q"))]

    rows = {n: rounded(*args,kmax,lmax,d,bits,False) for n,args in parts.items()}
    pos,neg = both(rows,indices)
    norms = {n:[{l: sum(abs(row.get(l*stride+j,0)) for j in range(d+1)) for l in cols}
                for row in rr] for n,rr in rows.items()}
    # A floored jet coefficient has error less than one unit at the common scale.
    upper = {n:[{l:v+(d+1 if n!="Q" or (k==0 and l>=4) else 0) for l,v in row.items()}
                for k,row in enumerate(rr)] for n,rr in norms.items()}
    ap,an = both(norms, cols)
    ep,en = both(upper, cols)
    if replay is None:
        del rows, norms, upper
    low = {n: rounded(*args,kmax,lmax,d,bits,True) for n,args in parts.items()}
    pp,pn = both(low,indices)
    if replay is None:
        del low
    mass = {}
    for n,(part,a,b,den) in parts.items():
        table = factor_mass({key:c*den for key,c in part.items()},a,b,1,kmax,lmax,1<<bits)
        mass[n] = [{l:table.get((k,l),0) for l in cols} for k in range(kmax+1)]
    mp,mn = both(mass,cols)
    if replay is not None:
        replay(rows, norms, upper, low, mass)
    results = []
    jets = []
    for k,ls in pairs.items():
        for l in ls:
            at = lambda s,j: s[k].get(l*stride+j,0)
            v = lambda s: s[k].get(l,0)
            coeffs = [at(pos,j)-at(neg,j) for j in range(d+1)]
            err = v(ep)+v(en)-v(ap)-v(an)
            tail = v(mp)+v(mn)-sum(at(pp,j)+at(pn,j) for j in range(d+1))
            assert err>=0 and tail>=0
            lo = power_bounds(coeffs)[0]
            if lo<=err+tail:
                lo = bernstein_bounds(coeffs)[0]
            results.append((k,l,lo>err+tail))
            if (emit is not None or shards is not None) and lo>err+tail:
                jets.append((k,l,coeffs,err+tail))
    if emit is not None:
        if any(not ok for _,_,ok in results):
            raise ValueError("requested fixture includes an unresolved margin")
        emit_jets(emit, d, jets)
    if shards is not None:
        emit_shards(shards, d, bits, kmax, lmax, jets)
    return results


def emit_jets(module, degree, jets):
    if not module.isidentifier() or not module.isascii():
        raise ValueError("invalid Lean module name")
    lines = ["import BoxJetCheck", "", "namespace RefinedBMV.AllNCubic.Interior",
             "set_option maxRecDepth 20000", "set_option maxHeartbeats 0", ""]
    for k,l,coeffs,err in jets:
        name = f"{module}Jet{k}_{l}"
        vals = ", ".join(hex(c) for c in coeffs)
        lines += [f"def {name} : BoxIntegerJet := ⟨#[{vals}], {hex(err)}⟩",
                  f"theorem {name}_check : {name}.check {degree} = true := by decide +kernel", ""]
    lines += ["end RefinedBMV.AllNCubic.Interior"]
    (Path(__file__).resolve().parent/(module+".lean")).write_text("\n".join(lines)+"\n")


def emit_shards(prefix, degree, bits, kmax, lmax, jets):
    if not prefix.isidentifier() or not prefix.isascii():
        raise ValueError("invalid module prefix")
    src = Path(__file__).resolve().parent
    manifest = []
    for offset in range(0,len(jets),160):
        shard = jets[offset:offset+160]
        module = f"{prefix}Part{offset//160}"
        path=src/(module+".lean")
        checker_module="BoxJetCheck"
        if degree==40 and prefix.startswith("BoxMarginsShared") and any(
                cs[0]+sum(min(0,x) for x in cs[1:])<=err for _,_,cs,err in shard):
            checker_module="BoxPackedBernstein40"
            if (src/".olean_box"/(module+".olean")).is_file() and path.is_file():
                with path.open() as stream:previous=stream.readline().strip().split()
                if previous in (["import","BoxJetCheck"],["import","BoxBernsteinWeights40"],["import","BoxPackedBernstein40"]):
                    checker_module=previous[1]
        checker={"BoxJetCheck":None,"BoxPackedBernstein40":"box_packed_bernstein_group40",
                 "BoxBernsteinWeights40":"box_bernstein_group40"}[checker_module]
        lines = ["import "+checker_module, "", "namespace RefinedBMV.AllNCubic.Interior", "",
                 "set_option maxRecDepth 20000", "set_option maxHeartbeats 0", ""]
        for start in range(0,len(shard),8):
            entries = shard[start:start+8]
            name = f"{module}Group{start//8}"
            lines.append(f"def {name} : Array (Nat × Nat × BoxIntegerJet) := #[")
            for i,(k,l,coeffs,err) in enumerate(entries):
                vals=", ".join(hex(c) for c in coeffs)
                comma="," if i+1<len(entries) else ""
                lines.append(f"  ({k}, {l}, ⟨#[{vals}], {hex(err)}⟩){comma}")
                manifest.append([k,l,module,name,i])
            lines += ["]", f"theorem {name}_check : {name}.all (fun t => t.2.2.signCheck {degree}) = true := by"]
            if checker is not None:lines.append("  apply "+checker)
            lines += ["  decide +kernel",""]
        lines += ["end RefinedBMV.AllNCubic.Interior", ""]
        text="\n".join(lines)
        if not path.exists() or path.read_text()!=text:
            from emit_tile_stages import write_text_if_changed
            if checker is not None and path.is_file():
                saved=src/".olean_box"/"direct-weight-margins"/path.name
                saved.parent.mkdir(exist_ok=True)
                if not saved.exists():write_text_if_changed(saved,path.read_text())
            write_text_if_changed(path,text)
    path=src/".olean_box"/(prefix+"_points.json")
    text=json.dumps(dict(degree=degree,bits=bits,kmax=kmax,lmax=lmax,entries=manifest),separators=(",",":"))+"\n"
    if not path.exists() or path.read_text()!=text:
        path.write_text(text)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--degree",type=int,default=48)
    p.add_argument("--bits",type=int,default=256)
    p.add_argument("--row",type=int)
    p.add_argument("--last-row", type=int)
    p.add_argument("--emit", metavar="MODULE")
    p.add_argument("--shards", metavar="PREFIX")
    p.add_argument("--missing-from", metavar="PREFIX", action="append", default=[])
    args = p.parse_args()
    cert = json.loads((BASE/"phase4a_design"/"certificate_tight_strips.json").read_text())
    source = cert["box_ladder"][-2]["unresolved"] if args.row is None else {
        str(k):cert["box_rows"][str(k)] for k in range(args.row, (args.last_row or args.row)+1)}
    prefix = args.shards
    if args.last_row is not None and prefix is None:
        prefix = f"BoxMargins{args.row}To{args.last_row}"
    source = {int(k):ls for k, ls in source.items()}
    caps = max(source), max(l for row in source.values() for l in row)
    if args.missing_from:
        if prefix is None or prefix in args.missing_from:
            p.error("--missing-from requires a new shard prefix")
        finished = set()
        for name in args.missing_from:
            if not name.isascii() or not name.isidentifier():
                p.error("invalid source prefix")
            data = json.loads((Path(__file__).resolve().parent/".olean_box"/(name+"_points.json")).read_text())
            finished.update((k,l) for k,l,*_ in data["entries"])
        source = {k:[l for l in ls if (k,l) not in finished] for k,ls in source.items()}
        source = {k:ls for k,ls in source.items() if ls}
    rr = check(source,args.degree,args.bits,args.emit,shards=prefix,caps=caps) if source else []
    print(json.dumps({"shift":[20,4],"degree":args.degree,"bits":args.bits,"pairs":len(rr),
                      "passed":sum(ok for k,l,ok in rr),"unresolved":[[k,l] for k,l,ok in rr if not ok]}))
