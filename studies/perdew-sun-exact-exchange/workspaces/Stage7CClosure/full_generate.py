"""Emit full signed certificates. Run with the unpol7_stage7.json archive."""
import argparse
from pathlib import Path

import full_diagnostic as d
import factored_generate as f
from factored_generate import HERE


def header(*modules):
    return "".join(f"import Stage7CClosure.{x}\n" for x in modules) + """
namespace Stage7C.Full
open Factored
set_option maxRecDepth 32768
set_option maxHeartbeats 180000000

"""


def data(output):
    h = header("FullGram")
    for name,rows,convert in (("rawE",d.projected[:8],lambda x:x),
                              ("highY",d.projected[8:],lambda x:x>>64),
                              ("lowY",d.projected[8:],lambda x:x%2**64)):
        h += f"def {name} : Nat → Nat\n"
        for b,block in enumerate(zip(*rows)):
            values = [2**143 + convert(v) for _,x,y in block for v in (x,y)]
            if not all(0 <= v < 2**144 for v in values):
                raise OverflowError(name)
            z = sum(v << (144*i) for i,v in enumerate(values))
            h += f"  | {b} => {hex(z)}\n"
        h += "  | _ => 0\n\n"
    h += """def hermite : Signed.Family := ⟨blocksE, rawE⟩
def high : Signed.Family := ⟨blocksY, highY⟩
def low : Signed.Family := ⟨blocksY, lowY⟩

"""
    for name,check,n,blocks in [("hermite","matchE (rawE b)",30,"blocksE"),
                                 ("yukawa","matchY (highY b) (lowY b)",7,"blocksY")]:
        parts = []
        for i in range(n):
            parts.append(f"{name}{i}")
            h += f"private theorem {parts[-1]} : {check.replace(' b)',f' {i})')} {i} = true := by decide +kernel\n"
        h += f"\ntheorem {name}_ok : each (fun b => {check} b) {blocks}.length = true := by\n"
        h += f"  change each _ {n} = true\n  simp only [each, " + ", ".join(parts) + ", Bool.and_true]\n\n"
    h += "end Stage7C.Full\n"
    (output/"FullData.lean").write_text(h)


def band(i,output,n,chunk):
    v = f"{i:03}"
    name = "FullTable"+v
    w,h = "table"+v, "caps"+v
    _,_,rows = f.table(i,n)
    plan = [d.search(row,n,strict=True)[1] for row in d.physical[i]]
    if not all(plan):
        raise ValueError((i,n,"unresolved",[r[1] for r,x in zip(d.physical[i],plan) if not x]))
    e,y = d.caps(i,n)
    if max(y) >= 2**64:
        raise OverflowError(y)
    word = sum(a << (64*j) for j,a in enumerate(y))
    t = f.grouped(i,n).replace("Stage7CClosure.FactoredEval","Stage7CClosure.FullEval")
    t = t.replace("namespace Stage7C.Factored","namespace Stage7C.Full\nopen Factored")
    t = t.split("end Stage7C.Factored")[0]
    t += f"def {h} : Caps := ⟨{e}, {hex(word)}⟩\n\n"
    t += f"theorem {h}_ok : checkCaps {w} {h} = true := by\n"
    t += "  rw [checkCaps,Bool.and_eq_true]\n  constructor <;> decide +kernel\n\nend Stage7C.Full\n"
    (output/(name+".lean")).write_text(t)
    parts,legs,imports = [],[],[]
    code = 0
    for number,(row,ss) in enumerate(zip(d.physical[i],plan),1):
        _,j,A,B,c,_,top,rem = row
        code += number << (144*j)
        subs = []
        for r,z,k,right,ts in ss:
            key = f"{v}_{len(legs):04}"
            side = str(right).lower()
            xs = str([tuple(x) for x in ts]).lower()
            pc = "section"+key
            prefix = f"{w} {h} {A << 97} {B << 97} {c} {top-rem}"
            t = f"private def data{key} : Cache := {f.cache_text(c,r,right,rows)}\n\n"
            t += f"def {pc} : Piece := ({r}, {z}, {k}, {side}, data{key}, {xs})\n\n"
            t += f"theorem {pc}_ok : checkPiece {prefix} {pc} = true := by\n"
            t += f"  unfold {pc}\n  apply piece_ok <;> decide +kernel\n\n"
            legs.append(t)
            subs.append("record "+pc+"_ok")
            c = r
        parts.append("[" + ", ".join(subs) + "]")
    for m in range(0,len(legs),chunk):
        shard = f"FullRadial{v}{m//chunk:03}"
        imports.append(shard)
        (output/(shard+".lean")).write_text(header(name)+"".join(legs[m:m+chunk])+"end Stage7C.Full\n")
    t = header("SignedBatch"+v,*imports)
    t += f"def batch{v} : BandProof Signed.signed{v} :=\n"
    t += f"  ⟨{w}, {h}, {A << 97}, {B << 97}, {hex(code)}, [\n    "
    t += ",\n    ".join(parts) + "],\n"
    t += f"    {w}_ok, {h}_ok, by decide +kernel, by decide +kernel,\n"
    t += "    by decide +kernel, by decide +kernel⟩\n\nend Stage7C.Full\n"
    (output/f"FullBatch{v}.lean").write_text(t)
    print(i,n,len(plan),len(legs),len(imports),flush=True)



def aggregate(output,bands):
    vs = [f"{i:03}" for i in sorted(bands)]
    t = header("FullCover", *("FullBatch"+v for v in vs))
    t += "def completed : List Signed.RowPlan := [\n  " + ",\n  ".join("Signed.signed"+v for v in vs) + "]\n\n"
    for v in vs:
        t += f"private theorem done{v} : Complete Signed.signed{v} :=\n"
        t += f"  complete batch{v} (by decide +kernel)\n\n"
    t += "theorem all_complete : ∀ x ∈ completed, Complete x :=\n"
    t += "".join(f"  prepend done{v} (\n" for v in vs) + "  by simp" + ")"*len(vs)
    (output/"FullBatches.lean").write_text(t+"\n\nend Stage7C.Full\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("--output",type=Path,default=Path("build/stage7c6/generated"))
    parser.add_argument("--bands",type=int,nargs="+",default=[*range(10), *range(12,20),
        21,25,26,29,30,32,35,36,38,39,42])
    parser.add_argument("--degree",type=int)
    parser.add_argument("--chunk",type=int,default=6)
    args = parser.parse_args()
    d.initialize(args.certificate,args.output)
    data(args.output)
    for i in args.bands:
        band(i,args.output,args.degree or (12 if i < 20 else 16),args.chunk)
    aggregate(args.output,args.bands)
