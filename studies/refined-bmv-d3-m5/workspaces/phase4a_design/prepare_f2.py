from collections import defaultdict
from pathlib import Path
import argparse
import json

from generate_dyadic_box import declared

HERE=Path(__file__).resolve().parent
OUT=HERE/".olean_bench"
STAGES=(("zz","z","z"),("zza","zz","a"),("bb","b","b"),("bbb","bb","b"),
        ("positive","zza","bbb"),("pp","p","p"),("negative","pp","q"))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--prefix",default="Beta")
    ap.add_argument("--values",default=str(OUT/"series_exact_inputs.json"))
    args=ap.parse_args()
    raw=json.loads(Path(args.values).read_text())
    bits,d,K=raw["bits"],raw["jet"],raw["K"]
    expected={k:[(tuple(label),{int(i):v for i,v in pts.items()})
                 for label,pts in data] for k,data in raw["factors"].items()}
    pkg=f"{args.prefix}Factored"
    namespace=f"Phase4A.{pkg}"
    base=["import FactoredSeries",f"namespace {namespace}","set_option maxRecDepth 30000",
          "set_option maxHeartbeats 0",f"def layout : Layout := ⟨{bits},{d},{K+1},1⟩"]
    file_of={}
    modules=[]
    for name,values in expected.items():
        module=f"{pkg}{name}Data"
        out=["import FactoredSeries","import PackedLiteral",f"namespace {namespace}","set_option maxRecDepth 30000",
             "set_option maxHeartbeats 0"]
        names=[declared(f"value{name}{i}",ps,bits,out) for i,(_,ps) in enumerate(values)]
        out.append(f"noncomputable def {name} : Array Int := #[{', '.join(names)}]")
        (OUT/f"{module}.lean").write_text("\n".join(out)+f"\nend {namespace}\n")
        file_of[name]=module
        modules.append(module)
    (OUT/f"{pkg}Base.lean").write_text("\n".join(base)+f"\nend {namespace}\n")
    modules.append(pkg+"Base")
    stages=STAGES if "b" in expected else (("zz","z","z"),("positive","zz","a"),
                                         ("pp","p","p"),("negative","pp","q"))
    for name,a,b in stages:
        left,right=expected[a],expected[b]
        plan=defaultdict(list)
        for i,(x,_) in enumerate(left):
            for j,(y,_) in enumerate(right):
                plan[tuple(u+v for u,v in zip(x,y))].append((i,j))
        assert sorted(plan)==[x for x,_ in expected[name]]
        src=[f"import {m}" for m in sorted({file_of[a],file_of[b],file_of[name],pkg+"Base"})]
        src += [f"namespace {namespace}","set_option maxRecDepth 30000","set_option maxHeartbeats 0"]
        module=f"{pkg}{name}Check"
        for begin in range(0,len(plan),24):
            end=min(begin+24,len(plan))
            labels=[label for label,_ in expected[name][begin:end]]
            plans=["["+", ".join(f"({i}, {j})" for i,j in plan[key])+"]" for key in labels]
            src.append(f"def plan{name}{begin} : Array (List (Nat × Nat)) := #[{', '.join(plans)}]")
            src.append(f"theorem check{name}{begin} : (scheduled layout {a} {b} plan{name}{begin} "
                       f"== ({name}.extract {begin} {end})) = true := by decide +kernel")
        (OUT/f"{module}.lean").write_text("\n".join(src)+f"\nend {namespace}\n")
        modules.append(module)
    (OUT/f"{pkg}_modules.txt").write_text("\n".join(modules)+"\n")


if __name__=="__main__":
    main()
