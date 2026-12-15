import argparse
import json
from collections import defaultdict

from generate_dyadic_box import OUT


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--prefix",default="MergedGap")
    p.add_argument("--values",default=str(OUT/"merged_q_series_exact_inputs.json"))
    args=p.parse_args()
    raw=json.loads(open(args.values).read())
    values={k:[tuple(label) for label,_ in rows] for k,rows in raw["factors"].items()}
    pkg=f"{args.prefix}Factored"
    nspace=f"Phase4A.{pkg}"
    for stage,a,b in (("zz","z","z"),("positive","zz","a"),("pp","p","p"),("negative","pp","q")):
        plan=defaultdict(list)
        for i,x in enumerate(values[a]):
            for j,y in enumerate(values[b]):
                plan[tuple(u+v for u,v in zip(x,y))].append(f"(value{a}{i}, value{b}{j})")
        assert sorted(plan)==values[stage]
        imports=[f"import {pkg}{name}Data" for name in sorted({a,b,stage})]
        out=[*imports,f"import {pkg}Base",f"namespace {nspace}",
             "set_option maxRecDepth 20000","set_option maxHeartbeats 0",
             "def multiplySelected (pairs : List (Int × Int)) := "
             "symClip layout (pairs.foldl (fun acc (a,b) => acc+a*b) 0)"]
        for begin in range(0,len(plan),24):
            keys=values[stage][begin:begin+24]
            products=", ".join("["+", ".join(plan[key])+"]" for key in keys)
            targets=", ".join(f"value{stage}{i}" for i in range(begin,begin+len(keys)))
            out.append(f"noncomputable def direct{stage}{begin} : List (List (Int × Int)) := [{products}]")
            out.append(f"theorem directCheck{stage}{begin} : "
                       f"((direct{stage}{begin}.map multiplySelected) == [{targets}]) = true := by decide +kernel")
        module=f"{pkg}{stage}DirectCheck"
        (OUT/f"{module}.lean").write_text("\n".join(out)+f"\nend {nspace}\n")


if __name__=="__main__":
    main()
