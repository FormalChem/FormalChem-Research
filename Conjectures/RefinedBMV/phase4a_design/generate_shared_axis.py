from collections import defaultdict
from math import factorial
from pathlib import Path
import json
import argparse

from finite_form import interior_square
from generate_dyadic_box import declared, OUT
from generate_series import axis


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--reverse",action="store_true")
    args=p.parse_args()
    reverse=args.reverse
    filename="q_series_exact_inputs.json" if reverse else "series_exact_inputs.json"
    prefix="SharedGap" if reverse else "SharedAxis"
    namespace="Phase4A.SharedGap" if reverse else "Phase4A.Shared"
    first,shift=(5,4) if reverse else (18,21)
    trace=json.loads((OUT/filename).read_text())
    K,d=trace["K"],trace["jet"]
    h=factorial(K)
    poly=interior_square()
    def labels(key):
        m,r,u,v,_,y,z,e=key
        b,g=(m,u,y),(r,v,z)
        return (g,b,e) if reverse else (b,g,e)
    beta=sorted({labels(k)[0] for k in poly})
    gap=sorted({labels(k)[1] for k in poly})
    ids={g:i for i,g in enumerate(gap)}
    stride=d+1+max(k[-1] for k in poly)
    points=defaultdict(dict)
    for key,c in poly.items():
        b,g,e=labels(key)
        x=c*5184
        assert x.denominator==1
        points[b][ids[g]*stride+e]=int(x)
    jets={b:axis(b,shift,K,d) for b in beta}
    bound=max(sum(max(abs(int(c)) for c in jets[b][k].coeffs() or [0])
                  *sum(map(abs,points[b].values()))*(d+1) for b in beta)
              for k in range(first,K+1))
    bits=(bound.bit_length()+8)//8*8
    out=["import SharedAxis","import PackedLiteral",f"namespace {namespace}",
         "set_option maxRecDepth 20000","set_option maxHeartbeats 0"]
    definitions=[]
    for i,(m,u,y) in enumerate(beta):
        values=points[m,u,y]
        name=declared(f"weight{i}",values,bits,out)
        definitions.append(f"⟨{3*shift+m},{u},{y},{name}⟩")
    out.append(f"noncomputable def table : List BetaEntry := [{', '.join(definitions)}]")
    out.append(f"def digitBits : Nat := {bits}")
    out.append(f"def jet : Nat := {d}")
    out.append(f"def stride : Nat := {stride}")
    out.append(f"def qLabels : Nat := {len(gap)}")
    (OUT/f"{prefix}Data.lean").write_text("\n".join(out)+f"\nend {namespace}\n")
    values={n:{tuple(g):{int(i):c for i,c in ps.items()} for g,ps in trace["factors"][n]}
            for n in ("positive","negative")}
    old_stride=2*d+1
    for w in range(2):
        target=[f"import {prefix}Data",f"namespace {namespace}",
                "set_option maxRecDepth 20000","set_option maxHeartbeats 0"]
        for k in range(first+w*5,first+5+w*5):
            if k>K:
                break
            inp={}
            for g,i in ids.items():
                for j in range(d+1):
                    p=values["positive"].get(g,{}).get(k*old_stride+j,0)
                    q=values["negative"].get(g,{}).get(k*old_stride+j,0)
                    n,rem=divmod(p-h**3*q,h**5)
                    assert not rem
                    if n:
                        inp[i*stride+j]=n
            result=declared(f"result{k}",inp,bits,target)
            target.append(f"theorem check{k} : (selectedLowJets (sharedBetaContract digitBits jet "
                          f"{k} {h//factorial(k)} table) digitBits stride jet qLabels "
                          f"== {result}) = true := by decide +kernel")
        (OUT/f"{prefix}Part{w}.lean").write_text("\n".join(target)+f"\nend {namespace}\n")
    print("shared beta",len(beta),"x",len(gap),"symbolic labels; packed bits",bits,flush=True)


if __name__=="__main__":
    main()
