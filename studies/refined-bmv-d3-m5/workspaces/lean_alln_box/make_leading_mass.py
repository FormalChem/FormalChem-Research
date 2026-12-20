"""Cache each absolute axis sum once for the exact leading-row carry bound."""
from emit_tile_stages import SRC,write_module
from math import factorial,comb
import re


def emit():
    t="BoxLeading18P";S=t+"Source"
    atoms=[tuple(map(int,z.split(", "))) for z in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",(SRC/"BoxInputPData.lean").read_text())]
    names=[]
    for dim,cap,stem in ((0,18,"Beta"),(1,98,"Q")):
        labels=sorted({(a[dim],a[dim+2],a[dim+4]) for a in atoms})
        def total(lbl):
            r,u,d=lbl
            return sum(factorial(cap)//factorial(k)*sum((-1)**(d-i)*comb(d,i)*(r+3*(u+i))**k for i in range(d+1)) for k in range(cap+1))
        name=t+"Mass"+stem;names.append((name,len(labels)))
        expr=f"(∑ k ∈ range 19, ({S}.beta I).whole 18 k (-1))" if not dim else f"({S}.q I).wholeNorm 98"
        values=[total(l) for l in labels]
        body=["open Finset","set_option maxRecDepth 40000","set_option maxHeartbeats 0",f"def {name} : Array Int := #["+ ",".join(map(hex,values))+"]"]
        for idx in range(0,len(labels),4):
            body += [f"private theorem b{idx} : ∀ j : Fin {min(4,len(labels)-idx)}, "+expr.replace(" I",f" ({idx}+j.val)")+f"={name}[{idx}+j.val]?.getD 0 := by decide +kernel"]
        body += [f"theorem {name}_at (i : Fin {len(labels)}) : "+expr.replace(" I"," i.val")+f"={name}[i.val]?.getD 0 := by","  have hi:=i.isLt"]
        for idx in range(0,len(labels),4):
            stop=min(idx+4,len(labels));pre="  "
            if stop<len(labels):
                body.append(f"  by_cases h{idx} : i.val<{stop}");pre="  · "
            body += [pre+f"have E : {idx}+(i.val-{idx})=i.val := by omega",
                     pre.replace("· ","  ")+f"simpa only [E] using b{idx} (⟨i.val-{idx},by omega⟩ : Fin {stop-idx})"]
        write_module(name,[S],body)
    (bn,nb),(qn,nq)=names
    write_module(t+"Total",["BoxWholeMassCache",bn,qn,t+"Data"],["set_option maxRecDepth 40000","set_option maxHeartbeats 0",
         f"theorem {t}_mass : {S}.wholeTotal 18 98 18 = {t}Mass := by",
         f"  rw [box_whole_mass_cached {S} 18 98 18 {nb} {nq} {bn} {qn} (by decide +kernel) {bn}_at {qn}_at]",
         "  decide +kernel"])


if __name__=='__main__':emit()
