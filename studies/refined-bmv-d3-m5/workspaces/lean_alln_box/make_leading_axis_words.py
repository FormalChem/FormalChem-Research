"""Certify the complete q-axis values in bounded groups before forming a sparse beta row."""
import argparse
import re
from pathlib import Path
from make_leading_eighteen import module,SRC
from merged_enclosure import factors
from generate_series import axis


def emit(f):
    source=SRC/("BoxInputPData.lean" if f=="P" else "BoxInput"+f+".lean")
    atoms=[tuple(map(int,t.split(", "))) for t in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",source.read_text())]
    prefix="BoxLeading18"+f+"Axis"
    dims=[sorted({(t[j],t[j+2],t[j+4]) for t in atoms}) for j in (0,1)]
    def payload(cs):
        ss=",".join(f"{j}:{v}" for j,v in enumerate(cs) if v)
        return f'boxRowLiteral 1896 "{ss}"'
    bi=[];qi=[];bmodules=[];qmodules=[]
    block=[]
    for i,key in enumerate(dims[0]):
        tag=prefix+"B"+str(i);bi.append(tag)
        vals=[list(map(int,row.coeffs())) for row in axis(key,0,18,18)]
        block += [f"private def {tag}Label : BoxQLabel := ⟨{key[0]},{key[1]},{key[2]}⟩",
                  f"private def {tag}Vals : Array Int := #["+ ",\n  ".join(map(payload,vals))+"]",
                  f"def {tag} : BoxWholeBetaWord 18 ((1 <<< 1896:Nat):Int) where",
                  f"  label := {tag}Label",f"  values := {tag}Vals","  correct := by decide +kernel",""]
        if (i+1)%5==0 or i+1==len(dims[0]):
            n=prefix+"BetaPart"+str(len(bmodules));module(n,["BoxAxisWordCache","BoxRowLiteral"],block);bmodules.append(n);block=[]
    for i,key in enumerate(dims[1]):
        tag=prefix+"Q"+str(i); qi.append(tag)
        vals=[list(map(int,row.coeffs())) for row in axis(key,0,98,98)]
        block=[f"def {tag}Label : BoxQLabel := ⟨{key[0]},{key[1]},{key[2]}⟩",
               f"def {tag}Vals : Array Int := #["+ ",\n  ".join(map(payload,vals))+"]"]
        for k in range(0,99,6):
            block += [f"private theorem q{k} : ∀ j : Fin {min(6,99-k)},",
                      f"    {tag}Label.whole 98 ({k}+j.val) ((1 <<< 1896:Nat):Int) = {tag}Vals[{k}+j.val]?.getD 0 := by decide +kernel"]
        block += [f"theorem {tag}_at (i : Fin 99) : {tag}Label.whole 98 i.val ((1 <<< 1896:Nat):Int) = {tag}Vals[i.val]?.getD 0 := by",
                  "  have hi := i.isLt"]
        for k in range(0,99,6):
            stop=min(k+6,99)
            if stop<99:
                block += [f"  by_cases h{k} : i.val<{stop}"]
                pre="  · "
            else:pre="  "
            block += [pre+f"have eqn : {k}+(i.val-{k})=i.val := by omega",
                      pre.replace("· ","  ")+f"simpa only [eqn] using q{k} (⟨i.val-{k},by omega⟩ : Fin {stop-k})"]
        cells=",".join(f"{138*l+j}:{v}" for l,row in enumerate(vals) for j,v in enumerate(row) if v)
        block += [f'def {tag}Word : Int := boxRowLiteral 1896 "{cells}"',
                  f"theorem {tag}_join : boxShiftHorner (1896*138) 99 (fun i => {tag}Vals[i]?.getD 0)={tag}Word := by decide +kernel"]
        module(tag+"Values",["BoxAxisWordCache","BoxRowLiteral"],block);qmodules.append(tag+"Values")
    n="BoxLeading18"+f+"Lookup"
    lines=[]
    for tag in qi:
        lines += [f"private def {tag} : BoxWholeQWord 98 138 ((1 <<< 1896:Nat):Int) :=",
                  f"  ⟨{tag}Label,{tag}Word,box_whole_q_assembled {tag}Label 98 138 1896 {tag}Vals {tag}Word {tag}_at {tag}_join⟩"]
    lines += [f"private def beta := #["+ ", ".join(bi)+"]",f"private def qs := #["+ ", ".join(qi)+"]",
              f"def {n} : BoxWholeRowLookup BoxLeading18{f}Source 18 98 138 ((1 <<< 1896:Nat):Int) where",
              f"  beta i := beta[i]?.getD {bi[0]}",f"  q i := qs[i]?.getD {qi[0]}","  labels := by decide +kernel"]
    module(n,["BoxLeading18"+f+"Source","BoxAxisWordSum",*bmodules,*qmodules],lines)
    return [*bmodules,*qmodules,n]


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("factor",choices=["G","P"]);a=p.parse_args()
    print(*emit(a.factor),flush=True)
