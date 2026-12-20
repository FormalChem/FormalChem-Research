"""Complete epsilon-polynomial F1 proof data for every canonical point at beta order 18."""
import json
import re
from pathlib import Path
from exact_row import exact_row
from generate_dyadic_box import project
SRC=Path(__file__).resolve().parent
CAP=98
FIRST={"G":7,"H":4,"P":9,"Q":0}


def module(name,imports,body):
    out="\n".join([*("import "+n for n in imports),"","namespace RefinedBMV.AllNCubic.Interior","",
                   "set_option maxRecDepth 40000","set_option maxHeartbeats 0","",*body,
                   "","end RefinedBMV.AllNCubic.Interior",""])
    p=SRC/(name+".lean")
    if not p.exists() or p.read_text()!=out:p.write_text(out)


def expr_array(xs):
    return "#["+ ", ".join(xs)+"]"


def source(n):
    file="BoxInput"+("PData" if n=="P" else n)
    terms=[tuple(map(int,s.split(", "))) for s in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",(SRC/(file+".lean")).read_text())]
    b,q=[sorted({(t[j],t[j+2],t[j+4]) for t in terms}) for j in (0,1)]
    ids=[{t:i for i,t in enumerate(ar)} for ar in (b,q)]
    refs=[f"⟨{ids[0][a,u,h]},{ids[1][c,v,j]},{eps},{w}⟩" for a,c,u,v,h,j,eps,w in terms]
    name="BoxLeading18"+n
    body=[f"private def beta : Array BoxQLabel := "+expr_array([f"⟨{a},{b},{c}⟩" for a,b,c in b]),
          f"private def q : Array BoxQLabel := "+expr_array([f"⟨{a},{b},{c}⟩" for a,b,c in q]),
          "private def terms : List BoxAxisIndex := ["]
    body += ["  "+", ".join(refs[i:i+8])+("," if i+8<len(refs) else "]") for i in range(0,len(refs),8)]
    body += [f"def {name}Source : BoxIndexedSource boxInput{n} where","  terms := terms",
             "  beta i := beta[i]?.getD default","  q i := q[i]?.getD default",
             "  decodes := by decide +kernel","  rates := by decide +kernel"]
    module(name+"Source",[file,"BoxFastSourceData"],body)
    return name


def emit_factors(width,stride,rows,masses,cs):
    assert (width,stride)==(1896,138)
    for n in FIRST:
        name=source(n);k=FIRST[n]
        entries=project(rows[n][k],width,list(range(stride*(CAP+1))))
        cells=",".join(f"{j}:{v}" for j,v in entries.items())
        body=[f'def {name}Word : Int := boxRowLiteral {width} "{cells}"',
              f'def {name}Mass : Int := {hex(masses[n])}',
              f'theorem {name}_mass : {name}Source.wholeTotal 18 98 18 = {name}Mass := by decide +kernel',
              f'theorem {name}_leading : {name}Source.wholeRow ((1 <<< {width}:Nat):Int) 18 98 {stride} {k} = {name}Word := by decide +kernel']
        extra=[]
        if n in ("G","P"):
            extra=[name+"Lookup"]
            body[-1]=body[-1].replace(":= by decide +kernel",f":= by\n  rw [box_whole_cached {name}Lookup (⟨{k}, by decide +kernel⟩ : Fin 19)]\n  decide +kernel")
        from emit_tile_stages import write_module
        write_module(name+"Data",["BoxRowLiteral"],body[:2])
        module(name+"Word",[name+"Data",*extra,name+"Source","BoxRowLiteral"],body[2:])
        if k:
            body=[f'theorem {name}_zero_{i} : {name}Source.wholeRow ((1 <<< {width}:Nat):Int) 18 98 {stride} {i} = 0 := by decide +kernel'
                  for i in range(k)]
            if n=="G":
                body=[t.replace(":= by decide +kernel",f":= by\n  rw [box_whole_cached {name}Lookup (⟨{j}, by decide +kernel⟩ : Fin 19)]\n  decide +kernel") for j,t in enumerate(body)]
            module(name+"Zero",[*(extra if n=="G" else []),name+"Source"],body)


def main():
    cert=json.loads((SRC.parent/'phase4a_design/certificate_tight_strips.json').read_text())
    ls=cert["box_rows"]["18"]; collected={}
    def take(k,l,width,stride,cs,ok):
        assert ok;collected[l]=cs
    exact_row(18,98,emit_factors,True,(ls,take))
    words=[f"BoxLeading18{n}Data" for n in FIRST]
    module("BoxLeading18Word",words,["def boxLeading18Word : Int := BoxLeading18GWord^2*BoxLeading18HWord - BoxLeading18PWord^2*BoxLeading18QWord"])
    for start in range(0,len(ls),4):
        group=ls[start:start+4];body=[]
        for l in group:
            n=f"boxLeading18Jet{l}"
            cs=collected[l];scaled=[v*22**(137-i) for i,v in enumerate(cs)]
            body += [f"def {n} : BoxIntegerJet := ⟨"+expr_array(list(map(hex,scaled)))+",0⟩",
                     f"private def block{l} : Int := boxUnsignedBlock 1896 "+expr_array(list(map(hex,cs))),
                     f"theorem {n}_block : boxLaneBlock 1896 13662 {138*l} 138 boxLeading18Word = block{l} := by decide +kernel",
                     f"theorem {n}_digits : ∀ j : Fin 138, {n}.atDegree j.val = boxBlockDigit 1896 j.val block{l} * 22^(137-j.val) := by decide +kernel",
                     f"theorem {n}_sign : {n}.signCheck 137 = true ∧ {n}.err = 0 := by decide +kernel",""]
        module("BoxLeading18Jets"+str(start//4),["BoxLeading18Word","BoxJetCheck","BoxBlockData"],body)

    from make_leading_axis_words import emit as emit_axis_words
    from make_leading_p_dot import prepare as emit_grouped_p
    for factor in ("G","P"):
        emit_axis_words(factor)
    emit_grouped_p()


if __name__=="__main__":main()
