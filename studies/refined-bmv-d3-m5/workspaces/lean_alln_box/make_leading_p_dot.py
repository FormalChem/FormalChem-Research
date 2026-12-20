"""Check the leading P row by grouping its twelve q-axis labels separately."""
from collections import defaultdict
from pathlib import Path
import re
from merged_enclosure import factors
from generate_series import axis
from emit_tile_stages import SRC,write_module


def prepare():
    t="BoxLeading18P";S=t+"Source";D=t+"Data"
    atoms=[tuple(map(int,z.split(", "))) for z in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",(SRC/"BoxInputPData.lean").read_text())]
    width=1896;B=1<<width;b="((1 <<< 1896:Nat):Int)"
    bs={l:sum(int(v)*B**j for j,v in enumerate(axis(l,0,18,18)[9].coeffs())) for l in {(r,u,d) for r,_,u,_,d,_,_,_ in atoms}}
    xs=defaultdict(int)
    for r,c,u,v,d,h,e,w in atoms:xs[c,v,h]+=w*B**e*bs[r,u,d]
    values=[xs[l] for l in sorted(xs)];weights=t+"Weights";qwords=t+"QWords"
    body=["open Finset","set_option maxRecDepth 40000","set_option maxHeartbeats 0",
          f"def {weights} : Array Int := #["+ ",".join(map(hex,values))+"]",
          f"theorem {t}_weight_support : ({S}.terms.map BoxAxisIndex.q).toFinset=range {len(xs)} := by decide +kernel"]
    for j in range(len(xs)):
        body+=[f"private theorem weight{j} : {S}.betaWeight {b} 18 9 {j}={weights}[{j}]?.getD 0 := by decide +kernel"]
    body += [f"theorem {t}_weights (j : Fin {len(xs)}) : {S}.betaWeight {b} 18 9 j.val={weights}[j.val]?.getD 0 := by",
             "  obtain ⟨j,hj⟩ := j","  interval_cases j",*(f"  · exact weight{j}" for j in range(len(xs)))]
    write_module(t+"Weights",["BoxWholeDot",S,"Mathlib.Tactic.IntervalCases"],body)
    imports=[];names=[];qproof=[]
    for j,value in enumerate(values):
        lab=t+"AxisQ"+str(j)
        if value:
            imports += [lab+"Values"];names.append(lab+"Word")
            qproof += [f"  · right; exact box_whole_q_assembled {lab}Label 98 138 1896 {lab}Vals {lab}Word {lab}_at {lab}_join"]
        else:names.append("0");qproof+=["  · left; rfl"]
    write_module(t+"QWordValues",imports,[f"def {qwords} : Array Int := #["+ ", ".join(names)+"]"])
    write_module(t+"QLinks",[t+"Weights",t+"QWordValues","BoxAxisWordSum"],[
        "set_option maxRecDepth 40000","set_option maxHeartbeats 0",
        f"theorem {t}_q_links (j : Fin 12) : {weights}[j.val]?.getD 0=0 ∨ ({S}.q j.val).wholeQ 98 138 {b}={qwords}[j.val]?.getD 0 := by",
        "  obtain ⟨j,hj⟩ := j","  interval_cases j",*qproof])
    write_module(t+"Accumulate",[t+"QWordValues",t+"Weights",D],["open Finset","set_option maxRecDepth 40000",
        f"theorem {t}_sum : (∑ j ∈ range 12, {weights}[j]?.getD 0*{qwords}[j]?.getD 0)={t}Word := by decide +kernel"])
    from make_leading_mass import emit as emit_mass
    emit_mass()
    write_module(t+"Word",[t+"Total",t+"Accumulate",t+"QLinks"],[
        f"theorem {t}_leading : {S}.wholeRow {b} 18 98 138 9 = {t}Word :=",
        f"  (box_whole_by_group {S} {b} 18 98 138 9 12 {weights} {qwords} {t}_weight_support {t}_weights {t}_q_links).trans {t}_sum"])


if __name__=='__main__':prepare()
