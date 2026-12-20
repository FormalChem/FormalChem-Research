"""Fix one beta index while sharing the q-axis words throughout a factor tile."""
from functools import lru_cache
import argparse
import re
from emit_tile_stages import SRC,write_module
from tile_source_layout import tile_geometry
from make_fast_cache_axes import word
from generate_series import axis


@lru_cache(maxsize=None)
def geometry(tile,n):
    K,L,d,w,stride,_=tile_geometry(tile,n)
    src=SRC/("BoxInputPData.lean" if n=="P" else "BoxInput"+n+".lean")
    atoms=[tuple(map(int,s.split(", "))) for s in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩",src.read_text())]
    bs,qs=[sorted({(t[i],t[i+2],t[i+4]) for t in atoms}) for i in range(2)]
    beta=[[tuple(map(int,row.coeffs())) for row in axis(key,0,K,d)] for key in bs]
    return K,L,d,w,stride,beta,qs


def emit(tile,n,ks):
    K,L,d,w,stride,bs,qs=geometry(tile,n)
    t=tile.replace("BoxMargins","BoxTile"); S="BoxLeading18"+n+"Source"
    prefix=t+"Local"+n;ax=t+"Axis"+n;qq=prefix+"Q";layout=t+"Source"+n+"LayoutData";c=t+"Source"+n+"Config"
    qword=qq+"Words";qmass=qq+"Masses";bound=prefix+"Bounds"
    parts=[ax+"QPart"+str(i) for i in range(len(qs))]
    write_module(qq+"Values",[ax+f"Q{i}WordData" for i in range(len(qs))],[
          f"def {qword} : Array Int := #["+ ",".join(ax+f"Q{i}Val0" for i in range(len(qs)))+"]",
          f"def {qmass} : Array Int := #["+ ",".join(ax+f"Q{i}M[0]?.getD 0" for i in range(len(qs)))+"]"])
    body=["set_option maxRecDepth 40000","set_option maxHeartbeats 0",
          f"theorem {bound} : ∀ a ∈ {S}.terms, a.beta<{len(bs)} ∧ a.q<{len(qs)} := by decide +kernel",
          f"theorem {qq}_at (i : Fin {len(qs)}) : ({S}.q i.val).qJet {L} {d} {stride} ((1 <<< {w}:Nat):Int)={qword}[i.val]?.getD 0 ∧",
          f"    ({S}.q i.val).qMass {L} {d}={qmass}[i.val]?.getD 0 := by",
          "  obtain ⟨i,hi⟩ := i","  interval_cases i",*(f"  · exact {ax}Q{i}Check" for i in range(len(qs)))]
    write_module(qq,[S,qq+"Values",*parts,"Mathlib.Tactic.IntervalCases"],body)
    for k in ks:
        name=prefix+"Row"+str(k);B=name+"Words";M=name+"Masses";z=f"((1 <<< {w}:Nat):Int)"
        data=[p[k] for p in bs];N=len(data)
        def W(j):
            return f"boxFastAxisWitness ({S}.beta ({j})) {K} {k} {d} {z} ({B}[{j}]?.getD 0) ({M}[{j}]?.getD 0)"
        body=["set_option maxRecDepth 40000","set_option maxHeartbeats 0",
              f"def {B} : Array Int := #[\n  "+",\n  ".join(word(w,enumerate(row)) for row in data)+"]",
              f"def {M} : Array Int := #["+ ",".join(hex(sum(map(abs,row))) for row in data)+"]"]
        for i in range(0,N,6):
            body += [f"private theorem grp{i} : ∀ j : Fin {min(6,N-i)}, {W(f'{i}+j.val')} := by decide +kernel"]
        body += [f"theorem {name}_bound (i : Fin {N}) : {W('i.val')} := by","  have hi:=i.isLt"]
        for i in range(0,N,6):
            end=min(i+6,N);pad="  "
            if end<N:
                pad="  · ";body.append(f"  by_cases hh{i} : i.val<{end}")
            body += [pad+f"have E : {i}+(i.val-{i})=i.val := by omega",
                     pad.replace("· ","  ")+f"simpa only [E] using grp{i} (⟨i.val-{i},by omega⟩ : Fin {end-i})"]
        extra=[]
        if n=="P" and K<=40:
            from make_row_weights import declarations
            body+=declarations(n,S,name,B,w,bs,len(qs),k)
            extra=["BoxWeightDot"]
        write_module(name+"Data",[S,"BoxFastCacheData","BoxRowLiteral",*extra],body)
        body=[f"def {name} : BoxRowAxes {S} {c} {k} where",f"  betaWords := {B}",f"  betaMasses := {M}",
              f"  qWords := {qword}",f"  qMasses := {qmass}",
              "  linkedBeta a ha := by",
              f"    exact box_fast_axis_checked _ _ _ _ _ _ _ ({S}.rates a ha).1 (by decide +kernel) (by decide +kernel) ({name}_bound ⟨a.beta,({bound} a ha).1⟩)",
              f"  linkedQ a ha := {qq}_at ⟨a.q,({bound} a ha).2⟩"]
        write_module(name,[name+"Data",layout,qq,"BoxFastCacheAxis","BoxRowAtData"],body)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tile');p.add_argument('factor');p.add_argument('rows',nargs='+',type=int)
    a=p.parse_args();emit(a.tile,a.factor,a.rows)
