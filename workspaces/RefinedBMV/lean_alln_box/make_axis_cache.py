"""Emit shared, kernel-checkable one-axis diagonals for a merged factor tile."""
from collections import defaultdict
from pathlib import Path
import argparse
import re
from merged_enclosure import factors
from generate_series import axis

SRC = Path(__file__).resolve().parent


def emit(n, hard=False, tile=None):
    source = SRC / ("BoxInputPData.lean" if n == "P" else f"BoxInput{n}.lean")
    terms = [tuple(map(int, t.split(", "))) for t in re.findall(r"⟨(-?\d+(?:, -?\d+){7})⟩", source.read_text())]
    kb, lb, degree = (18, 98, 48) if hard else (18, 13, 18)
    width = {"G": 640, "H": 608, "P": 648, "Q": 584}[n] if hard else 456
    stride = 2*degree+max(t[-2] for t in terms)+1 if hard else 130
    prefix = f"Box{'Hard' if hard else 'First'}Axis{n}"
    if tile:
        from tile_source_layout import tile_geometry
        kb,lb,degree,width,stride,_=tile_geometry(tile,n)
        prefix=tile.replace("BoxMargins","BoxTile")+"Axis"+n
    columns = {}
    def fixture(bits, data):
        ss = ",".join(f"{i}:{v}" for i, v in sorted(data.items()) if v)
        return f'boxRowLiteral {bits} "{ss}"'

    allmods = []
    for dim in (0, 1):
        labels = sorted({(t[dim],t[dim+2],t[dim+4]) for t in terms})
        axis_name = "Beta" if dim == 0 else "Q"
        defs = []
        for idx, label in enumerate(labels):
            cap = lb if dim else kb
            polynomials = [list(map(int,p.coeffs())) for p in axis(label,0,cap,degree)]
            pack = [{j:v for j,v in enumerate(p) if v} for p in polynomials]
            mass = [sum(map(abs,p)) for p in polynomials]
            if dim:
                pack = [{stride*l+j:v for l,p in enumerate(pack) for j,v in p.items()}]
                mass = [sum(mass)]
            name = f"{prefix}{axis_name}{idx}"
            defs.append(name)
            lines = ["import BoxAxisCache","import BoxRowLiteral","","namespace RefinedBMV.AllNCubic.Interior","",
                     "set_option maxRecDepth 30000","set_option maxHeartbeats 0",
                     f"def {name}Label : BoxQLabel := ⟨{label[0]}, {label[1]}, {label[2]}⟩", ""]
            for k,p in enumerate(pack):
                lines.append(f"def {name}Val{k} : Int := {fixture(width,p)}")
            lines.append(f"def {name}V : Array Int := #["+ ", ".join(f"{name}Val{k}" for k in range(len(pack)))+"]")
            lines.append(f"def {name}M : Array Int := #["+ ", ".join(hex(m) for m in mass)+"]")
            if dim:
                lines += [f"theorem {name}Check : {name}Label.qJet {lb} {degree} {stride} ((1 <<< {width} : Nat):Int) = {name}Val0 ∧",
                          f"    {name}Label.qMass {lb} {degree} = {hex(mass[0])} := by decide +kernel"]
            else:
                lines += [f"theorem {name}Check : ∀ i : Fin {kb+1},",
                          f"    {name}Label.jet {kb} i.val {degree} ((1 <<< {width} : Nat):Int) = {name}V[i.val]?.getD 0 ∧",
                          f"    {name}Label.mass {kb} i.val {degree} = {name}M[i.val]?.getD 0 := by decide +kernel"]
            # Group several labels in each module while preserving individual certificates.
            columns[name] = lines
        for first in range(0,len(defs),6):
            mod = f"{prefix}{axis_name}Part{first//6}"
            lines = list(columns[defs[first]][:7])
            for labelname in defs[first:first+6]:
                lines += columns[labelname][7:]+[""]
            (SRC/(mod+".lean")).write_text("\n".join(lines+["end RefinedBMV.AllNCubic.Interior",""]))
            allmods.append(mod)
    if tile:
        print(" ".join(allmods),flush=True)
        return
    mod = prefix+"Data"
    lines=[*(f"import {m}" for m in allmods),f"import {source.stem}","","namespace RefinedBMV.AllNCubic.Interior","",
           "set_option maxRecDepth 40000","set_option maxHeartbeats 0",""]
    for dim in (0,1):
        labels=sorted({(t[dim],t[dim+2],t[dim+4]) for t in terms})
        key="qLabel" if dim else "bLabel"
        ax="Q" if dim else "Beta"
        names=[f"{prefix}{ax}{i}" for i,_ in enumerate(labels)]
        Name=prefix+ax
        lines += [f"def {Name}Labels : List BoxQLabel := ["+", ".join(x+"Label" for x in names)+"]",
                  f"theorem {Name}LabelsCover : ∀ a ∈ boxInput{n}, a.{key} ∈ {Name}Labels := by decide +kernel"]
        for field in ("V","M"):
            xs=[x+field for x in names]
            lines += [f"def {Name}{field} (a : BoxQLabel) : Array Int :="]
            for i,x in enumerate(xs[:-1]):
                lines.append("  "+f"if a = {names[i]}Label then {x} else")
            lines += ["  "+xs[-1],""]
        if dim:
            lhs=f"{Name}V a |>.getD 0 0"
            goal=f"({Name}V a)[0]?.getD 0 = a.qJet {lb} {degree} {stride} ((1 <<< {width} : Nat):Int) ∧ ({Name}M a)[0]?.getD 0 = a.qMass {lb} {degree}"
            args=""
        else:
            goal=f"({Name}V a)[k.val]?.getD 0 = a.jet {kb} k.val {degree} ((1 <<< {width} : Nat):Int) ∧ ({Name}M a)[k.val]?.getD 0 = a.mass {kb} k.val {degree}"
            args=f"(k : Fin {kb+1})"
        lines += [f"theorem {Name}Lookup {args} : ∀ a ∈ {Name}Labels, {goal} := by",
                  f"  simp only [{Name}Labels,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]"]
        for i,x in enumerate(names):
            if i+1<len(names): lines.append("  constructor")
            prefixline="  · " if i+1<len(names) else "  "
            chk=x+"Check"+("" if dim else " k")
            lines += [prefixline+f"exact ⟨({chk}).1.symm,({chk}).2.symm⟩"]
        lines += [""]
    lines += ["end RefinedBMV.AllNCubic.Interior",""]
    (SRC/(mod+".lean")).write_text("\n".join(lines))
    allmods.append(mod)
    print(" ".join(allmods),flush=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("factor",choices=list("GHPQ"))
    p.add_argument("--hard",action="store_true")
    p.add_argument("--tile")
    a=p.parse_args()
    emit(a.factor,a.hard,a.tile)
