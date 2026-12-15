"""Bundle verified axis words with their label and verify direct indices into both tables."""
from pathlib import Path
import argparse
import re

SRC = Path(__file__).resolve().parent


def emit(name, hard=False, tile=None):
    stage = "Hard" if hard else "First"
    ax = f"Box{stage}Axis{name}"
    out = f"Box{stage}Index{name}"
    source = "BoxInput"+("PData" if name=="P" else name)
    terms = [tuple(map(int, raw.split(", "))) for raw in re.findall(
        r"⟨(-?\d+(?:, -?\d+){7})⟩", (SRC/(source+".lean")).read_text())]
    kb,lb,d = (18,98,48) if hard else (18,13,18)
    width = {"G":640,"H":608,"P":648,"Q":584}[name] if hard else 456
    stride = 2*d+max(t[-2] for t in terms)+1 if hard else 130
    if tile:
        from tile_source_layout import tile_geometry
        kb,lb,d,width,stride,_=tile_geometry(tile,name)
        root=tile.replace("BoxMargins","BoxTile")
        ax=root+"Axis"+name
        out=root+"Index"+name
    dims = [sorted({(t[j],t[j+2],t[j+4]) for t in terms}) for j in (0,1)]
    imports = [p.stem for axis in ("Beta","Q") for p in sorted(SRC.glob(f"{ax}{axis}Part*.lean"))]
    fast = bool(tile and (SRC/(ax+"Beta0Checks0.lean")).exists())
    if fast:imports.append("BoxFastCacheAxis")
    if not imports:
        raise ValueError("generate the two axis tables before constructing their index")
    lines = [*(f"import {m}" for m in [*imports,source,"BoxIndexedFactors"]),
             "","namespace RefinedBMV.AllNCubic.Interior","",
             "set_option maxRecDepth 40000","set_option maxHeartbeats 0",""]
    for dim, labels in enumerate(dims):
        axis = "Beta" if dim==0 else "Q"
        typ = f"BoxBetaCache {kb} {d}" if dim==0 else f"BoxQCache {lb} {d} {stride}"
        typ += f" ((1 <<< {width} : Nat):Int)"
        nodes = []
        for i,_ in enumerate(labels):
            n=f"{ax}{axis}{i}"
            decl=f"{out}{axis}{i}"
            nodes.append(decl)
            vals=f"{n}V, {n}M" if dim==0 else f"{n}Val0, {n}M[0]?.getD 0"
            proof = n+"Check"
            if fast and not dim:
                proof = f"fun i => box_fast_axis_checked _ _ _ _ _ _ _ (by decide +kernel) (Nat.le_of_lt_succ i.isLt) (by decide +kernel) ({proof} i)"
            lines += [f"private def {decl} : {typ} := ⟨{n}Label, {vals}, {proof}⟩"]
        lines += [f"private def {out}{axis}Table : Array ({typ}) := #["+ ", ".join(nodes)+"]",
                  f"private def {out}{axis}At (i : ℕ) := {out}{axis}Table[i]?.getD {nodes[0]}",""]
    B,Q = ({t:i for i,t in enumerate(labels)} for labels in dims)
    refs=[f"⟨{B[t[0],t[2],t[4]]},{Q[t[1],t[3],t[5]]},{t[6]},{t[7]}⟩" for t in terms]
    lines += [f"private def {out}Indices : List BoxAxisIndex := [",
              *["  "+", ".join(refs[i:i+6])+("," if i+6<len(refs) else "]") for i in range(0,len(refs),6)],"",
              f"def {out}Cache : BoxSourceCache boxInput{name} {kb} {lb} {d} {stride} ((1 <<< {width} : Nat):Int) where",
              f"  indices := {out}Indices",f"  beta := {out}BetaAt",f"  q := {out}QAt",
              "  decodes := by decide +kernel","","end RefinedBMV.AllNCubic.Interior",""]
    target=SRC/(out+".lean");data="\n".join(lines)
    if not target.exists() or target.read_text()!=data:target.write_text(data)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("factor",choices=list("GHPQ"))
    p.add_argument("--hard",action="store_true")
    p.add_argument("--tile")
    a=p.parse_args()
    emit(a.factor,a.hard,a.tile)
