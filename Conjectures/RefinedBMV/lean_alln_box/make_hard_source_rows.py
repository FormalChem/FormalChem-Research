"""Generate independent source-row certificates for the degree-48 hard tile."""
from pathlib import Path
import argparse
import re

SRC = Path(__file__).resolve().parent


def emit(n,k):
    layout = "boxHard"+n+"Layout"
    table = "boxInput"+n
    cache = "BoxHardIndex"+n+"Cache"
    mod = f"BoxHard{n}Signed{k}"
    lines = [f"import BoxHard{n}Layout",f"import BoxHardIndex{n}","","namespace RefinedBMV.AllNCubic.Interior","",
             "set_option maxHeartbeats 0","set_option maxRecDepth 40000","",
             f"theorem {mod}_checked : {layout}.groupMass {table} {k} < {layout}.sourceBase/2 ∧",
             f"    {layout}.makeRow {table} {k} = boxHard{n}Rows[{k}]?.getD 0 := by",
             f"  rw [box_cache_layout_mass {layout} {table} {cache} (⟨{k}, by decide +kernel⟩ : Fin 19)]",
             "  unfold BoxSeedLayout.makeRow",
             f"  rw [box_cache_layout_packed {layout} {table} {cache} (⟨{k}, by decide +kernel⟩ : Fin 19)]",
             "  decide +kernel","","end RefinedBMV.AllNCubic.Interior",""]
    (SRC/(mod+".lean")).write_text("\n".join(lines))
    mod=f"BoxHard{n}JetErrors{k}"
    lines=[f"import BoxHard{n}Layout",f"import BoxHardIndex{n}","import BoxNormRows","import BoxMajorRows",
           *(f"import BoxHard{x}{n}" for x in ("LowerNorm","UpperNorm","MajorJet")),
           "","namespace RefinedBMV.AllNCubic.Interior","","set_option maxHeartbeats 0","set_option maxRecDepth 40000","",
           f"private def c : BoxSeedLayout := {{{layout} with jetWidth := 1000}}",
           f"theorem {mod}_norms : {layout}.normRow {table} {k} 952 (fun _ _ => 0) = BoxHardLowerNorm{n}Rows[{k}]?.getD 0 ∧",
           f"    {layout}.normRow {table} {k} 952 (fun _ _ => 1) = BoxHardUpperNorm{n}Rows[{k}]?.getD 0 := by",
           "  unfold BoxSeedLayout.normRow",
           f"  rw [box_cache_layout_packed {layout} {table} {cache} (⟨{k}, by decide +kernel⟩ : Fin 19)]",
           "  decide +kernel","",
           f"theorem {mod}_major : c.makeMajorRow {table} {k} = BoxHardMajorJet{n}Rows[{k}]?.getD 0 := by",
           "  unfold BoxSeedLayout.makeMajorRow",
           f"  rw [box_cache_layout_packed c ({table}.map BoxAtom.majorSigned) {cache}.major (⟨{k}, by decide +kernel⟩ : Fin 19)]",
           "  decide +kernel","","end RefinedBMV.AllNCubic.Interior",""]
    (SRC/(mod+".lean")).write_text("\n".join(lines))


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("factor",choices=list("GHP"))
    p.add_argument("rows",nargs="+",type=int)
    args=p.parse_args()
    if not all(0<=k<=18 for k in args.rows):p.error("beta row outside hard tile")
    for k in args.rows:emit(args.factor,k)
