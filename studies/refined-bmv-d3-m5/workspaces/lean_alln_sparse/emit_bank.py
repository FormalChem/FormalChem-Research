"""Balanced lookup of the checked axis witnesses without materializing all rows."""
from generate_terms import HERE, NS
import json

def main():
    n=len(json.loads((HERE/".olean_sparse/rectangle_witnesses.json").read_text())["axes"])
    out=["import Phase4ARectAxes",f"namespace {NS}.Phase4ARatio","set_option maxRecDepth 10000",
         """private def fallback : Witness := ⟨392,20,⟨0,0,0⟩,⟨0,0,0⟩,false,2^96⟩
private theorem fallback_valid : fallback.valid = true := by decide +kernel

private structure CheckedBank where
  get : Nat → Witness
  valid : ∀ i, (get i).valid = true

private def leaf (rows : List Witness) (ok : rows.all Witness.valid = true) : CheckedBank :=
  ⟨fun i => rows[i%8]?.getD fallback, fun i => by
    cases h : rows[i%8]? with
    | none => simpa [h] using fallback_valid
    | some w => simpa [h] using List.all_eq_true.mp ok w (List.mem_of_getElem? h)⟩

private def branch (split : Nat) (a b : CheckedBank) : CheckedBank :=
  ⟨fun i => if i < split then a.get i else b.get i, fun i => by
    by_cases h : i < split
    · simpa [h] using a.valid i
    · simpa [h] using b.valid i⟩"""]
    def emit(lo,hi):
        if hi-lo==1: return f"(leaf rectAxes{8*lo} rectAxes{8*lo}_ok)"
        mid=(lo+hi)//2
        left=emit(lo,mid); right=emit(mid,hi)
        name=f"bucket{lo}To{hi}"
        out.append(f"private def {name} := branch {8*mid} {left} {right}")
        return name
    root=emit(0,(n+7)//8)
    out.extend([f"def rectWitness := {root}.get",
                f"theorem rectWitness_valid (i : Nat) : (rectWitness i).valid = true := {root}.valid i",
                f"end {NS}.Phase4ARatio"])
    (HERE/"Phase4ABank.lean").write_text("\n".join(out)+"\n")

if __name__=='__main__': main()
