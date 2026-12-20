import re
from generate_terms import HERE,NS,append_parts

def main():
    ns=NS+".Phase4AKronecker"
    data=[]
    modules=[]
    claims=[]
    for p in sorted(HERE.glob("Phase4AWordsSliced*.lean")):
        if re.search(r"At[0-9]+$",p.stem):
            continue
        modules.append(p.stem)
        leaves=re.findall(r"^import (Phase4AWordsSliced\w+At\d+)$",p.read_text(),re.M)
        text="\n".join((HERE/(name+".lean")).read_text() for name in leaves)
        for r,m,s,n,mm,rr,c in re.findall(r'theorem wordShapeR(\d+)M(\d+) : Phase4ASpanRecord (\d+) (\d+) (\d+) (\d+) (\d+)',text):
            assert m==mm and r==rr
            data.append(tuple(map(int,(s,n,m,r,c))))
            claims += [f"private theorem verifiedR{r}M{m} : SpanInfo.Verified ⟨{s},{n},{m},{r},{c}⟩ := by",
                       f"  exact ⟨wordShapeR{r}M{m}, by decide +kernel,",
                       f"    (eq_of_beq _root_.Phase4A.matchR{r}M{m}).trans (eq_of_beq packedWordsR{r}M{m}).symm⟩"]
    spans=sorted(data)
    missing=["import SlicedFactors","namespace Phase4A","set_option maxRecDepth 10000","set_option maxHeartbeats 0",
        "def occupiedPhysicalKeys : List (Nat × Nat) := ["+",".join(f"({m},{r})" for _,_,m,r,_ in spans)+"]",
        "theorem absent_physical_slice : ∀ m : Fin 19, ∀ r : Fin 10, (m.val,r.val) ∉ occupiedPhysicalKeys →",
        "    sourceSlice z2a b3 pTiny gap4 m.val r.val = 0 := by decide +kernel","end Phase4A"]
    (HERE/"Phase4AMissingSlices.lean").write_text("\n".join(missing)+"\n")
    out=["import "+name for name in modules]+["import Phase4AApplySlices","import Phase4AMissingSlices","import Phase4AZeroChecked",
         f"namespace {ns}","open Phase4ASource","noncomputable section",
         "set_option maxRecDepth 10000","set_option maxHeartbeats 0"]+claims
    names=[]
    for i in range(0,len(spans),8):
        b=spans[i:i+8]
        name=f"physicalSpans{i}"
        names.append(name)
        pf="List.forall_mem_nil _"
        for s,n,m,r,c in reversed(b): pf=f"List.forall_mem_cons.mpr ⟨verifiedR{r}M{m},{pf}⟩"
        out += [f"private def {name} : List SpanInfo := ["+",".join("⟨"+",".join(map(str,x))+"⟩" for x in b)+"]",
                f"private theorem {name}_ok : ∀ x ∈ {name}, x.Verified := {pf}"]
    pf=names[-1]+"_ok"
    for name in reversed(names[:-1]): pf=f"List.forall_mem_append.mpr ⟨{name}_ok,{pf}⟩"
    out += ["private def physicalSpans := "+append_parts(names),
            "private theorem physicalSpans_ok : ∀ x ∈ physicalSpans, x.Verified := "+pf,
            """private theorem outside_keys : ∀ m : Fin 19, ∀ r : Fin 10,
    (m.val,r.val) ∉ physicalSpans.map SpanInfo.key →
    _root_.Phase4A.sourceSlice _root_.Phase4A.z2a _root_.Phase4A.b3 _root_.Phase4A.pTiny _root_.Phase4A.gap4 m.val r.val = 0 := by
  have keys : physicalSpans.map SpanInfo.key = _root_.Phase4A.occupiedPhysicalKeys := by decide +kernel
  simpa only [keys] using _root_.Phase4A.absent_physical_slice

theorem checked_representation (e β q : ℝ) (he : 0 < e) :
    5184*uniformInteriorSquare e he β q = ∑ i, (phase4aTerm i).value e β q := by
  have assembled := assemble_spans physicalSpans (by decide +kernel) physicalSpans_ok
    (fun m r hm hr => outside_keys ⟨m,by omega⟩ ⟨r,by omega⟩)
  have order : consecutive 0 physicalSpans = true := by decide +kernel
  have length : (physicalSpans.map SpanInfo.count).sum = 149732 := by decide +kernel
  rw [source_square_value _ _ _ he,← assembled,physical_consecutive _ _ _ _ _ order physicalSpans_ok, length]
  exact rangeValue_total phase4a_raw_words_match _ _ _""","end",f"end {ns}"]
    (HERE/"Phase4ARepresentation.lean").write_text("\n".join(out)+"\n")
    assert spans[0][0]==0 and spans[-1][0]+spans[-1][1]==149732
    assert all(a[0]+a[1]==b[0] for a,b in zip(spans,spans[1:]))
    print(len(spans),"slices partition all",sum(a[1] for a in spans),"terms")
if __name__=='__main__': main()
