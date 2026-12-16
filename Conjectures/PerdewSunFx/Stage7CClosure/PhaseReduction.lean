import Stage7CClosure.PhaseFaces
import Stage7CClosure.Reduced7C7

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6

def Covered (p : Signed.RowPlan) : Prop :=
  let s := p.1.1.1
  ∃ ws : List Data, accepts s.left s.right ws = true ∧
    ∀ z ∈ Dyad.selected false p.1.1, z ∈ Dyad.outstanding p.1 → z ∈ Signed.pending p →
      z ∈ ws.map (fun w => w.box s.left s.right) ∨ FromFace z

theorem of_covered {p : Signed.RowPlan} (hp : p ∈ Signed.plans) (hc : Covered p) :
    ∀ z ∈ Dyad.selected false p.1.1, z ∈ Dyad.outstanding p.1 → z ∈ Signed.pending p →
      LeafBound z := by
  intro z hz ho hu
  obtain ⟨ws,hpass,hw⟩ := hc
  have he : p.1 ∈ Dyad.refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem hp
  have hr : p.1.1 ∈ Dyad.checkedRows := Dyad.rows_eq ▸ List.mem_map_of_mem he
  rcases hw z hz ho hu with hm|hf
  · exact sound (Dyad.row_band hr) ((Dyad.row_partition p.1.1 z).mpr (.inr hz)) hpass hm
  · exact fromFace_sound hf

end Stage7C.Phase
