import Stage7CClosure.RefinedLeaves
import Stage7CClosure.Remaining

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6 Dyad

/-- A second pass keeps both masks, so that earlier interval proofs
continue to discharge their original cells without recomputation. -/
def Unresolved (rows : List RefinedRow) : Prop :=
  ∀ p ∈ rows, ∀ z ∈ selected false p.1, z ∈ outstanding p → LeafBound z

theorem new_certificates {rows : List RefinedRow} (he : rows.map Prod.fst = checkedRows)
    (hc : rows.all refinedRow = true) :
    ∀ p ∈ rows, ∀ z ∈ newlySelected p, LeafBound z := by
  intro p hp
  have hw : p.1 ∈ checkedRows := by
    rw [← he]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  exact row_sound hw (List.all_eq_true.mp hc p hp)

theorem combine_passes {rows : List RefinedRow} (he : rows.map Prod.fst = checkedRows)
    (hc : ∀ p ∈ rows, ∀ z ∈ newlySelected p, LeafBound z) (h : Unresolved rows) :
    RemainingInterior := by
  intro w hw z hz
  rw [← he] at hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  have hm := (row_partition p.1 z).mpr (.inr hz)
  exact ((row_partition (p.1.1,p.2.code) z).mp hm).elim (hc p hp z) (h p hp z hz)

end Stage7C
