import Stage7CClosure.Reduced
import Stage7CClosure.SignedLeaves

noncomputable section
namespace Stage7C.Signed
open Dyad

def Remaining (plans : List RowPlan) : Prop :=
  ∀ p ∈ plans, ∀ z ∈ selected false p.1.1, z ∈ outstanding p.1 → z ∈ pending p → LeafBound z

theorem certified {plans : List RowPlan} (eq : plans.map Prod.fst = refinedRows)
    (ok : plans.all verified = true) : ∀ p ∈ plans, ∀ z ∈ picked p, LeafBound z := by
  intro p hp
  have hr : p.1 ∈ refinedRows := eq ▸ List.mem_map_of_mem hp
  have hw : p.1.1 ∈ checkedRows := rows_eq ▸ List.mem_map_of_mem hr
  exact row_sound hw (List.all_eq_true.mp refined_all _ hr) (List.all_eq_true.mp ok _ hp)

theorem reduce {plans : List RowPlan} (eq : plans.map Prod.fst = refinedRows)
    (ok : ∀ p ∈ plans, ∀ z ∈ picked p, LeafBound z) (h : Remaining plans) :
    RemainingInterior7C3 := by
  intro r hr z hz he
  rw [← eq] at hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hm := (row_partition p.1.1 z).mpr (.inr hz)
  exact ((row_partition (p.1.1.1,p.2.code) z).mp hm).elim (ok p hp z) (h p hp z hz he)

theorem cons {p : RowPlan} {ps : List RowPlan} (h : verified p = true)
    (hs : ps.all verified = true) : (p::ps).all verified = true := by
  rw [List.all_cons,h,hs]; rfl

end Stage7C.Signed
