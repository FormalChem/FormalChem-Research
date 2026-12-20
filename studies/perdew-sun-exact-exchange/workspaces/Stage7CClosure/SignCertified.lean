import Stage7CClosure.SignSlice
import Stage7CClosure.SignBatches

noncomputable section
namespace Stage7C.Sign
open PerdewSunSchurPSD6
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem bands_eq : completed =
    (Signed.plans.drop 58).take 2 ++ (Signed.plans.drop 61).take 10 := by rfl

theorem planned {p : Signed.RowPlan} (h : p ∈ completed) : p ∈ Signed.plans := by
  rw [bands_eq,List.mem_append] at h
  rcases h with h | h
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- Every new strip is certified throughout its original compact domain. -/
theorem certified : ∀ p ∈ completed, BandNonpos (band p.1.1.1) := by
  intro p hp
  have hr : p.1 ∈ Dyad.refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem (planned hp)
  have hw : p.1.1 ∈ Dyad.checkedRows := Dyad.rows_eq ▸ List.mem_map_of_mem hr
  exact bandNonpos_of_leaves (Dyad.row_band hw) (all_complete p hp (planned hp))

end Stage7C.Sign

#print axioms Stage7C.Sign.certified
