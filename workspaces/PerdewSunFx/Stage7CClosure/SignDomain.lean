import Stage7CClosure.SignSlice

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem plan_band {p : Signed.RowPlan} (hp : p ∈ Signed.plans) :
    band p.1.1.1 ∈ spec.bands := by
  have hr : p.1 ∈ Dyad.refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem hp
  exact Dyad.row_band (Dyad.rows_eq ▸ List.mem_map_of_mem hr)

theorem all_plan_bands : Signed.plans.map (fun p => band p.1.1.1) = spec.bands := by
  change _ = strips.map band
  rw [← Dyad.same_rows,← Dyad.rows_eq,← Signed.plans_eq]
  simp only [List.map_map,Function.comp_def]

theorem compact_initial {n : ℕ} (h : ∀ p ∈ Signed.plans.take n, Sign.Complete p) :
    ∀ b ∈ spec.bands.take n, BandNonpos b := by
  intro b hb
  rw [← all_plan_bands,← List.map_take] at hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  have hm := List.mem_of_mem_take hp
  exact bandNonpos_of_leaves (plan_band hm) (h p hp hm)

theorem initial_slice {n : ℕ} {r : ℚ} (hr : r ≤ 1) (h : ∀ b ∈ spec.bands.take n, BandNonpos b)
    (hc : (spec.bands.drop n).all (fun b => decide (r ≤ b.tlo)) = true) :
    ∀ t ∈ Set.Ioc (0 : ℝ) r, ∀ u > 0,
      kernelResidual spec.alpha (complexOffDiagKernel certificate) t u ≤
        profile u / u + t ^ 7 * (profile (t * u) / (t * u)) := by
  intro t ht u hu
  have ht' : t ≤ 1 := ht.2.trans (by exact_mod_cast hr)
  refine slice_of_band_sign profile_nonneg compact_ok tail_unconditional small
    ⟨ht.1,ht'⟩ hu ?_
  intro b hb hl hr
  have hb' := hl.trans_le ht.2
  rw [← List.take_append_drop n spec.bands,List.mem_append] at hb
  rcases hb with hb | hb
  · exact h b hb t u hl hr hu
  · have hl : r ≤ b.tlo := of_decide_eq_true (List.all_eq_true.mp hc b hb)
    exact False.elim (hb'.not_ge (by exact_mod_cast hl))

end Stage7C
