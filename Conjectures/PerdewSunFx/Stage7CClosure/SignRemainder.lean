import Stage7CClosure.SignTail
import Stage7CClosure.SignRegions

noncomputable section
namespace Stage7C.Sign
open PerdewSunSchurPSD6
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem regions_eq : regions.map Region.plan = Signed.plans.drop 71 := by rfl

theorem region_planned {r : Region} (hr : r ∈ regions) : r.plan ∈ Signed.plans := by
  have h : r.plan ∈ Signed.plans.drop 71 := regions_eq ▸ List.mem_map_of_mem hr
  exact List.mem_of_mem_drop h

theorem outer_sign {r : Region} (hr : r ∈ regions) {z : S6Box}
    (hz : z ∈ (band r.plan.1.1.1).boxes) (hc : radius r.cut ≤ z.uc) : LeafNonpos z :=
  exterior_leaf (region_planned hr) (List.all_eq_true.mp regions_ok r hr) hz hc

/-- A cell missed by all three initial masks, the outer cut, the local
chains and the additional frozen panels. -/
def Pending (extra : List S6Box) (z : S6Box) : Prop :=
  ∃ r ∈ regions, z ∈ Dyad.selected false r.plan.1.1 ∧ z ∈ Dyad.outstanding r.plan.1 ∧
    z ∈ Signed.pending r.plan ∧ z.uc < radius r.cut ∧ z ∉ localCells r ∧ z ∉ extra

theorem Pending.in_band {extra : List S6Box} {z : S6Box} (hz : Pending extra z) :
    ∃ b ∈ spec.bands, z ∈ b.boxes := by
  obtain ⟨r,hr,h₁,_⟩ := hz
  exact ⟨_,plan_band (region_planned hr),(Dyad.row_partition r.plan.1.1 z).mpr (.inr h₁)⟩

theorem classify {extra : List S6Box} (hi : ∀ p ∈ Signed.plans.take 71, Complete p)
    (he : ∀ z ∈ extra, LeafBound z) {b : S6Band} (hb : b ∈ spec.bands)
    {z : S6Box} (hz : z ∈ b.boxes) : LeafNonpos z ∨ Pending extra z := by
  rw [← all_plan_bands] at hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  have hs := hp
  rw [← List.take_append_drop 71 Signed.plans,List.mem_append,← regions_eq] at hs
  rcases hs with hs | hs
  · exact .inl (hi p hs hp z hz)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  have hb := plan_band hp
  have hr' : r.plan.1 ∈ Dyad.refinedRows := Signed.plans_eq ▸ List.mem_map_of_mem hp
  have hw : r.plan.1.1 ∈ Dyad.checkedRows := Dyad.rows_eq ▸ List.mem_map_of_mem hr'
  rcases (Dyad.row_partition r.plan.1.1 z).mp hz with h₁ | h₁
  · exact .inl ((certified_interior _ hw z h₁).nonpos hb hz)
  rcases (Dyad.row_partition (r.plan.1.1.1,r.plan.1.2.code) z).mp hz with h₂ | h₂
  · exact .inl ((refined_interior _ hr' z h₂).nonpos hb hz)
  rcases (Dyad.row_partition (r.plan.1.1.1,r.plan.2.code) z).mp hz with h₃ | h₃
  · exact .inl ((signed_interior _ hp z h₃).nonpos hb hz)
  rcases lt_or_ge z.uc (radius r.cut) with hc | hc
  · by_cases hl : z ∈ localCells r
    · exact .inl (local_sign (r := r) z hl)
    by_cases hv : z ∈ extra
    · exact .inl ((he z hv).nonpos hb hz)
    exact .inr ⟨r,hr,h₁,h₂,h₃,hc,hl,hv⟩
  · exact .inl (outer_sign hr hz hc)

/-- Pointwise application of the entire reduction. Any failure must be
inside one of the remaining half-open rectangles, including its right edge. -/
theorem slice_or_pending {extra : List S6Box} (hi : ∀ p ∈ Signed.plans.take 71, Complete p)
    (he : ∀ z ∈ extra, LeafBound z) {t u : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hu : 0 < u) :
    kernelResidual spec.alpha (complexOffDiagKernel certificate) t u ≤
      profile u / u + t ^ 7 * (profile (t * u) / (t * u)) ∨
    ∃ z, Pending extra z ∧ t ∈ Set.Ioc (z.ta : ℝ) z.tb ∧ u ∈ Set.Ioc (z.uc : ℝ) z.ud := by
  apply or_iff_not_imp_right.mpr
  intro outside
  refine slice_of_band_sign profile_nonneg compact_ok tail_unconditional small ht hu ?_
  intro b hb ha hb' hd
  obtain ⟨z,hz,h₁,h₂⟩ := cell_at hb ha hb' hu hd
  rcases classify hi he hb hz with h | h
  · exact h t u h₁.1 h₁.2 h₂.1 h₂.2
  · exact False.elim (outside ⟨z,h,h₁,h₂⟩)

end Stage7C.Sign

#print axioms Stage7C.Sign.outer_sign
#print axioms Stage7C.Sign.classify
