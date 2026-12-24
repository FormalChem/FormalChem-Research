import Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D

namespace LowerEndotacticPersistence
open Set Filter Topology
open GAC.Persistence (massAction PositiveState IsGlobalForwardSolution)

noncomputable section
abbrev field3D := massAction blowup3DNatNetwork blowup3DRates

variable {u : ℝ → Fin 3 → ℝ} {a b : ℝ}

theorem blowup3D_lower_box (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt u (field3D (u t)) t)
    {δ : ℝ} (hp : 0 < δ) (hδ : δ < 1) (ha : ∀ i, δ < u a i) :
    ∀ i, δ < u b i := by
  let S := ⋃ i, Icc a b ∩ (fun t => u t i) ⁻¹' Iic δ
  have hc : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro i
    have h : ContinuousOn (fun t => u t i) (Icc a b) :=
      fun t ht => (hasDerivAt_pi.mp (hd t ht) i).continuousAt.continuousWithinAt
    exact h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  intro j
  by_contra! hj
  have hb : b ∈ S := mem_iUnion.mpr ⟨j,right_mem_Icc.mpr hab,hj⟩
  let τ := sInf S
  have least : IsLeast S τ := hc.isLeast_csInf ⟨b,hb⟩ ⟨a,by
    intro t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact hi.1.1⟩
  obtain ⟨i,hti,hi⟩ := mem_iUnion.mp least.1
  change u τ i ≤ δ at hi
  have hat : a < τ := hti.1.lt_of_ne fun h => (ha i).not_ge (h.symm ▸ hi)
  have before (k : Fin 3) : ∀ᶠ t in 𝓝[<] τ, δ < u t k := by
    filter_upwards [Ioo_mem_nhdsLT hat] with t ht
    exact lt_of_not_ge fun h => ht.2.not_ge (least.2 (mem_iUnion.mpr
      ⟨k,⟨ht.1.le, ht.2.le.trans hti.2⟩,h⟩))
  have d := hasDerivAt_pi.mp (hd τ hti)
  have ge (k : Fin 3) : δ ≤ u τ k :=
    ge_of_tendsto ((d k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((before k).mono fun _ h => h.le)
  have eq := hi.antisymm (ge i)
  have neg : field3D (u τ) i ≤ 0 := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (d i)).1
    filter_upwards [before i, self_mem_nhdsWithin] with t ht hlt
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hi.trans ht.le))
      (sub_nonpos.mpr (show t < τ from hlt).le)
  unfold field3D at neg
  rw [blowup3D_massAction] at neg
  have hsq : δ^2 < δ := by nlinarith
  have hcub : 0 < δ - 2*δ^2 + δ^3 := by
    nlinarith [mul_pos hp (sq_pos_of_pos (sub_pos.mpr hδ))]
  fin_cases i <;> simp [Matrix.cons_val] at eq neg <;> rw [eq] at neg <;>
    linarith [ge 0, ge 1, ge 2]

theorem blowup3D_z_growth (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt u (field3D (u t)) t)
    (hp : ∀ t ∈ Icc a b, PositiveState (u t)) (ha : 3 ≤ u a 2) :
    u a 2 ≤ u b 2 ∧ b - a < (u a 2)⁻¹ := by
  let z := fun t => u t 2
  let v := fun t => u t 1 - 2 * z t ^ 2 + z t ^ 3
  have dz (t) (ht : t ∈ Icc a b) : HasDerivAt z (v t) t := by
    have h := hasDerivAt_pi.mp (hd t ht) 2
    unfold field3D at h
    rw [blowup3D_massAction] at h
    exact h
  have growth (t) (ht : t ∈ Icc a b) (h : 3 ≤ z t) : z t ^ 2 < v t := by
    unfold v
    nlinarith [hp t ht 1, mul_nonneg (sq_nonneg (z t)) (sub_nonneg.mpr h)]
  have above : ∀ ⦃t⦄, t ∈ Icc a b → -z t ≤ -z a := by
    apply image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => -z a)
      (fun s hs => (dz s hs).neg.continuousAt.continuousWithinAt)
      (fun s hs => (dz s (Ico_subset_Icc_self hs)).neg.hasDerivWithinAt)
      le_rfl (fun s => hasDerivAt_const s (-z a))
    intro s hs he
    change -z s = -z a at he
    have hh : 3 ≤ z s := by rw [neg_injective he]; exact ha
    exact neg_neg_of_pos ((sq_nonneg _).trans_lt (growth s (Ico_subset_Icc_self hs) hh))
  have dw (t) (ht : t ∈ Icc a b) :=
    ((dz t ht).inv (hp t ht 2).ne').add (hasDerivAt_id' t)
  have anti : AntitoneOn (fun t => (z t)⁻¹ + t) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun s hs => (dw s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dw s (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    have h := interior_subset hs
    have hg := growth s h (ha.trans (neg_le_neg_iff.mp (above h)))
    rw [← le_sub_iff_add_le, div_le_iff₀ (sq_pos_of_pos (hp s h 2))]
    linarith
  have h := anti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  refine ⟨neg_le_neg_iff.mp (above (right_mem_Icc.mpr hab)), ?_⟩
  change (u b 2)⁻¹ + b ≤ (u a 2)⁻¹ + a at h
  linarith [inv_pos.mpr (hp b (right_mem_Icc.mpr hab) 2)]

theorem blowup3D_upper_box (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt u (field3D (u t)) t)
    {M : ℝ} (hm : 1 < M) (ha : ∀ i, u a i ≤ M)
    (hz : ∀ t ∈ Icc a b, u t 2 ≤ M) : ∀ i, u b i ≤ M := by
  have bound (i j : Fin 3)
      (eq : ∀ x, field3D x i = x j - x i ^ 2)
      (hj : ∀ t ∈ Icc a b, u t j ≤ M) : ∀ t ∈ Icc a b, u t i ≤ M := by
    have d (s) (hs : s ∈ Icc a b) := hasDerivAt_pi.mp (hd s hs) i
    intro t ht
    apply image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => M)
      (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (ha i) (fun s => hasDerivAt_const s M) _ ht
    intro s hs he
    change u s i = M at he
    rw [eq, he]
    nlinarith [hj s (Ico_subset_Icc_self hs)]
  have hx := bound 0 2 (by intro x; unfold field3D; rw [blowup3D_massAction]; rfl) hz
  have hy := bound 1 0 (by intro x; unfold field3D; rw [blowup3D_massAction]; rfl) hx
  intro i
  fin_cases i
  · exact hx b (right_mem_Icc.mpr hab)
  · exact hy b (right_mem_Icc.mpr hab)
  · exact hz b (right_mem_Icc.mpr hab)

/-- In particular this applies to every compact subset of the positive basin.
Convergence to the sink is unnecessary for these bounds. -/
theorem blowup3D_uniform_compact {K : Set (Fin 3 → ℝ)} (hc : IsCompact K)
    (hp : ∀ p ∈ K, PositiveState p) :
    ∃ ε M : ℝ, 0 < ε ∧ IsCompact (Icc (fun _ : Fin 3 => ε) (fun _ => M)) ∧
      ∀ p ∈ K, ∀ x, IsGlobalForwardSolution blowup3DNatNetwork blowup3DRates p x →
        (∀ t ≥ 0, PositiveState (x t)) →
        ∀ t ≥ 0, ∀ i, ε ≤ x t i ∧ x t i ≤ M := by
  let S : Set ℝ := insert 1 (⋃ i : Fin 3, (fun p => p i) '' K)
  have hs : IsCompact S := (isCompact_iUnion fun i => hc.image (continuous_apply i)).insert 1
  obtain ⟨e,he,hmin⟩ := hs.exists_isLeast ⟨1, Or.inl rfl⟩
  obtain ⟨m,hm⟩ := hs.bddAbove
  have he1 : e ≤ 1 := hmin (Or.inl rfl)
  have hep : 0 < e := by
    rcases he with rfl | he
    · norm_num
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    obtain ⟨p,hp',rfl⟩ := hi
    exact hp p hp' i
  refine ⟨e/2, max 3 m, by positivity, isCompact_Icc, ?_⟩
  intro p hpk x hx hpos t ht i
  have mem (j) : x 0 j ∈ S := by
    rw [hx.1]
    exact Or.inr (mem_iUnion.mpr ⟨j,p,hpk,rfl⟩)
  have hz (s) (hs' : s ∈ Icc 0 t) : x s 2 ≤ max 3 m := by
    apply le_trans _ (le_max_left 3 m)
    by_contra! h
    let b := s + (x s 2)⁻¹
    have hsb : s ≤ b := le_add_of_nonneg_right (inv_pos.mpr (hpos s hs'.1 2)).le
    have bad := (blowup3D_z_growth hsb (fun r hr => hx.2 r (hs'.1.trans hr.1))
      (fun r hr => hpos r (hs'.1.trans hr.1)) h.le).2
    dsimp [b] at bad
    linarith
  exact ⟨(blowup3D_lower_box ht (fun s h => hx.2 s h.1) (half_pos hep) (by linarith)
    (fun j => (half_lt_self hep).trans_le (hmin (mem j))) i).le,
    blowup3D_upper_box ht (fun s h => hx.2 s h.1) (by linarith [le_max_left (3:ℝ) m])
      (fun j => (hm (mem j)).trans (le_max_right _ _)) hz i⟩

end
end LowerEndotacticPersistence
