module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Optimum
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Isometry

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

theorem sorted_shape {b c : ℝ} (h : Optimal b c) {X : Config 5}
    (hr : Region X) (he : ljEnergy X ≤ energy b c) : Shape X b c := by
  have hv : variance X b c = 0 := by
    linarith [optimal_support h hr, (variance_bounds hr h.box).1]
  have hs : ∀ p ∈ rest, q X p = target b c p := by
    intro p hp
    have hz := (sum_eq_zero_iff_of_nonneg (s := rest) (f := fun p => err X b c p ^ 2)
      (fun _ _ => sq_nonneg _)).mp hv p hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  refine ⟨?_,hs⟩
  have hl : linear X b c = 0 := by
    apply sum_eq_zero
    intro p hp
    simp [err,hs p hp]
  obtain ⟨hd,hd'⟩ := box_axis h.box
  have ha := axis_control hr.lo (by linarith [h.box.bmin]) hd'
  rw [hl,hv] at ha
  have hx : axis b c ≤ q X tip := by linarith
  have hcost : ljPair (q X tip) ≤ ljPair (axis b c) := by
    rw [split_energy, sum_congr rfl (show ∀ p ∈ rest,
      ljPair (q X p) = ljPair (target b c p) from fun p hp => congrArg ljPair (hs p hp)),
      rest_sum] at he
    norm_num [target,Fin.lt_def,energy] at he
    linarith
  have hp := mul_le_mul_of_nonneg_right (slope_bounds hd hd').1 (sub_nonneg.mpr hx)
  have hu := mul_le_mul_of_nonneg_right (show q X tip - axis b c ≤ 1/10 by linarith [hr.hi])
    (sub_nonneg.mpr hx)
  linarith only [hp,hu,hcost,long_support hr.lo hd,hx]

theorem minimizer_shape {b c : ℝ} (h : Optimal b c) {X : Config 5} (hx : Minimizer X) :
    ∃ σ : Equiv.Perm (Fin 5), Shape (X ∘ σ) b c := by
  obtain ⟨Y,hy,he,hm,σ,rfl⟩ := sorted X hx.1
  have hb := hx.2 _ (optimal_minimizer h).1
  rw [shape_energy (bipyramid_shape h.box), ← he] at hb
  exact ⟨σ,sorted_shape h (region_of_low hy hm (hb.trans (h.upper.trans ref_energy.2.le))) hb⟩

theorem shape_isometry {b c : ℝ} {X Y : Config 5} (hx : Shape X b c) (hy : Shape Y b c) :
    ∃ f : Space ≃ᵃⁱ[ℝ] Space, ∀ i, f (point X i) = point Y i := by
  have hd (i j : Fin 5) (h : i < j) : sqDist X i j = sqDist Y i j := by
    change q X (i,j) = q Y (i,j)
    by_cases he : (i,j) = tip
    · rw [he,hx.polar,hy.polar]
    have hp : (i,j) ∈ rest := mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [hx.other _ hp,hy.other _ hp]
  apply rigid_of_congruent
  apply Congruent.of_dist_eq
  intro i j
  have hs : sqDist X i j = sqDist Y i j := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact hd i j h
    · simp [sqDist]
    · rw [sq_symm X, sq_symm Y, hd j i h]
  simp only [point,EuclideanSpace.dist_eq,Real.dist_eq,sq_abs]
  exact congrArg Real.sqrt hs

theorem lj3d_n5_global_minimizer_unique {X Y : Config 5} (hx : Minimizer X) (hy : Minimizer Y) :
    ∃ (σ : Equiv.Perm (Fin 5)) (f : Space ≃ᵃⁱ[ℝ] Space),
      ∀ i, f (point X i) = point Y (σ i) := by
  obtain ⟨b,c,h⟩ := optimum
  obtain ⟨σ,hσ⟩ := minimizer_shape h hx
  obtain ⟨τ,hτ⟩ := minimizer_shape h hy
  obtain ⟨f,hf⟩ := shape_isometry hσ hτ
  refine ⟨σ.symm.trans τ,f,fun i => ?_⟩
  simpa [point] using hf (σ.symm i)

theorem lj3d_n5_separation_diameter {X : Config 5} (hx : Minimizer X)
    (i j : Fin 5) (hij : i ≠ j) :
    995/1000 ≤ sqDist X i j ∧ sqDist X i j ≤ 8/3 := by
  obtain ⟨b,c,h⟩ := optimum
  obtain ⟨σ,hs⟩ := minimizer_shape h hx
  have hh (k l : Fin 5) (hkl : k < l) :
      995/1000 ≤ q (X ∘ σ) (k,l) ∧ q (X ∘ σ) (k,l) ≤ 8/3 := by
    obtain ⟨_,_,_,_⟩ := h.box
    by_cases he : (k,l) = tip
    · rw [he,hs.polar]; unfold axis; constructor <;> linarith
    have hp : (k,l) ∈ rest := mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,hkl⟩⟩
    rw [hs.other _ hp]
    unfold target; split <;> constructor <;> linarith
  rcases lt_or_gt_of_ne (σ.symm.injective.ne hij) with hl|hl
  · simpa [q,sqDist] using hh _ _ hl
  · rw [sq_symm]
    simpa [q,sqDist] using hh _ _ hl

open LJ8UpperAndSeparation Filter Topology

theorem lj3d_n5_stationary {X : Config 5} (hx : Minimizer X)
    (i : Fin 5) (u : Fin 3 → ℝ) :
    HasDerivAt (fun t => ljEnergy (translateParticle X i u t)) 0 0 := by
  have h0 : translateParticle X i u 0 = X := by
    funext j k; simp [translateParticle]
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), CollisionFree (translateParticle X i u t) := by
    unfold CollisionFree
    refine eventually_all.mpr (fun j => eventually_all.mpr (fun k => ?_))
    by_cases h : j = k
    · simp [h]
    have hc : ContinuousAt (fun t => sqDist (translateParticle X i u t) j k) 0 := by
      unfold sqDist translateParticle
      by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj,hk] <;> fun_prop
    exact (continuousAt_const.eventually_lt hc (by rw [h0]; exact hx.1 j k h)).mono
      (fun _ hh _ => hh)
  have hm : IsLocalMin (fun t => ljEnergy (translateParticle X i u t)) 0 := by
    filter_upwards [hf] with t ht
    change ljEnergy (translateParticle X i u 0) ≤ _
    rw [h0]; exact hx.2 _ ht
  have hd := ljEnergy_hasDerivAt_translateParticle_zero X hx.1 i u
  rwa [hm.hasDerivAt_eq_zero hd] at hd

end
end Pure3DSubclusters
