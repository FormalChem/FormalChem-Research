import Conjectures.FancherHorowitz.FixedWDAndSI1.GibbsClassDecomposition
import Mathlib.Tactic.Choose

/-! Classwise convex representations can be chosen before the rates are fixed. -/

namespace FancherHorowitz.FixedWDAndSI1

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (d : Fin N × Fin N → ℝ)

/-- Theorem 4. Each occupied class may have its own additive constant.
The rates are only constrained on edges. -/
theorem conjectureC_of_classwise_mod_const [NeZero N] (hG : Nonempty (TreeFamily G))
    (h : ∀ m ∈ classes G, ∃ (θ : TreeFamily G → ℝ) (c : ℝ),
      UniqueWeights G θ ∧ ∀ r, classAvg G m d r = (∑ σ, θ σ * G_factor d σ r) + c)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ConjectureC G W d := by
  choose! θ c hθ havg using h
  have hZ := treeSum_pos G W hW hG
  let p := classMass G W
  let w (σ : TreeFamily G) := ∑ m ∈ classes G, p m * θ m σ
  have mix (f : TreeFamily G → ℝ) :
      ∑ σ, w σ * f σ = ∑ m ∈ classes G, p m * ∑ σ, θ m σ * f σ := by
    simp only [w, Finset.sum_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hu : UniqueWeights G w := by
    refine ⟨fun σ => Finset.sum_nonneg fun m hm =>
      mul_nonneg (classMass_nonneg G W hW m) ((hθ m hm).1 σ), ?_, ?_⟩
    · intro σ hn
      exact Finset.sum_eq_zero fun m hm => by rw [(hθ m hm).2.1 σ hn, mul_zero]
    · have ht := mix (fun _ => 1)
      simp only [mul_one] at ht
      rw [ht, ← sum_classMass G W hZ]
      exact Finset.sum_congr rfl fun m hm => by rw [(hθ m hm).2.2, mul_one]
  have hf (r : Fin N) : F_vec G W d r =
      (∑ σ, w σ * G_factor d σ r) + ∑ m ∈ classes G, p m * c m := by
    rw [F_vec_eq_sum_classMass G W hZ, mix, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => by rw [havg m hm r, mul_add]
  refine (conjectureC_iff_diff hZ d).mpr ⟨w, hu, fun r => ?_⟩
  rw [hf, hf, add_sub_add_right_eq_sub]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- The uncentered class-hull criterion. -/
theorem conjectureC_of_classwise [NeZero N] (hG : Nonempty (TreeFamily G))
    (h : ∀ m ∈ classes G, ∃ θ, UniqueWeights G θ ∧
      ∀ r, classAvg G m d r = ∑ σ, θ σ * G_factor d σ r)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ConjectureC G W d := by
  refine conjectureC_of_classwise_mod_const G d hG (fun m hm => ?_) W hW
  obtain ⟨θ, hu, he⟩ := h m hm
  exact ⟨θ, 0, hu, fun r => by rw [he, add_zero]⟩

/-- Corollary 5. If all families are unique the Gibbs distribution itself suffices. -/
theorem conjectureC_of_all_unique [NeZero N] (hG : Nonempty (TreeFamily G))
    (h : ∀ σ, IsUniquelyConstructable G σ)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ConjectureC G W d := by
  have hZ := treeSum_pos G W hW hG
  refine (conjectureC_iff_diff hZ d).mpr ⟨familyProb G W,
    ⟨familyProb_nonneg G W hW, fun σ hn => (hn (h σ)).elim, sum_familyProb G W hZ⟩, fun r => ?_⟩
  simp only [F_vec_eq_sum_familyProb G W hZ, mul_sub, Finset.sum_sub_distrib]

end FancherHorowitz.FixedWDAndSI1
