module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Exposed faces on a log-linear ray and the singleton-face response limit.
-/

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.Family
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

open Filter
noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (ℓ d : Fin N × Fin N → ℝ)

def faceFamilies : Finset (TreeFamily G) :=
  Finset.univ.filter fun σ => ∀ τ : TreeFamily G, score ℓ (edgeMultiset τ) ≤ score ℓ (edgeMultiset σ)

@[simp] theorem mem_faceFamilies {σ : TreeFamily G} : σ ∈ faceFamilies G ℓ ↔
    ∀ τ : TreeFamily G, score ℓ (edgeMultiset τ) ≤ score ℓ (edgeMultiset σ) := by
  simp [faceFamilies]

omit [DecidableRel G] in
theorem familyWeight_exp (t : ℝ) (σ : TreeFamily G) :
    familyWeight G (fun a b => Real.exp (t * ℓ (a,b))) σ =
      Real.exp (t * score ℓ (edgeMultiset σ)) := by
  rw [score, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro e _
  rw [← Real.exp_nat_mul, mul_comm (edgeMultiset σ e : ℝ), mul_assoc]

theorem tendsto_weighted_sum {α : TreeFamily G} (ha : α ∈ faceFamilies G ℓ)
    (f : TreeFamily G → ℝ) :
    Tendsto (fun t : ℝ => ∑ σ : TreeFamily G,
      Real.exp (t * (score ℓ (edgeMultiset σ) - score ℓ (edgeMultiset α))) * f σ)
      atTop (nhds (∑ σ ∈ faceFamilies G ℓ, f σ)) := by
  have hm := (mem_faceFamilies G ℓ).mp ha
  rw [faceFamilies, Finset.sum_filter]
  refine tendsto_finsetSum _ fun σ _ => ?_
  split
  · rename_i h
    simpa only [le_antisymm (hm σ) (h α), sub_self, mul_zero, Real.exp_zero, one_mul]
      using (show Tendsto (fun _ : ℝ => f σ) atTop (nhds (f σ)) from tendsto_const_nhds)
  · rename_i h
    have hlt : score ℓ (edgeMultiset σ) - score ℓ (edgeMultiset α) < 0 :=
      sub_neg.mpr (lt_of_not_ge fun hge => h fun τ => (hm τ).trans hge)
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hlt)).mul_const (f σ)

/-- Proposition 3. Subtraction of the maximum makes every summand bounded. -/
theorem tendsto_F_vec_faceAverage (hG : Nonempty (TreeFamily G)) :
    Tendsto (fun t : ℝ => F_vec G (fun a b => Real.exp (t * ℓ (a,b))) d)
      atTop (nhds (fun r => (∑ σ ∈ faceFamilies G ℓ, G_factor d σ r) /
        (faceFamilies G ℓ).card)) := by
  obtain ⟨α, _, hα⟩ := Finset.exists_max_image Finset.univ
    (fun σ : TreeFamily G => score ℓ (edgeMultiset σ)) Finset.univ_nonempty
  have ha := (mem_faceFamilies G ℓ).mpr fun τ => hα τ (Finset.mem_univ _)
  have hc : (↑(faceFamilies G ℓ).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨α, ha⟩).ne'
  have hden := tendsto_weighted_sum G ℓ ha (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hden
  apply tendsto_pi_nhds.mpr
  intro r
  have hnum := tendsto_weighted_sum G ℓ ha (fun σ => G_factor d σ r)
  refine (hnum.div hden hc).congr' (Eventually.of_forall fun t => ?_)
  let W (a b : Fin N) := Real.exp (t * ℓ (a,b))
  have hZ := treeSum_pos G W (fun _ _ _ => Real.exp_pos _) hG
  dsimp only [Pi.div_apply]
  rw [F_vec_eq_sum_familyProb G _ hZ]
  simp only [mul_sub, Real.exp_sub, W, familyWeight_exp, div_mul_eq_mul_div, ← Finset.sum_div,
    familyProb, ← sum_familyWeight]
  exact div_div_div_cancel_right₀ (Real.exp_pos _).ne' _ _

/-- A face containing only one multiset contains only one family. -/
theorem face_singleton_of_one_class {σ : TreeFamily G} (hσ : σ ∈ faceFamilies G ℓ)
    (h : ∀ τ ∈ faceFamilies G ℓ, edgeMultiset τ = edgeMultiset σ) :
    faceFamilies G ℓ = {σ} ∧ IsUniquelyConstructable G σ := by
  have hu : IsUniquelyConstructable G σ := by
    apply unique_of_exposed_class G σ ℓ
    intro τ hne
    exact lt_of_not_ge fun hge => hne (h τ ((mem_faceFamilies G ℓ).mpr fun β =>
      ((mem_faceFamilies G ℓ).mp hσ β).trans hge))
  exact ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨hσ, fun τ ht => hu τ (h τ ht)⟩, hu⟩

theorem tendsto_F_vec_singleton {σ : TreeFamily G} (h : faceFamilies G ℓ = {σ}) :
    IsUniquelyConstructable G σ ∧
    Tendsto (fun t : ℝ => F_vec G (fun a b => Real.exp (t * ℓ (a,b))) d)
      atTop (nhds (G_factor d σ)) := by
  have hs : σ ∈ faceFamilies G ℓ := by simp [h]
  refine ⟨(face_singleton_of_one_class G ℓ hs ?_).2, ?_⟩
  · simp [h]
  · simpa [h] using tendsto_F_vec_faceAverage G ℓ d ⟨σ⟩

/-- When the exposed face meets just one class, its limit belongs to the
uncentered hull of the unique-family scores. -/
theorem faceAverage_mem_convexHull_of_one_class {σ : TreeFamily G}
    (hs : σ ∈ faceFamilies G ℓ)
    (h : ∀ τ ∈ faceFamilies G ℓ, edgeMultiset τ = edgeMultiset σ) :
    (fun r => (∑ τ ∈ faceFamilies G ℓ, G_factor d τ r) / (faceFamilies G ℓ).card) ∈
      convexHull ℝ (G_factor d '' {τ : TreeFamily G | IsUniquelyConstructable G τ}) := by
  obtain ⟨he, hu⟩ := face_singleton_of_one_class G ℓ hs h
  exact subset_convexHull ℝ _ ⟨σ, hu, by simp [he]⟩

end

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel
