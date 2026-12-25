module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

public section

namespace FormalChemResearch.PerdewSunFx

open Matrix Real
open scoped Matrix

noncomputable section

private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private def plane (i : Fin 3) (t : ℝ) : M :=
  match i with
  | 0 => !![1,0,0; 0,cos t,sin t; 0,-sin t,cos t]
  | 1 => !![cos t,0,sin t; 0,1,0; -sin t,0,cos t]
  | 2 => !![cos t,sin t,0; -sin t,cos t,0; 0,0,1]

private theorem plane_unit (i : Fin 3) (t : ℝ) : (plane i t)ᵀ * plane i t = 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, plane] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem interpolate (f : ℝ → ℝ) (hf : Continuous f) (u : ℝ)
    (hb : (f 0 ≤ u ∧ u ≤ f (π/2)) ∨ (f (π/2) ≤ u ∧ u ≤ f 0)) :
    ∃ t, f t = u := by
  have h : 0 ≤ π/2 := by positivity
  rcases hb with hb | hb
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc h hf.continuousOn hb
    exact ⟨t, ht⟩
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' h hf.continuousOn hb
    exact ⟨t, ht⟩

private theorem diagonal_cont (A : M) (i j : Fin 3) :
    Continuous (fun t => (plane i t * A * (plane i t)ᵀ) j j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, plane] <;> fun_prop

private theorem trace_rotation (A Q : M) (hQ : Qᵀ * Q = 1) :
    (Q * A * Qᵀ).trace = A.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hQ, one_mul]

private theorem first_axis (A : M) (h : A.trace = 2) :
    ∃ Q : M, Qᵀ * Q = 1 ∧ (Q * A * Qᵀ) 0 0 = 2/3 := by
  simp [trace, Fin.sum_univ_three] at h
  by_cases hb : (A 0 0 ≤ 2/3 ∧ 2/3 ≤ A 1 1) ∨ (A 1 1 ≤ 2/3 ∧ 2/3 ≤ A 0 0)
  · obtain ⟨t, ht⟩ := interpolate _ (diagonal_cont A 2 0) (2/3) (by
      simpa [plane, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hb)
    exact ⟨_, plane_unit 2 t, ht⟩
  · obtain ⟨t, ht⟩ := interpolate _ (diagonal_cont A 1 0) (2/3) (by
      simp [plane, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      by_cases h₁ : A 0 0 ≤ 2/3
      · left
        exact ⟨h₁, by have := lt_of_not_ge (fun he => hb (.inl ⟨h₁, he⟩)); linarith⟩
      · right
        have h₂ := le_of_not_ge h₁
        exact ⟨by have := lt_of_not_ge (fun he => hb (.inr ⟨he, h₂⟩)); linarith, h₂⟩)
    exact ⟨_, plane_unit 1 t, ht⟩

theorem fillmore3D (A : Matrix (Fin 3) (Fin 3) ℝ) (h : A.trace = 2) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 ∧ ∀ i, (Q * A * Qᵀ) i i = 2/3 := by
  obtain ⟨Q, hQ, h₀⟩ := first_axis A h
  let B := Q * A * Qᵀ
  have hb : B.trace = 2 := (trace_rotation A Q hQ).trans h
  change B 0 0 = 2/3 at h₀
  obtain ⟨t, ht⟩ := interpolate _ (diagonal_cont B 0 1) (2/3) (by
    simp [plane, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    simp [trace, Fin.sum_univ_three] at hb
    rcases le_total (B 1 1) (2/3) with h₁ | h₁
    · exact .inl ⟨h₁, by linarith⟩
    · exact .inr ⟨by linarith, h₁⟩)
  let R := plane 0 t
  have hr : Rᵀ * R = 1 := plane_unit 0 t
  refine ⟨R * Q, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hr, one_mul, hQ]
  · rw [transpose_mul, Matrix.mul_assoc R Q, ← Matrix.mul_assoc, Matrix.mul_assoc R]
    have hc := (trace_rotation B R hr).trans hb
    have h₁ : (R * B * Rᵀ) 0 0 = 2/3 := by
      simpa [R, plane, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using h₀
    change (R * B * Rᵀ) 1 1 = 2/3 at ht
    change ∀ i, (R * B * Rᵀ) i i = 2/3
    intro i
    fin_cases i
    · exact h₁
    · exact ht
    · simp only [trace, Fin.sum_univ_three, diag_apply] at hc
      change (R * B * Rᵀ) 2 2 = 2/3
      linarith

end
end FormalChemResearch.PerdewSunFx
