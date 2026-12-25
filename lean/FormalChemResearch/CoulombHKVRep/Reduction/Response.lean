module

public import FormalChemResearch.CoulombHKVRep.Analysis.Fredholm
public import FormalChemResearch.CoulombHKVRep.Certificate.Star
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Response reduction: from compact-perturbation data to quantitative lower bounds

The abstract `ResponseAt` datum yields an injective response derivative with an explicit
coercivity constant. On the finite seven-mode star, the six-mode response matrix is symmetric
and coercive with sharp constant `2/125`, which gives the norm form of the finite-model
quantitative Hohenberg–Kohn inequality.
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix
open Matrix
open FormalChemResearch.CoulombHKVRep.Certificate.Star

namespace FormalChemResearch.CoulombHKVRep.Reduction.Response

open FormalChemResearch.CoulombHKVRep.Analysis.Fredholm

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The response derivative of a `ResponseAt` datum is injective. -/
theorem response_injective {D : E → F} {v : E} {T : F ≃L[ℝ] E}
    (h : ResponseAt D v T) : Function.Injective h.χ := by
  obtain ⟨e, he⟩ := response_is_equiv h
  rw [← he]
  exact e.injective

/-- Quantitative coercivity of the response derivative with an explicit constant. -/
theorem response_coercive {D : E → F} {v : E} {T : F ≃L[ℝ] E}
    (h : ResponseAt D v T) :
    ∃ c > 0, ∀ u : E, c * ‖u‖ ≤ ‖h.χ u‖ := by
  obtain ⟨e, he⟩ := response_is_equiv h
  let S : F →L[ℝ] E := (e.symm : F →L[ℝ] E)
  refine ⟨(‖S‖ + 1)⁻¹, by positivity, fun u => ?_⟩
  have hpos : 0 < ‖S‖ + 1 := by positivity
  have hS : ‖u‖ = ‖S (h.χ u)‖ := by
    rw [← he]
    change ‖u‖ = ‖e.symm (e u)‖
    simp
  have hmain : ‖u‖ ≤ ‖h.χ u‖ * (‖S‖ + 1) := by
    calc
      ‖u‖ = ‖S (h.χ u)‖ := hS
      _ ≤ ‖S‖ * ‖h.χ u‖ := S.le_opNorm (h.χ u)
      _ ≤ (‖S‖ + 1) * ‖h.χ u‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ = ‖h.χ u‖ * (‖S‖ + 1) := by ring
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hpos).mpr hmain

end Abstract

section StarReduction

/-- Norm form of the sharp finite-model quantitative Hohenberg–Kohn constant `2/125`. -/
theorem star_response_norm_coercive (u : Fin 6 → ℝ) :
    (2/125 : ℝ) * Real.sqrt (∑ i, (u i) ^ 2) ≤
      Real.sqrt (∑ i, (∑ j, (S_coul_6 i j : ℝ) * u j) ^ 2) := by
  have h := S_coul_6_quantitative_hk u
  have hsq : ((2/125 : ℝ) * Real.sqrt (∑ i, (u i) ^ 2)) ^ 2 ≤
      ∑ i, (∑ j, (S_coul_6 i j : ℝ) * u j) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact h
  exact (Real.le_sqrt (by positivity)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr hsq

/-- Upper bound `2/5` in norm form for the star response. -/
theorem star_response_norm_upper (u : Fin 6 → ℝ) :
    Real.sqrt (∑ i, (∑ j, (S_coul_6 i j : ℝ) * u j) ^ 2) ≤
      (2/5 : ℝ) * Real.sqrt (∑ i, (u i) ^ 2) := by
  have hrow (i : Fin 6) :
      (∑ j, (S_coul_6 i j : ℝ) * u j) = 2/5 * u i - 8/125 * ∑ j, u j := by
    simp [S_coul_6, apply_ite, sub_mul, Finset.sum_sub_distrib, ite_mul, ← Finset.mul_sum]
  have hcross : (∑ i : Fin 6, (u i * ∑ j, u j)) = (∑ j, u j) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  have hexpand : (∑ i, (2/5 * u i - 8/125 * ∑ j, u j) ^ 2) =
      4/25 * ∑ i, (u i) ^ 2 - 416/15625 * (∑ j, u j) ^ 2 := by
    have hsqsum : (∑ i : Fin 6, (2/5 * u i - 8/125 * ∑ j, u j) ^ 2) =
        ∑ i, (4/25 * (u i) ^ 2 - 32/625 * (u i * ∑ j, u j) +
          64/15625 * (∑ j, u j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsqsum]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcross]
    norm_num
    ring
  have hsq : (∑ i, (∑ j, (S_coul_6 i j : ℝ) * u j) ^ 2) ≤
      ((2/5 : ℝ) * Real.sqrt (∑ i, (u i) ^ 2)) ^ 2 := by
    simp_rw [hrow]
    rw [hexpand, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    nlinarith [sq_nonneg (∑ j, u j)]
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at h1
  exact h1

/-- Spectral band of the star response: eigenvalues exactly `2/125` and `2/5`. -/
theorem star_response_spectral_band :
    S_coul_6.IsSymm ∧
      S_coul_6_real *ᵥ (fun _ => 1) = (fun _ => 2/125) ∧
      (∀ u : Fin 6 → ℝ, ∑ i, u i = 0 → S_coul_6_real *ᵥ u = (2/5 : ℝ) • u) ∧
      (∀ u : Fin 6 → ℝ, (2/125 : ℝ) ^ 2 * ∑ i, (u i) ^ 2 ≤
        ∑ i, (∑ j, (S_coul_6 i j : ℝ) * u j) ^ 2) :=
  ⟨S_coul_6_symm, S_coul_6_eigenmodes.1, S_coul_6_eigenmodes.2,
    S_coul_6_quantitative_hk⟩

end StarReduction

end FormalChemResearch.CoulombHKVRep.Reduction.Response
