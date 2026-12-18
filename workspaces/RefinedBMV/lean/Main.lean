import Foundation
import ArakiLiebThirring
import Dim3OpenCases
import AllDimBreakthroughs
import E55ThreeSpectrum

/-! # Refined BMV lower bounds

In Hägele's formulation (arXiv:2611.00129v1), `ConjectureE d n m` is stated
for `1 ≤ m`: its comparison term uses the exponent `n / m`. The logarithmic
inequality `ConjectureL d n m` also covers zero multiplicities, where the word
average reduces to the trace of a single power.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV

open Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem main_E_d3_5_5 : ConjectureE 3 5 5 := conjectureE_d3_5_5

theorem main_L_d3_5_5 : ConjectureL 3 5 5 :=
  conjectureE_implies_conjectureL (by decide) main_E_d3_5_5

theorem main_E_threeSpectrum_5_5
    {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (s δ t : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hspec : ∀ i : Fin d,
      hA.1.eigenvalues i = s ∨ hA.1.eigenvalues i = s + δ * t ∨ hA.1.eigenvalues i = s + δ) :
    (((A * B) ^ 5).trace).re ≤ (wordAvg 5 5 A B).re :=
  refinedBMV_E_threeSpectrum_5_5 A B hA hB s δ t hs hδ ht0 ht1 hspec

/-- The three candidate eigenvalues of `α` may repeat and may be listed in any order. -/
theorem main_L_threeSpectrum_5_5
    {d : ℕ} (α β : Matrix (Fin d) (Fin d) ℂ)
    (hα : α.IsHermitian) (hβ : β.IsHermitian) (μ : Fin 3 → ℝ)
    (hspec : ∀ i : Fin d, hα.eigenvalues i ∈ Set.range μ) :
    ((exp ((5 : ℂ) • α + (5 : ℂ) • β)).trace).re ≤ (wordAvg 5 5 (exp α) (exp β)).re := by
  have hA := Matrix.nonneg_iff_posSemidef.mp (IsSelfAdjoint.exp_nonneg
    (show IsSelfAdjoint α from hα))
  have hB := Matrix.nonneg_iff_posSemidef.mp (IsSelfAdjoint.exp_nonneg
    (show IsSelfAdjoint β from hβ))
  have hmap : spectrum ℝ (exp α) = Real.exp '' Set.range hα.eigenvalues := by
    rw [← CFC.real_exp_eq_normedSpace_exp (show IsSelfAdjoint α from hα),
      cfc_map_spectrum Real.exp α (show IsSelfAdjoint α from hα), hα.spectrum_real_eq_range_eigenvalues]
  let v := Real.exp ∘ μ
  let σ := Tuple.sort v
  let a := v ∘ σ
  have hab : a 0 ≤ a 1 := Tuple.monotone_sort v (show (0 : Fin 3) ≤ 1 by decide)
  have hbc : a 1 ≤ a 2 := Tuple.monotone_sort v (show (1 : Fin 3) ≤ 2 by decide)
  let δ := a 2 - a 0
  let t := (a 1 - a 0) / δ
  have hδ : 0 ≤ δ := sub_nonneg.mpr (hab.trans hbc)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) hδ
  have hmid : δ * t = a 1 - a 0 ∧ t ≤ 1 := by
    rcases hδ.eq_or_lt with hz | hp
    · have he : a 1 = a 0 := by dsimp [δ] at hz; linarith
      simp [t, he]
    · exact ⟨by dsimp [t]; field_simp, (div_le_one hp).mpr (by dsimp [δ]; linarith)⟩
  have htrace := trace_exp_add_le_trace_pow ((5 : ℂ) • α) ((5 : ℂ) • β)
    (hα.smul (by norm_num [IsSelfAdjoint])) (hβ.smul (by norm_num [IsSelfAdjoint])) 5 (by decide)
  norm_num [smul_smul] at htrace
  apply htrace.trans
  apply main_E_threeSpectrum_5_5 _ _ hA hB (a 0) δ t (Real.exp_pos _).le hδ ht hmid.2
  intro i
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hmap ▸ hA.1.eigenvalues_mem_spectrum_real i
  obtain ⟨k, hk⟩ := hspec j
  obtain ⟨l, rfl⟩ := σ.surjective k
  have hi : hA.1.eigenvalues i = a l := hj.symm.trans (congrArg Real.exp hk.symm)
  rw [hi]
  fin_cases l
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by change a 1 = _; rw [hmid.1]; ring))
  · exact Or.inr (Or.inr (by change a 2 = _; dsimp only [δ]; ring))

theorem main_E_allDim_12_3 (d : ℕ) : ConjectureE d 12 3 := conjectureE_allDim_12_3 d

theorem main_L_allDim_12_3 (d : ℕ) : ConjectureL d 12 3 :=
  conjectureE_implies_conjectureL (by decide) (main_E_allDim_12_3 d)

theorem main_L_allDim_3_12 (d : ℕ) : ConjectureL d 3 12 :=
  conjectureL_symm (main_L_allDim_12_3 d)

theorem main_E_allDim_4_4_hermitian {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (((A * B) ^ 4).trace).re ≤ (wordAvg 4 4 A B).re :=
  refinedBMV_E_allDim_4_4_hermitian A B hA hB

theorem main_E_allDim_4_4 (d : ℕ) : ConjectureE d 4 4 := conjectureE_allDim_4_4 d

theorem main_L_allDim_4_4 (d : ℕ) : ConjectureL d 4 4 :=
  conjectureE_implies_conjectureL (by decide) (main_E_allDim_4_4 d)

theorem main_E_d3_5_3 : ConjectureE 3 5 3 := conjectureE_d3_5_3

theorem main_L_d3_5_3 : ConjectureL 3 5 3 :=
  conjectureE_implies_conjectureL (by decide) main_E_d3_5_3

theorem main_L_d3_3_5 : ConjectureL 3 3 5 := conjectureL_symm main_L_d3_5_3

theorem main_E_d3_4_4 : ConjectureE 3 4 4 := conjectureE_d3_4_4

theorem main_L_d3_4_4 : ConjectureL 3 4 4 :=
  conjectureE_implies_conjectureL (by decide) main_E_d3_4_4

theorem main_E_allDim_6_3 (d : ℕ) : ConjectureE d 6 3 := conjectureE_allDim_6_3 d

theorem main_L_allDim_6_3 (d : ℕ) : ConjectureL d 6 3 :=
  conjectureE_implies_conjectureL (by decide) (main_E_allDim_6_3 d)

theorem main_L_allDim_3_6 (d : ℕ) : ConjectureL d 3 6 :=
  conjectureL_symm (main_L_allDim_6_3 d)

private theorem main_L_zero_right (d n : ℕ) : ConjectureL d n 0 := by
  intro α β _ _
  rw [Nat.cast_smul_eq_nsmul ℂ, Nat.cast_zero, zero_smul, add_zero, Matrix.exp_nsmul]
  simp [wordAvg, wordSum, wordProd, List.map_const', List.prod_replicate]

theorem main_L_of_min_le_two {d n m : ℕ} (h : min n m ≤ 2) : ConjectureL d n m := by
  have small (p q : ℕ) (hq : q ≤ 2) : ConjectureL d p q := by
    interval_cases q
    · exact main_L_zero_right d p
    · exact conjectureE_implies_conjectureL (by decide) (conjectureE_of_m_eq_one d p)
    · exact conjectureE_implies_conjectureL (by decide) (conjectureE_of_m_eq_two d p)
  rcases min_le_iff.mp h with hn | hm
  · exact conjectureL_symm (small m n hn)
  · exact small n m hm

theorem main_L_of_d_le_two {d n m : ℕ} (hd : d ≤ 2) : ConjectureL d n m := by
  cases m with
  | zero => exact main_L_zero_right d n
  | succ k =>
    exact conjectureE_implies_conjectureL (by omega) (conjectureE_of_d_le_two d n (k + 1) hd (by omega))

end RefinedBMV
