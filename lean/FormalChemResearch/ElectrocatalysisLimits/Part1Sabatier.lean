/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part I: general `m`-step Sabatier ceilings, dual-diagonal heterogeneous
harmonic ceilings and single-term truncation bounds.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Common
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open scoped BigOperators Fin.NatCast

noncomputable section

namespace UnicyclicECatParams

variable {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)

def meanEa : ℝ := (∑ i : Fin m, p.Ea i) / (m : ℝ)

def geomMeanNu : ℝ := Real.exp ((∑ i : Fin m, Real.log (p.ν i)) / (m : ℝ))

theorem cycleLength_pos : 0 < (m : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))

theorem geomMeanNu_pow : p.geomMeanNu ^ m = ∏ i, p.ν i := by
  rw [geomMeanNu, ← Real.exp_nat_mul]
  have h : (m : ℝ) * ((∑ i, Real.log (p.ν i)) / (m : ℝ)) = ∑ i, Real.log (p.ν i) := by
    field_simp [(cycleLength_pos (m := m)).ne']
  rw [h, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Real.exp_log (p.ν_pos i)

def sabatierCeiling (α η : ℝ) : ℝ :=
  (p.geomMeanNu / (m : ℝ)) * Real.exp (-p.β * p.meanEa) *
    Real.exp (α * p.f * η) * (1 - Real.exp (-p.f * η))

theorem nTotal_eq_length (hn : ∀ i, p.n i = 1) :
    p.nTotal = (m : ℝ) := by simp [nTotal, hn]

theorem cumElec_eq_dist (hn : ∀ i, p.n i = 1) (i j : Fin m) :
    p.cumElec j i = (cyclicDist j i : ℝ) := by simp [cumElec, hn]

def diagonalExponent (α η : ℝ) (d i : Fin m) : ℝ :=
  -Real.log (p.ν i) + p.β *
    (p.Ea i + p.G0 i - p.G0 (i - d) + α * p.dG0 i) - α * p.f * η

def meanExponent (α η : ℝ) : ℝ :=
  -(∑ i, Real.log (p.ν i)) / (m : ℝ) + p.β * p.meanEa - α * p.f * η

theorem diagonalExponent_mean (α η : ℝ) (d : Fin m) :
    (∑ i, p.diagonalExponent α η d i) / (m : ℝ) = p.meanExponent α η := by
  have hshift : (∑ i : Fin m, p.G0 (i - d)) = ∑ i, p.G0 i :=
    (Equiv.sum_comp (Equiv.subRight d) p.G0)
  simp only [diagonalExponent, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_neg_distrib, hshift, p.sum_dG0_eq_zero, mul_zero, add_zero,
    add_sub_cancel_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold meanExponent meanEa
  field_simp [(cycleLength_pos (m := m)).ne']

theorem denom_eq_diagonals {α η : ℝ} (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) :
    p.denom η = ∑ d : Fin m, Real.exp (-p.f * η) ^ d.val *
      ∑ i, Real.exp (p.diagonalExponent α η d i) := by
  rw [p.denom_eq_sum_exp, sum_diagonal]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  simp only [slopeX, p.cumElec_eq_dist hn, cyclicDist_sub, logTerm0, hn, hα, mul_one,
    diagonalExponent, dG0]
  congr 1
  ring

theorem geom_sum_drive {η : ℝ} (hη : 0 < η) :
    (∑ d : Fin m, Real.exp (-p.f * η) ^ d.val) =
      (1 - Real.exp (-(m : ℝ) * p.f * η)) / (1 - Real.exp (-p.f * η)) := by
  have hq : 0 < 1 - Real.exp (-p.f * η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos p.f_pos) hη))
  rw [← Finset.sum_range, eq_div_iff hq.ne', geom_sum_mul_neg, ← Real.exp_nat_mul]
  congr 2
  ring

def sabatierDenom (α η : ℝ) : ℝ :=
  (∑ d : Fin m, Real.exp (-p.f * η) ^ d.val) * ((m : ℝ) * Real.exp (p.meanExponent α η))

theorem sabatierDenom_pos (α η : ℝ) : 0 < p.sabatierDenom α η :=
  mul_pos (Finset.sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _) Finset.univ_nonempty)
    (mul_pos (cycleLength_pos (m := m)) (Real.exp_pos _))

theorem drive_pos {η : ℝ} (hη : 0 < η) :
    0 < 1 - Real.exp (-(m : ℝ) * p.f * η) := by
  apply sub_pos.mpr (Real.exp_lt_one_iff.mpr _)
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (cycleLength_pos (m := m))) p.f_pos) hη

theorem sabatierCeiling_eq_ratio {α η : ℝ} (hη : 0 < η) :
    p.sabatierCeiling α η =
      (1 - Real.exp (-(m : ℝ) * p.f * η)) / p.sabatierDenom α η := by
  have he : Real.exp (p.meanExponent α η) =
      p.geomMeanNu⁻¹ * (Real.exp (-p.β * p.meanEa))⁻¹ * (Real.exp (α * p.f * η))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, geomMeanNu, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, meanExponent]
    congr 1
    ring
  have hdrive : 1 - Real.exp (-p.f * η) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos p.f_pos) hη))).ne'
  have hnu : 0 < p.geomMeanNu := Real.exp_pos _
  rw [sabatierCeiling, sabatierDenom, p.geom_sum_drive hη, he]
  have hnum := (p.drive_pos hη).ne'
  have hEa := (Real.exp_pos (-p.β * p.meanEa)).ne'
  simp only [neg_mul] at hnum hdrive hEa ⊢
  field_simp [(cycleLength_pos (m := m)).ne', hnum, hdrive, hnu.ne', hEa,
    (Real.exp_pos (α * p.f * η)).ne']

theorem sabatierDenom_le {α η : ℝ} (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) : p.sabatierDenom α η ≤ p.denom η := by
  rw [sabatierDenom, p.denom_eq_diagonals hn hα, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
  simpa only [p.diagonalExponent_mean α η d] using
    exp_equal_weight_jensen (p.diagonalExponent α η d)

theorem sabatier_global_ceiling {α η : ℝ} (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η ≤ p.sabatierCeiling α η := by
  rw [p.flux_eq_exp_ratio, p.nTotal_eq_length hn, p.sabatierCeiling_eq_ratio hη]
  exact div_le_div_of_nonneg_left (p.drive_pos hη).le (p.sabatierDenom_pos α η)
    (p.sabatierDenom_le hn hα)

theorem sabatier_eq_iff_exponents {α η : ℝ} (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η = p.sabatierCeiling α η ↔
      ∀ d i, p.diagonalExponent α η d i = p.meanExponent α η := by
  have hj (d : Fin m) :
      (m : ℝ) * Real.exp (p.meanExponent α η) ≤ ∑ i, Real.exp (p.diagonalExponent α η d i) := by
    simpa only [p.diagonalExponent_mean] using exp_equal_weight_jensen (p.diagonalExponent α η d)
  rw [p.flux_eq_exp_ratio, p.nTotal_eq_length hn, p.sabatierCeiling_eq_ratio hη,
    div_eq_div_iff (p.denom_pos η).ne' (p.sabatierDenom_pos α η).ne',
    mul_right_inj' (p.drive_pos hη).ne', eq_comm (a := p.sabatierDenom α η),
    p.denom_eq_diagonals hn hα,
    sabatierDenom, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun d _ => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (sub_nonneg.mpr (hj d)))]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, pow_ne_zero _ (Real.exp_pos _).ne',
    false_or, sub_eq_zero]
  constructor
  · intro h d i
    have hc := (exp_equal_weight_jensen_eq_iff (p.diagonalExponent α η d)).mp
      (by simpa only [p.diagonalExponent_mean] using (h d).symm)
    rw [← p.diagonalExponent_mean α η d]
    simp_rw [hc _ i]
    simp [(cycleLength_pos (m := m)).ne']
  · intro h d
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem activation_eq_iff (i j : Fin m) :
    -Real.log (p.ν i) + p.β * p.Ea i = -Real.log (p.ν j) + p.β * p.Ea j ↔
     p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j) := by
  rw [← neg_inj, ← Real.exp_injective.eq_iff]
  simp only [neg_add, neg_neg, Real.exp_add, Real.exp_log (p.ν_pos _), neg_mul]

theorem optimal_exponents {α η : ℝ}
    (hG : ∀ i j : Fin m, p.G0 i = p.G0 j)
    (hk : ∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j))
    (d i : Fin m) : p.diagonalExponent α η d i = p.meanExponent α η := by
  rw [← p.diagonalExponent_mean α η d]
  have h (j : Fin m) : p.diagonalExponent α η d j = p.diagonalExponent α η d i := by
    simp only [diagonalExponent, dG0, hG (j + 1) j, hG (i + 1) i, hG (j - d) j, hG (i - d) i,
      sub_self, mul_zero, add_zero, add_sub_cancel_right]
    linarith only [(p.activation_eq_iff j i).mpr (hk j i)]
  simp_rw [h]
  simp [(cycleLength_pos (m := m)).ne']

theorem sabatier_global_ceiling_eq_iff_m1 [Subsingleton (Fin m)] {α η : ℝ}
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η = p.sabatierCeiling α η :=
  (p.sabatier_eq_iff_exponents hn hα hη).mpr
    (p.optimal_exponents (fun i j => congrArg p.G0 (Subsingleton.elim i j))
      (fun i j => congrArg (fun k => p.ν k * Real.exp (-p.β * p.Ea k)) (Subsingleton.elim i j)))

theorem sabatier_global_ceiling_eq_iff {α η : ℝ} (_hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η = p.sabatierCeiling α η ↔
      (∀ i j : Fin m, p.G0 i = p.G0 j) ∧
      (∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j)) := by
  rw [p.sabatier_eq_iff_exponents hn hα hη]
  refine ⟨fun h => ?_, fun h => p.optimal_exponents h.1 h.2⟩
  have hprev (i : Fin m) : p.G0 i = p.G0 (i - 1) := by
    have he : p.diagonalExponent α η 0 i = p.diagonalExponent α η 1 i := (h 0 i).trans (h 1 i).symm
    simp only [diagonalExponent, sub_zero, add_sub_cancel_right] at he
    have hz : p.β * (p.G0 i - p.G0 (i - 1)) = 0 := by linear_combination -he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left p.β_pos.ne')
  have hsucc (i : Fin m) : p.G0 (i + 1) = p.G0 i := by simpa using hprev (i + 1)
  have hG (i j : Fin m) : p.G0 i = p.G0 j := by
    have hstep (d : ℕ) : p.G0 (j + (d : Fin m)) = p.G0 j := by
      induction d with
      | zero => simp
      | succ d ih => rw [Nat.cast_succ, ← add_assoc, hsucc, ih]
    simpa using hstep (i - j).val
  refine ⟨hG, fun i j => (p.activation_eq_iff i j).mp ?_⟩
  have he := (h 0 i).trans (h 0 j).symm
  simp only [diagonalExponent, sub_zero, add_sub_cancel_right, dG0, hsucc, sub_self,
    mul_zero, add_zero] at he
  linarith only [he]

def maxChristiansenTerm (η : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin m × Fin m =>
    christiansenTerm (p.kFwd η) (p.kRev η) ij.1 ij.2)

def singleTermFlux (η : ℝ) : ℝ :=
  (1 - Real.exp (-p.nTotal * p.f * η)) / p.maxChristiansenTerm η

theorem term_le_maxChristiansenTerm (η : ℝ) (i j : Fin m) :
    christiansenTerm (p.kFwd η) (p.kRev η) i j ≤ p.maxChristiansenTerm η :=
  Finset.le_sup' (fun ij : Fin m × Fin m =>
    christiansenTerm (p.kFwd η) (p.kRev η) ij.1 ij.2) (Finset.mem_univ (i, j))

theorem maxChristiansenTerm_pos (η : ℝ) : 0 < p.maxChristiansenTerm η :=
  (christiansenTerm_pos (p.kFwd_pos η) (p.kRev_pos η) 0 0).trans_le
    (p.term_le_maxChristiansenTerm η 0 0)

theorem singleTermFlux_div_flux {η : ℝ} (hη : 0 < η) :
    p.singleTermFlux η / p.flux η = p.denom η / p.maxChristiansenTerm η := by
  have h : 1 - Real.exp (-p.nTotal * p.f * η) ≠ 0 := by
    apply (ne_of_gt (a := 1 - Real.exp (-p.nTotal * p.f * η)))
    apply sub_pos.mpr (Real.exp_lt_one_iff.mpr _)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (neg_neg_of_pos p.n_total_pos) p.f_pos) hη
  rw [singleTermFlux, p.flux_eq_exp_ratio]
  simp only [neg_mul] at h ⊢
  field_simp [h, (p.denom_pos η).ne', (p.maxChristiansenTerm_pos η).ne']

theorem sabatier_single_term_ratio {α η : ℝ}
    (hG : ∀ i j : Fin m, p.G0 i = p.G0 j)
    (hk : ∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j))
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.singleTermFlux η / p.flux η =
      (m : ℝ) * (1 - Real.exp (-(m : ℝ) * p.f * η)) / (1 - Real.exp (-p.f * η)) := by
  have hexp (i j : Fin m) :
      christiansenTerm (p.kFwd η) (p.kRev η) i j =
        Real.exp (-p.f * η) ^ cyclicDist j i * Real.exp (p.meanExponent α η) := by
    rw [← p.optimal_exponents hG hk (i - j) i, ← Real.exp_nat_mul, ← Real.exp_add,
      p.christiansenTerm_eq_exp]
    simp only [slopeX, p.cumElec_eq_dist hn, hα, hn, mul_one, logTerm0,
      diagonalExponent, dG0, sub_sub_cancel]
    congr 1
    ring
  have hmax : p.maxChristiansenTerm η = Real.exp (p.meanExponent α η) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ij _ => ?_
      rw [hexp]
      apply mul_le_of_le_one_left (Real.exp_pos _).le
      exact pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr p.f_pos.le) hη.le))
    · simpa only [hexp, cyclicDist_self, pow_zero, one_mul] using
        p.term_le_maxChristiansenTerm η 0 0
  have hd := (p.sabatier_eq_iff_exponents hn hα hη).mpr (p.optimal_exponents hG hk)
  rw [p.flux_eq_exp_ratio, p.nTotal_eq_length hn, p.sabatierCeiling_eq_ratio hη,
    div_eq_div_iff (p.denom_pos η).ne' (p.sabatierDenom_pos α η).ne',
    mul_right_inj' (p.drive_pos hη).ne'] at hd
  rw [p.singleTermFlux_div_flux hη, hmax, ← hd, sabatierDenom, p.geom_sum_drive hη]
  field_simp [(Real.exp_pos (p.meanExponent α η)).ne']

theorem sabatier_single_term_ratio_bounds {α η : ℝ} (hm : 2 ≤ m)
    (hG : ∀ i j : Fin m, p.G0 i = p.G0 j)
    (hk : ∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j))
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    (m : ℝ) < p.singleTermFlux η / p.flux η ∧
      p.singleTermFlux η / p.flux η < (m : ℝ) ^ 2 := by
  rw [p.sabatier_single_term_ratio hG hk hn hα hη, mul_div_assoc, ← p.geom_sum_drive hη,
    pow_two]
  have hq : Real.exp (-p.f * η) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos p.f_pos) hη)
  let one : Fin m := ⟨1, hm⟩
  constructor
  · conv_lhs => rw [← mul_one (m : ℝ)]
    apply mul_lt_mul_of_pos_left _ (cycleLength_pos (m := m))
    classical
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin m))]
    have hp : 0 < ∑ d ∈ Finset.univ.erase (0 : Fin m), Real.exp (-p.f * η) ^ d.val := by
      apply Finset.sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _)
      exact ⟨one, Finset.mem_erase.mpr ⟨fun h => by simpa [one] using congrArg Fin.val h,
        Finset.mem_univ _⟩⟩
    simpa using add_lt_add_right hp 1
  · apply mul_lt_mul_of_pos_left _ (cycleLength_pos (m := m))
    have hsum : (∑ d : Fin m, Real.exp (-p.f * η) ^ d.val) < ∑ _ : Fin m, (1 : ℝ) := by
      apply Finset.sum_lt_sum (fun i _ => pow_le_one₀ (Real.exp_pos _).le hq.le)
      exact ⟨one, Finset.mem_univ _, by simpa [one] using hq⟩
    simpa using hsum

def harmonicMean (a : Fin m → ℝ) : ℝ :=
  ((∑ i, (a i)⁻¹) / (m : ℝ))⁻¹

def harmonicWeight (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  harmonicMean a / ((m : ℝ) * a i)

def harmonicAlpha : ℝ := harmonicMean p.α

def harmonicWeightFwd (i : Fin m) : ℝ := harmonicWeight p.α i

def harmonicCompAlpha : ℝ := harmonicMean (fun i => 1 - p.α i)

def harmonicWeightRev (i : Fin m) : ℝ := harmonicWeight (fun i => 1 - p.α i) i

def hetPrefactor (w : Fin m → ℝ) : ℝ :=
  Real.exp (∑ i, w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i))

def hetPrefactorFwd : ℝ := p.hetPrefactor p.harmonicWeightFwd

def hetPrefactorRev : ℝ := p.hetPrefactor p.harmonicWeightRev

omit [NeZero m] in
theorem harmonicWeight_mul (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (i : Fin m) :
    harmonicWeight a i * a i = harmonicMean a / (m : ℝ) := by
  rw [harmonicWeight, ← div_div, div_mul_cancel₀ _ (ha i).ne']

theorem harmonic_diagonal_le (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∑ i, b i = 0) (s k η : ℝ) :
    p.hetPrefactor (harmonicWeight a) * Real.exp (-(s + k * harmonicMean a) * p.f * η) ≤
      ∑ i, Real.exp (-Real.log (p.ν i) + p.β * p.Ea i + a i * b i -
        (s + k * a i) * p.f * η) := by
  let w := harmonicWeight a
  have hm : 0 < (m : ℝ) := cycleLength_pos
  have hinv : 0 < ∑ i, (a i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
  have hw (i : Fin m) : 0 < w i :=
    div_pos (inv_pos.mpr (div_pos hinv hm)) (mul_pos hm (ha i))
  have hmul (i : Fin m) : w i * a i = harmonicMean a / (m : ℝ) :=
    harmonicWeight_mul a ha i
  have hsum : ∑ i, w i = 1 := by
    have hd (i : Fin m) : w i = (∑ j, (a j)⁻¹)⁻¹ * (a i)⁻¹ := by
      dsimp [w, harmonicWeight, harmonicMean]
      field_simp [hm.ne', (ha i).ne', hinv.ne']
    simp_rw [hd]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hinv.ne']
  have henergy : ∑ i, w i * (a i * b i) = 0 := by
    simp_rw [← mul_assoc, hmul, ← Finset.mul_sum, hb, mul_zero]
  have hslope : (∑ i, w i * (s + k * a i)) = s + k * harmonicMean a := by
    have h (i : Fin m) : w i * (s + k * a i) = w i * s + k * (harmonicMean a / (m : ℝ)) := by
      rw [mul_add, mul_left_comm, hmul]
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm.ne']
  let exponent (i : Fin m) := -Real.log (w i * p.ν i) + p.β * p.Ea i + a i * b i -
    (s + k * a i) * p.f * η
  have hj := exp_weighted_jensen w exponent hw hsum
  have hleft : (∑ i, w i * exponent i) =
      (∑ i, w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i)) -
        (s + k * harmonicMean a) * p.f * η := by
    calc
      (∑ i, w i * exponent i) = ∑ i,
          (w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i) + w i * (a i * b i) -
            (w i * (s + k * a i)) * p.f * η) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [exponent]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, henergy, add_zero,
          ← Finset.sum_mul, ← Finset.sum_mul, hslope]
  rw [hleft, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul, ← neg_mul] at hj
  refine hj.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show exponent i = (-Real.log (p.ν i) + p.β * p.Ea i + a i * b i -
      (s + k * a i) * p.f * η) - Real.log (w i) by
        dsimp [exponent]
        rw [Real.log_mul (hw i).ne' (p.ν_pos i).ne']
        ring,
    Real.exp_sub, Real.exp_log (hw i), mul_div_cancel₀ _ (hw i).ne']

theorem het_fwd_le_diagonal (η : ℝ) (hn : ∀ i, p.n i = 1) (hα : ∀ i, 0 < p.α i) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) ≤
      ∑ i, Real.exp (p.logTerm0 i i - p.slopeX i i * p.f * η) := by
  have hb : ∑ i, p.β * p.dG0 i = 0 := by rw [← Finset.mul_sum, p.sum_dG0_eq_zero, mul_zero]
  have h := p.harmonic_diagonal_le p.α (fun i => p.β * p.dG0 i) hα hb 0 1 η
  change p.hetPrefactor (harmonicWeight p.α) * Real.exp (-harmonicMean p.α * p.f * η) ≤ _
  simp only [zero_add, one_mul] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  simp only [slopeX, cumElec_self, hn, mul_one, zero_add, logTerm0, dG0]
  congr 1
  ring

theorem het_rev_le_diagonal (η : ℝ) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i < 1) :
    p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η) ≤
      ∑ i, Real.exp (p.logTerm0 i (i + 1) - p.slopeX i (i + 1) * p.f * η) := by
  have hb : ∑ i, -p.β * p.dG0 i = 0 := by rw [← Finset.mul_sum, p.sum_dG0_eq_zero, mul_zero]
  have h := p.harmonic_diagonal_le (fun i => 1 - p.α i) (fun i => -p.β * p.dG0 i)
    (fun i => sub_pos.mpr (hα i)) hb (m : ℝ) (-1) η
  have hdist (i : Fin m) : cyclicDist (i + 1) i = m - 1 := by
    rw [cyclicDist, sub_add_eq_sub_sub, sub_self, zero_sub]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    simp
  change p.hetPrefactor (harmonicWeight (fun i => 1 - p.α i)) *
    Real.exp (-((m : ℝ) - harmonicMean (fun i => 1 - p.α i)) * p.f * η) ≤ _
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  simp only [slopeX, p.cumElec_eq_dist hn, hdist,
    Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne m)), Nat.cast_one, hn, mul_one, logTerm0, dG0]
  congr 1
  ring

theorem sabatier_het_denom_lower {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) +
      p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η) ≤ p.denom η := by
  classical
  have hne : (0 : Fin m) ≠ -1 := by
    intro h
    have h' := congrArg Neg.neg h
    have hv := congrArg Fin.val (by simpa using h' : (0 : Fin m) = 1)
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
    omega
  let diagonal (d : Fin m) := ∑ i, Real.exp (p.logTerm0 i (i - d) - p.slopeX i (i - d) * p.f * η)
  have hsum : diagonal 0 + diagonal (-1) ≤ ∑ d, diagonal d := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := diagonal)
      (Finset.subset_univ ({0, -1} : Finset (Fin m)))
      (fun d _ _ => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
    simpa [Finset.sum_insert, hne] using h
  rw [p.denom_eq_sum_exp, sum_diagonal]
  refine (add_le_add (p.het_fwd_le_diagonal η hn (fun i => (hα i).1))
    (p.het_rev_le_diagonal η hn (fun i => (hα i).2))).trans ?_
  simpa only [diagonal, sub_zero, sub_neg_eq_add] using hsum

theorem sabatier_het_global_ceiling {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < η) :
    p.flux η ≤ (1 - Real.exp (-(m : ℝ) * p.f * η)) /
      (p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) +
        p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η)) := by
  rw [p.flux_eq_exp_ratio, p.nTotal_eq_length hn]
  exact div_le_div_of_nonneg_left (p.drive_pos hη).le
    (add_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)))
    (p.sabatier_het_denom_lower hm hn hα)

theorem sabatier_het_fwd_ceiling_strict {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < η) :
    p.flux η < (1 - Real.exp (-(m : ℝ) * p.f * η)) / p.hetPrefactorFwd *
      Real.exp (p.harmonicAlpha * p.f * η) := by
  refine (p.sabatier_het_global_ceiling hm hn hα hη).trans_lt ?_
  rw [show Real.exp (p.harmonicAlpha * p.f * η) =
    (Real.exp (-(p.harmonicAlpha * p.f * η)))⁻¹ by rw [← Real.exp_neg, neg_neg],
    ← div_eq_mul_inv, div_div]
  have hf : 0 < p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hr : 0 < p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [show -(p.harmonicAlpha * p.f * η) = -p.harmonicAlpha * p.f * η by ring]
  exact div_lt_div_of_pos_left (p.drive_pos hη) hf (lt_add_of_pos_right _ hr)

abbrev term (η : ℝ) (i j : Fin m) : ℝ :=
  christiansenTerm (p.kFwd η) (p.kRev η) i j

theorem term_pos (η : ℝ) (i j : Fin m) : 0 < p.term η i j :=
  christiansenTerm_pos (p.kFwd_pos η) (p.kRev_pos η) i j

theorem denom_eq_sum_pairs (η : ℝ) :
    p.denom η = ∑ ij : Fin m × Fin m, p.term η ij.1 ij.2 := by
  rw [Fintype.sum_prod_type]
  simp only [denom, christiansenDenom, christiansenWeight, term]
  exact Finset.sum_comm

theorem sum_terms_lt_denom (η : ℝ) {s : Finset (Fin m × Fin m)}
    (hs : s ⊂ Finset.univ) :
    (∑ ij ∈ s, p.term η ij.1 ij.2) < p.denom η := by
  rw [p.denom_eq_sum_pairs]
  classical
  have hdiff : (Finset.univ \ s).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt hs)
  have hpos := Finset.sum_pos (s := Finset.univ \ s)
    (fun ij _ => p.term_pos η ij.1 ij.2) hdiff
  rw [← Finset.sum_sdiff hs.le]
  exact lt_add_of_pos_left _ hpos


end UnicyclicECatParams

end
end FormalChemResearch.ElectrocatalysisLimits
