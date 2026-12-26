module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part II: general-n heterogeneous transfer-coefficient harmonic ceilings.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part2EnvelopeOrbit

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open scoped BigOperators Fin.NatCast
open Chemlib.Electrochemistry

noncomputable section

/-- Cumulative electron count along the reverse path from `i + 1` back to `i`:
`cumElec (i + 1) i = nTotal - n i`. -/
theorem cumElec_succ_eq {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (i : Fin m) :
    p.cumElec (i + 1) i = p.nTotal - p.n i := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hm1 : m = 1
  · subst hm1
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [UnicyclicECatParams.cumElec, UnicyclicECatParams.nTotal]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn0 : n ≠ 0 := by intro h; apply hm1; subst h; rfl
    unfold UnicyclicECatParams.cumElec UnicyclicECatParams.nTotal
    have hdist : cyclicDist (i + 1) i = n := by
      rw [cyclicDist]
      have hsub : i - (i + 1) = (-1 : Fin (n + 1)) := by abel
      rw [hsub, Fin.coe_neg_one]
    rw [hdist]
    let f : ℕ → ℝ := fun k => p.n ((i + 1) + (k : Fin (n + 1)))
    have hrange : (∑ r : Fin n, p.n ((i + 1) + (r.val : Fin (n + 1)))) =
        ∑ k ∈ Finset.range n, f k := Fin.sum_univ_eq_sum_range f n
    rw [hrange]
    have htotal : (∑ k ∈ Finset.range (n + 1), f k) = ∑ x, p.n x := by
      rw [Finset.sum_range]
      have hfun : (fun x : Fin (n + 1) => f (x : ℕ)) =
          fun x : Fin (n + 1) => p.n ((i + 1) + x) := by
        funext x
        simp [f]
      rw [hfun]
      exact Equiv.sum_comp (Equiv.addLeft (i + 1)) p.n
    rw [Finset.sum_range_succ] at htotal
    have hlast : f n = p.n i := by
      dsimp [f]
      congr 1
      have h : (n : Fin (n + 1)) = (-1 : Fin (n + 1)) := by
        ext
        rw [Fin.coe_neg_one]
        simp
      rw [h]
      abel
    rw [hlast] at htotal
    linarith

/-! ### General-n heterogeneous-α harmonic ceiling -/

def maxElectronNumber {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p.n

def minElectronNumber {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p.n

theorem le_maxElectronNumber {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (i : Fin m) :
    p.n i ≤ maxElectronNumber p :=
  Finset.le_sup' (fun i => p.n i) (Finset.mem_univ i)

theorem minElectronNumber_le {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (i : Fin m) :
    minElectronNumber p ≤ p.n i :=
  Finset.inf'_le (fun i => p.n i) (Finset.mem_univ i)

def harmonicMeanDyn {m : ℕ} [NeZero m] (a : Fin m → ℝ) : ℝ :=
  ((∑ i, (a i)⁻¹) / (m : ℝ))⁻¹

def harmonicWeightDyn {m : ℕ} [NeZero m] (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  harmonicMeanDyn a / ((m : ℝ) * a i)

def hetPrefactorDyn {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (w : Fin m → ℝ) : ℝ :=
  Real.exp (∑ i, w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i))

theorem harmonicWeightDyn_mul {m : ℕ} [NeZero m] (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (i : Fin m) :
    harmonicWeightDyn a i * a i = harmonicMeanDyn a / (m : ℝ) := by
  unfold harmonicWeightDyn
  rw [← div_div, div_mul_cancel₀ _ (ha i).ne']

theorem harmonic_diagonal_le_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hb : ∑ i, b i = 0) (s k η : ℝ) :
    hetPrefactorDyn p (harmonicWeightDyn a) *
        Real.exp (-(s + k * harmonicMeanDyn a) * p.f * η) ≤
      ∑ i, Real.exp (-Real.log (p.ν i) + p.β * p.Ea i + a i * b i - (s + k * a i) * p.f * η) := by
  let w := harmonicWeightDyn a
  have hm : 0 < (m : ℝ) := cycleLength_pos
  have hinv : 0 < ∑ i, (a i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
  have hw (i : Fin m) : 0 < w i :=
    div_pos (inv_pos.mpr (div_pos hinv hm)) (mul_pos hm (ha i))
  have hmul (i : Fin m) : w i * a i = harmonicMeanDyn a / (m : ℝ) :=
    harmonicWeightDyn_mul a ha i
  have hsum : ∑ i, w i = 1 := by
    have hd (i : Fin m) : w i = (∑ j, (a j)⁻¹)⁻¹ * (a i)⁻¹ := by
      dsimp [w, harmonicWeightDyn, harmonicMeanDyn]
      field_simp [hm.ne', (ha i).ne', hinv.ne']
    simp_rw [hd]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hinv.ne']
  have henergy : ∑ i, w i * (a i * b i) = 0 := by
    simp_rw [← mul_assoc, hmul, ← Finset.mul_sum, hb, mul_zero]
  have hslope : (∑ i, w i * (s + k * a i)) = s + k * harmonicMeanDyn a := by
    have h (i : Fin m) : w i * (s + k * a i) = w i * s + k * (harmonicMeanDyn a / (m : ℝ)) := by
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
        (s + k * harmonicMeanDyn a) * p.f * η := by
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

theorem het_fwd_le_diagonal_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) (_hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 < p.α i) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) ≤
      ∑ i, Real.exp (p.logTerm0 i i - p.slopeX i i * p.f * η) := by
  have hb : ∑ i, p.β * p.dG0 i = 0 := by rw [← Finset.mul_sum, p.sum_dG0_eq_zero, mul_zero]
  have h := harmonic_diagonal_le_gen p p.α (fun i => p.β * p.dG0 i) hα hb 0
    (maxElectronNumber p) η
  have hpref : hetPrefactorDyn p (harmonicWeightDyn p.α) = p.hetPrefactorFwd := rfl
  have hharm : harmonicMeanDyn p.α = p.harmonicAlpha := rfl
  rw [hpref, hharm] at h
  have hL : p.hetPrefactorFwd * Real.exp (-(0 + maxElectronNumber p * p.harmonicAlpha) * p.f * η) =
      p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) := by
    congr 2; ring
  rw [hL] at h
  refine h.trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  apply Real.exp_le_exp.mpr
  have hactual : p.logTerm0 i i - p.slopeX i i * p.f * η =
      -Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        p.α i * p.n i * p.f * η := by
    simp only [UnicyclicECatParams.logTerm0, UnicyclicECatParams.slopeX,
      UnicyclicECatParams.cumElec_self, UnicyclicECatParams.dG0, zero_add]
    ring
  have hle : -Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        (0 + maxElectronNumber p * p.α i) * p.f * η ≤
      -Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        p.α i * p.n i * p.f * η := by
    have hnonneg : 0 ≤ (maxElectronNumber p - p.n i) * p.α i * p.f * η :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_maxElectronNumber p i))
        (hα i).le) p.f_pos.le) hη.le
    have hdiff : (-Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        p.α i * p.n i * p.f * η) -
        (-Real.log (p.ν i) + p.β * p.Ea i + p.α i * (p.β * p.dG0 i) -
        (0 + maxElectronNumber p * p.α i) * p.f * η) =
        (maxElectronNumber p - p.n i) * p.α i * p.f * η := by ring
    linarith
  rw [hactual]
  exact hle

theorem het_rev_le_diagonal_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) (_hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, p.α i < 1) :
    p.hetPrefactorRev *
        Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η) ≤
      ∑ i, Real.exp (p.logTerm0 i (i + 1) - p.slopeX i (i + 1) * p.f * η) := by
  have ha : ∀ i, 0 < 1 - p.α i := fun i => sub_pos.mpr (hα i)
  have hb : ∑ i, -p.β * p.dG0 i = 0 := by rw [← Finset.mul_sum, p.sum_dG0_eq_zero, mul_zero]
  have h := harmonic_diagonal_le_gen p (fun i => 1 - p.α i) (fun i => -p.β * p.dG0 i)
    ha hb p.nTotal (-minElectronNumber p) η
  have hpref : hetPrefactorDyn p (harmonicWeightDyn (fun i => 1 - p.α i)) =
      p.hetPrefactorRev := rfl
  have hharm : harmonicMeanDyn (fun i => 1 - p.α i) = p.harmonicCompAlpha := rfl
  rw [hpref, hharm] at h
  have hconv : p.hetPrefactorRev *
      Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η) =
      p.hetPrefactorRev *
        Real.exp (-(p.nTotal + (-minElectronNumber p) * p.harmonicCompAlpha) * p.f * η) := by
    congr 2; ring
  rw [hconv]
  refine h.trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  apply Real.exp_le_exp.mpr
  have hcum := cumElec_succ_eq p i
  have hactual : p.logTerm0 i (i + 1) - p.slopeX i (i + 1) * p.f * η =
      -Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal - (1 - p.α i) * p.n i) * p.f * η := by
    simp only [UnicyclicECatParams.logTerm0, UnicyclicECatParams.slopeX, hcum,
      UnicyclicECatParams.dG0]
    ring
  have hle : -Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal + (-minElectronNumber p) * (1 - p.α i)) * p.f * η ≤
      -Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal - (1 - p.α i) * p.n i) * p.f * η := by
    have hnonneg : 0 ≤ (p.n i - minElectronNumber p) * (1 - p.α i) * p.f * η :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (minElectronNumber_le p i))
        (ha i).le) p.f_pos.le) hη.le
    have hdiff : (-Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal - (1 - p.α i) * p.n i) * p.f * η) -
        (-Real.log (p.ν i) + p.β * p.Ea i + (1 - p.α i) * (-p.β * p.dG0 i) -
        (p.nTotal + (-minElectronNumber p) * (1 - p.α i)) * p.f * η) =
        (p.n i - minElectronNumber p) * (1 - p.α i) * p.f * η := by ring
    linarith
  rw [hactual]
  exact hle

def hetCeilingGen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (η : ℝ) : ℝ :=
  (1 - Real.exp (-p.nTotal * p.f * η)) /
    (p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) +
      p.hetPrefactorRev *
        Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η))

theorem sabatier_het_denom_lower_gen {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) (hm : 2 ≤ m) (hn : ∀ i, 0 ≤ p.n i)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) +
      p.hetPrefactorRev *
        Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η) ≤
      p.denom η := by
  classical
  have hne : (0 : Fin m) ≠ -1 := by
    intro h
    have h' := congrArg Neg.neg h
    have hv := congrArg Fin.val (by simpa using h' : (0 : Fin m) = 1)
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
    omega
  let diagonal (d : Fin m) :=
    ∑ i, Real.exp (p.logTerm0 i (i - d) - p.slopeX i (i - d) * p.f * η)
  have hsum : diagonal 0 + diagonal (-1) ≤ ∑ d, diagonal d := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := diagonal)
      (Finset.subset_univ ({0, -1} : Finset (Fin m)))
      (fun d _ _ => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
    simpa [Finset.sum_insert, hne] using h
  rw [p.denom_eq_sum_exp, sum_diagonal]
  refine (add_le_add ?_ ?_).trans hsum
  · simpa only [diagonal, sub_zero] using
      het_fwd_le_diagonal_gen p hη hn (fun i => (hα i).1)
  · simpa only [diagonal, sub_neg_eq_add] using
      het_rev_le_diagonal_gen p hη hn (fun i => (hα i).2)

theorem sabatier_het_global_ceiling_general_n {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {η : ℝ} (hm : 2 ≤ m)
    (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < η) :
    p.flux η ≤ hetCeilingGen p η := by
  have hdrive : 0 < 1 - Real.exp (-p.nTotal * p.f * η) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hneg : -p.nTotal * p.f * η < 0 := by
      rw [show -p.nTotal * p.f * η = -(p.nTotal * p.f * η) by ring]
      exact neg_lt_zero.mpr (mul_pos (mul_pos p.n_total_pos p.f_pos) hη)
    exact hneg
  have hdenpos :
      0 < p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * maxElectronNumber p * p.f * η) +
        p.hetPrefactorRev *
          Real.exp (-(p.nTotal - minElectronNumber p * p.harmonicCompAlpha) * p.f * η) :=
    add_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  rw [p.flux_eq_exp_ratio, hetCeilingGen]
  exact div_le_div_of_nonneg_left hdrive.le hdenpos
    (sabatier_het_denom_lower_gen p hη hm hn hα)

theorem pure_potential_pulsing_nogo_general_n_het {m : ℕ} [NeZero m]
    (p : UnicyclicECatParams m) {ηmax : ℝ} (hm : 2 ≤ m)
    (hn : ∀ i, 0 ≤ p.n i) (hntot : 0 < ∑ i, p.n i)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < ηmax)
    {μ : Fin m → ℝ} {J : ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hJ : ∀ i, J ≤ p.kFwd ηmax i * μ i - p.kRev ηmax i * μ (i + 1)) :
    J ≤ p.flux ηmax ∧ J ≤ hetCeilingGen p ηmax := by
  have hα0 : ∀ i, 0 ≤ p.α i ∧ p.α i ≤ 1 := fun i => ⟨(hα i).1.le, (hα i).2.le⟩
  have h1 := pure_potential_pulsing_nogo_general_n p hn hntot hα0 hη hμ0 hsum hJ
  refine ⟨h1, h1.trans ?_⟩
  exact sabatier_het_global_ceiling_general_n p hm hn hα hη

theorem hetCeilingGen_of_n_eq_one {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1) (η : ℝ) :
    hetCeilingGen p η =
      (1 - Real.exp (-(m : ℝ) * p.f * η)) /
        (p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) +
         p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η)) := by
  have htot : p.nTotal = (m : ℝ) := by simp [UnicyclicECatParams.nTotal, hn]
  have hmax : maxElectronNumber p = 1 := by
    unfold maxElectronNumber
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      simp [hn i]
    · -- 1 ≤ max: univ nonempty pick some i
      obtain ⟨i⟩ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega : 0 < m)
      have h := le_maxElectronNumber p i
      simp [hn i] at h
      exact h
  have hmin : minElectronNumber p = 1 := by
    unfold minElectronNumber
    apply le_antisymm
    · obtain ⟨i⟩ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega : 0 < m)
      have h := minElectronNumber_le p i
      simp [hn i] at h
      exact h
    · apply Finset.le_inf'
      intro i _
      simp [hn i]
  rw [hetCeilingGen, htot, hmax, hmin]
  simp only [mul_one, one_mul]

end

end FormalChemResearch.ElectrocatalysisLimits
