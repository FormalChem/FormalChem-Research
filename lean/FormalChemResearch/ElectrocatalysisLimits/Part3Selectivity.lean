module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: parallel-pathway selectivity slope box and curvature escape.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part1TafelParallel
public import FormalChem.Composition.MultiPointFalsification
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open scoped BigOperators Fin.NatCast
open FormalChemResearch.ElectrocatalysisLimits

noncomputable section

/-! ### Logarithmic slope of a selectivity ratio -/

/-- **C2, selectivity slope identity.** If `J_A` and `J_B` are strictly positive
currents with logarithmic derivatives `a_A` and `a_B` at `η`, then
`d/dη log (J_A / J_B) = a_A - a_B`. -/
theorem hasDerivAt_log_ratio_eq {J_A J_B : ℝ → ℝ} {aA aB η : ℝ}
    (hA : HasDerivAt J_A (J_A η * aA) η)
    (hB : HasDerivAt J_B (J_B η * aB) η)
    (hpA : 0 < J_A η) (hpB : 0 < J_B η) :
    HasDerivAt (fun t => Real.log (J_A t / J_B t)) (aA - aB) η := by
  have hlogA := hA.log hpA.ne'
  have hlogA' : HasDerivAt (fun t => Real.log (J_A t)) aA η := by
    convert hlogA using 1
    field_simp
  have hlogB := hB.log hpB.ne'
  have hlogB' : HasDerivAt (fun t => Real.log (J_B t)) aB η := by
    convert hlogB using 1
    field_simp
  have hsub := hlogA'.sub hlogB'
  refine hsub.congr_of_eventuallyEq ?_
  have hevA : ∀ᶠ t in nhds η, 0 < J_A t :=
    hA.continuousAt.eventually (Ioi_mem_nhds hpA)
  have hevB : ∀ᶠ t in nhds η, 0 < J_B t :=
    hB.continuousAt.eventually (Ioi_mem_nhds hpB)
  filter_upwards [hevA, hevB] with t htA htB
  exact Real.log_div htA.ne' htB.ne'

/-- **C2, selectivity slope as a derivative.** -/
theorem selectivity_slope_eq {J_A J_B : ℝ → ℝ} {aA aB η : ℝ}
    (hA : HasDerivAt J_A (J_A η * aA) η)
    (hB : HasDerivAt J_B (J_B η * aB) η)
    (hpA : 0 < J_A η) (hpB : 0 < J_B η) :
    deriv (fun t => Real.log (J_A t / J_B t)) η = aA - aB :=
  (hasDerivAt_log_ratio_eq hA hB hpA hpB).deriv

/-! ### Unit-electron envelope of the unicyclic apparent transfer coefficient -/

theorem nTotal_eq_card_of_unit {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) : p.nTotal = (m : ℝ) := by
  unfold UnicyclicECatParams.nTotal
  simp [hn]

/-- Apparent transfer coefficient envelope for unit electron counts, obtained by
adding the Nernst term to `alphaTilde_envelope_unit_n`. -/
theorem alphaApp_envelope_unit_n {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {αMin αMax η : ℝ} (hη : 0 < η) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) :
    αMin + (m : ℝ) / (Real.exp ((m : ℝ) * p.f * η) - 1) ≤ p.alphaApp η ∧
      p.alphaApp η ≤ ((m - 1 : ℕ) : ℝ) + αMax +
        (m : ℝ) / (Real.exp ((m : ℝ) * p.f * η) - 1) := by
  have henv := p.alphaTilde_envelope_unit_n η hn hα
  have hnt : p.nTotal = (m : ℝ) := nTotal_eq_card_of_unit p hn
  have htern : 0 ≤ p.nTotal / (Real.exp (p.nTotal * p.f * η) - 1) :=
    (p.nernstTerm_pos hη).le
  unfold UnicyclicECatParams.alphaApp
  rw [hnt]
  constructor
  · linarith [henv.1]
  · linarith [henv.2]

/-! ### General nonnegative electron counts -/

/-- Minimum electron count of the cycle. -/
def nMin {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p.n

theorem nMin_le {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (i : Fin m) :
    nMin p ≤ p.n i := Finset.inf'_le p.n (Finset.mem_univ i)

theorem nMin_nonneg {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, 0 ≤ p.n i) : 0 ≤ nMin p :=
  Finset.le_inf' Finset.univ_nonempty p.n (fun i _ => hn i)

theorem cumElec_nonneg {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, 0 ≤ p.n i) (j i : Fin m) : 0 ≤ p.cumElec j i := by
  unfold UnicyclicECatParams.cumElec
  exact Finset.sum_nonneg fun r _ => hn _

/-- The cumulative electron count from `j` to `i`, plus the electron count of
step `i`, never exceeds the total electron count of the cycle. -/
theorem cumElec_add_le_nTotal {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, 0 ≤ p.n i) (j i : Fin m) :
    p.cumElec j i + p.n i ≤ p.nTotal := by
  classical
  set d : ℕ := (i - j).val with hd_def
  have hd_lt : d < m := (i - j).isLt
  have htrans : (∑ r : Fin m, p.n (j + r)) = p.nTotal := by
    have h := Equiv.sum_comp (Equiv.addLeft j) p.n
    have h' : (∑ i : Fin m, p.n i) = p.nTotal := rfl
    rw [← h']
    simpa using h
  have hrange : (∑ r : Fin m, p.n (j + r))
      = ∑ r ∈ Finset.range m, p.n (j + (r : Fin m)) := by
    calc (∑ r : Fin m, p.n (j + r))
        = ∑ r : Fin m, p.n (j + ((r.val : ℕ) : Fin m)) := by
            apply Finset.sum_congr rfl; intro r _; rw [Fin.cast_val_eq_self]
      _ = ∑ r ∈ Finset.range m, p.n (j + (r : Fin m)) :=
            Fin.sum_univ_eq_sum_range (fun r : ℕ => p.n (j + (r : Fin m))) m
  rw [hrange] at htrans
  have hdm : d + (m - d) = m := Nat.add_sub_of_le hd_lt.le
  have hsplit : (∑ r ∈ Finset.range m, p.n (j + (r : Fin m)))
      = (∑ r ∈ Finset.range d, p.n (j + (r : Fin m)))
        + ∑ r ∈ Finset.range (m - d), p.n (j + ((d + r : ℕ) : Fin m)) := by
    have h := Finset.sum_range_add (fun r : ℕ => p.n (j + (r : Fin m))) d (m - d)
    rw [hdm] at h
    exact h
  have hcum : p.cumElec j i = ∑ r ∈ Finset.range d, p.n (j + (r : Fin m)) := by
    unfold UnicyclicECatParams.cumElec
    have h := Fin.sum_univ_eq_sum_range (fun r : ℕ => p.n (j + (r : Fin m))) ((i - j).val)
    have h' : (i - j).val = d := hd_def.symm
    rw [← h']
    exact h
  have hd_fin : ((d : ℕ) : Fin m) = i - j := by
    apply Fin.ext
    simp [hd_def]
  have hterm0 : p.n i = p.n (j + ((d + 0 : ℕ) : Fin m)) := by
    congr 2
    rw [Nat.add_zero]
    rw [hd_fin, add_sub_cancel]
  have hle_second : p.n i ≤ ∑ r ∈ Finset.range (m - d), p.n (j + ((d + r : ℕ) : Fin m)) := by
    have hmem0 : (0 : ℕ) ∈ Finset.range (m - d) := by
      rw [Finset.mem_range]
      exact Nat.sub_pos_of_lt hd_lt
    have hsumle := Finset.single_le_sum
      (f := fun r => p.n (j + ((d + r : ℕ) : Fin m)))
      (fun r _ => hn _) hmem0
    simpa [hterm0] using hsumle
  have htotal : p.nTotal = (∑ r ∈ Finset.range d, p.n (j + (r : Fin m)))
      + ∑ r ∈ Finset.range (m - d), p.n (j + ((d + r : ℕ) : Fin m)) := by
    rw [← hsplit, ← htrans]
  rw [hcum]
  linarith

theorem cumElec_le_nTotal_sub_nMin {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, 0 ≤ p.n i) (j i : Fin m) :
    p.cumElec j i ≤ p.nTotal - nMin p := by
  have h1 := cumElec_add_le_nTotal p hn j i
  have h2 := nMin_le p i
  linarith

/-- Lower envelope of the Christiansen slope `slopeX i j`. -/
theorem slopeX_ge {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, 0 ≤ p.n i) {αMin αMax : ℝ} (hαMin : 0 ≤ αMin)
    (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) (i j : Fin m) :
    αMin * nMin p ≤ p.slopeX i j := by
  unfold UnicyclicECatParams.slopeX
  have hprod : αMin * nMin p ≤ p.α i * p.n i := by
    exact mul_le_mul (hα i).1 (nMin_le p i) (nMin_nonneg p hn) (le_trans hαMin (hα i).1)
  have hc : 0 ≤ p.cumElec j i := cumElec_nonneg p hn j i
  linarith

/-- Upper envelope of the Christiansen slope `slopeX i j`. -/
theorem slopeX_le {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, 0 ≤ p.n i) {αMin αMax : ℝ} (hαMax : αMax ≤ 1)
    (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) (i j : Fin m) :
    p.slopeX i j ≤ p.nTotal - (1 - αMax) * nMin p := by
  unfold UnicyclicECatParams.slopeX
  have h1 : p.cumElec j i + p.n i ≤ p.nTotal := cumElec_add_le_nTotal p hn j i
  have hni : nMin p ≤ p.n i := nMin_le p i
  have hαi : p.α i ≤ αMax := (hα i).2
  have h1α : 0 ≤ 1 - αMax := by linarith
  have hprod : (1 - αMax) * nMin p ≤ (1 - p.α i) * p.n i := by
    have ha : 1 - αMax ≤ 1 - p.α i := by linarith
    exact mul_le_mul ha hni (nMin_nonneg p hn) (by linarith)
  have hrew : p.cumElec j i + p.α i * p.n i
      = (p.cumElec j i + p.n i) - (1 - p.α i) * p.n i := by ring
  linarith

/-- Apparent transfer coefficient envelope for arbitrary nonnegative electron
counts (`n_i ≥ 0`, with `∑ n_i > 0` guaranteed by `p.n_total_pos`).  When all
`n i = 1`, `nMin = 1` and `nTotal = m`, so the resulting numerical bounds match
`alphaApp_envelope_unit_n` (under the additional hypothesis `0 ≤ αMin` and
`αMax ≤ 1`). -/
theorem alphaApp_envelope_general {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {αMin αMax η : ℝ} (hn : ∀ i, 0 ≤ p.n i) (hαMin : 0 ≤ αMin) (hαMax : αMax ≤ 1)
    (hη : 0 < η) (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) :
    αMin * nMin p + p.nTotal / (Real.exp (p.nTotal * p.f * η) - 1) ≤ p.alphaApp η ∧
      p.alphaApp η ≤ p.nTotal - (1 - αMax) * nMin p
        + p.nTotal / (Real.exp (p.nTotal * p.f * η) - 1) := by
  have hmem := p.alphaTilde_mem_Icc_of_bounds η (fun i j =>
    ⟨slopeX_ge p hn hαMin hα i j, slopeX_le p hn hαMax hα i j⟩)
  have hν : 0 < p.nTotal / (Real.exp (p.nTotal * p.f * η) - 1) := p.nernstTerm_pos hη
  unfold UnicyclicECatParams.alphaApp
  constructor <;> linarith [hmem.1, hmem.2, hν]

/-! ### Selectivity slope box bound for two parallel unicyclic branches -/

/-- **C2, selectivity slope box bound.** For two parallel unicyclic branches
with unit electron counts and transfer coefficients in `[αMin, αMax]`, the
selectivity slope `d/dη log (J_A / J_B)` equals
`f_A α_app,A - f_B α_app,B` and is confined to the box determined by the two
branch envelopes of `alphaApp_envelope_unit_n`. -/
theorem selectivity_slope_box_bound
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (pA : UnicyclicECatParams m₁) (pB : UnicyclicECatParams m₂)
    (hnA : ∀ i, pA.n i = 1) (hnB : ∀ i, pB.n i = 1)
    {αMinA αMaxA αMinB αMaxB : ℝ}
    (hαA : ∀ i, αMinA ≤ pA.α i ∧ pA.α i ≤ αMaxA)
    (hαB : ∀ i, αMinB ≤ pB.α i ∧ pB.α i ≤ αMaxB)
    {η : ℝ} (hη : 0 < η) :
    let νA : ℝ := (m₁ : ℝ) / (Real.exp ((m₁ : ℝ) * pA.f * η) - 1)
    let νB : ℝ := (m₂ : ℝ) / (Real.exp ((m₂ : ℝ) * pB.f * η) - 1)
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
        = pA.f * pA.alphaApp η - pB.f * pB.alphaApp η ∧
    pA.f * (αMinA + νA) - pB.f * (((m₂ - 1 : ℕ) : ℝ) + αMaxB + νB) ≤
        deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ∧
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ≤
        pA.f * (((m₁ - 1 : ℕ) : ℝ) + αMaxA + νA) - pB.f * (αMinB + νB) := by
  intro νA νB
  have hA := pA.hasDerivAt_flux hη
  have hB := pB.hasDerivAt_flux hη
  have hpA : 0 < pA.flux η := pA.flux_pos_of_eta_pos hη
  have hpB : 0 < pB.flux η := pB.flux_pos_of_eta_pos hη
  have hslope : deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
      = pA.f * pA.alphaApp η - pB.f * pB.alphaApp η :=
    selectivity_slope_eq hA hB hpA hpB
  have henvA := alphaApp_envelope_unit_n pA hη hnA hαA
  have henvB := alphaApp_envelope_unit_n pB hη hnB hαB
  refine ⟨hslope, ?_, ?_⟩
  · rw [hslope]
    have h1 : pA.f * (αMinA + νA) ≤ pA.f * pA.alphaApp η :=
      mul_le_mul_of_nonneg_left henvA.1 pA.f_pos.le
    have h2 : pB.f * pB.alphaApp η ≤
        pB.f * (((m₂ - 1 : ℕ) : ℝ) + αMaxB + νB) :=
      mul_le_mul_of_nonneg_left henvB.2 pB.f_pos.le
    linarith
  · rw [hslope]
    have h1 : pA.f * pA.alphaApp η ≤
        pA.f * (((m₁ - 1 : ℕ) : ℝ) + αMaxA + νA) :=
      mul_le_mul_of_nonneg_left henvA.2 pA.f_pos.le
    have h2 : pB.f * (αMinB + νB) ≤ pB.f * pB.alphaApp η :=
      mul_le_mul_of_nonneg_left henvB.1 pB.f_pos.le
    linarith

/-- **C2, generalized selectivity slope box bound.** For two parallel unicyclic
branches with arbitrary nonnegative electron counts (`0 ≤ n i`; positivity of
`∑ n i` is guaranteed by the structure field `n_total_pos`), including pure
chemical steps `n i = 0` and multi-electron steps `n i ≥ 2`, the selectivity
slope is confined to the box determined by `alphaApp_envelope_general`. -/
theorem selectivity_slope_box_bound_general
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (pA : UnicyclicECatParams m₁) (pB : UnicyclicECatParams m₂)
    (hnA : ∀ i, 0 ≤ pA.n i) (hnB : ∀ i, 0 ≤ pB.n i)
    {αMinA αMaxA αMinB αMaxB : ℝ}
    (hαMinA : 0 ≤ αMinA) (hαMaxA : αMaxA ≤ 1)
    (hαMinB : 0 ≤ αMinB) (hαMaxB : αMaxB ≤ 1)
    (hαA : ∀ i, αMinA ≤ pA.α i ∧ pA.α i ≤ αMaxA)
    (hαB : ∀ i, αMinB ≤ pB.α i ∧ pB.α i ≤ αMaxB)
    {η : ℝ} (hη : 0 < η) :
    let νA : ℝ := pA.nTotal / (Real.exp (pA.nTotal * pA.f * η) - 1)
    let νB : ℝ := pB.nTotal / (Real.exp (pB.nTotal * pB.f * η) - 1)
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
        = pA.f * pA.alphaApp η - pB.f * pB.alphaApp η ∧
    pA.f * (αMinA * nMin pA + νA)
        - pB.f * (pB.nTotal - (1 - αMaxB) * nMin pB + νB) ≤
        deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ∧
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ≤
        pA.f * (pA.nTotal - (1 - αMaxA) * nMin pA + νA)
          - pB.f * (αMinB * nMin pB + νB) := by
  intro νA νB
  have hA := pA.hasDerivAt_flux hη
  have hB := pB.hasDerivAt_flux hη
  have hpA : 0 < pA.flux η := pA.flux_pos_of_eta_pos hη
  have hpB : 0 < pB.flux η := pB.flux_pos_of_eta_pos hη
  have hslope : deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
      = pA.f * pA.alphaApp η - pB.f * pB.alphaApp η :=
    selectivity_slope_eq hA hB hpA hpB
  have henvA := alphaApp_envelope_general pA hnA hαMinA hαMaxA hη hαA
  have henvB := alphaApp_envelope_general pB hnB hαMinB hαMaxB hη hαB
  refine ⟨hslope, ?_, ?_⟩
  · rw [hslope]
    have h1 : pA.f * (αMinA * nMin pA + νA) ≤ pA.f * pA.alphaApp η :=
      mul_le_mul_of_nonneg_left henvA.1 pA.f_pos.le
    have h2 : pB.f * pB.alphaApp η ≤
        pB.f * (pB.nTotal - (1 - αMaxB) * nMin pB + νB) :=
      mul_le_mul_of_nonneg_left henvB.2 pB.f_pos.le
    linarith
  · rw [hslope]
    have h1 : pA.f * pA.alphaApp η ≤
        pA.f * (pA.nTotal - (1 - αMaxA) * nMin pA + νA) :=
      mul_le_mul_of_nonneg_left henvA.2 pA.f_pos.le
    have h2 : pB.f * (αMinB * nMin pB + νB) ≤ pB.f * pB.alphaApp η :=
      mul_le_mul_of_nonneg_left henvB.1 pB.f_pos.le
    linarith

/-- Minimum electron count equals one when all electron counts are one. -/
theorem nMin_eq_one_of_unit {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, p.n i = 1) : nMin p = 1 := by
  apply le_antisymm
  · have h0 : nMin p ≤ p.n ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ := nMin_le p _
    simpa [hn _] using h0
  · exact Finset.le_inf' Finset.univ_nonempty p.n (fun i _ => by rw [hn i])

/-- Unit-electron specialization of `selectivity_slope_box_bound_general`,
recovering the exact conclusion bounds of `selectivity_slope_box_bound` (under
the explicit `0 ≤ αMin` and `αMax ≤ 1` hypotheses of the general theorem). -/
theorem selectivity_slope_box_bound_general_unit
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (pA : UnicyclicECatParams m₁) (pB : UnicyclicECatParams m₂)
    (hnA : ∀ i, pA.n i = 1) (hnB : ∀ i, pB.n i = 1)
    {αMinA αMaxA αMinB αMaxB : ℝ}
    (hαMinA : 0 ≤ αMinA) (hαMaxA : αMaxA ≤ 1)
    (hαMinB : 0 ≤ αMinB) (hαMaxB : αMaxB ≤ 1)
    (hαA : ∀ i, αMinA ≤ pA.α i ∧ pA.α i ≤ αMaxA)
    (hαB : ∀ i, αMinB ≤ pB.α i ∧ pB.α i ≤ αMaxB)
    {η : ℝ} (hη : 0 < η) :
    let νA : ℝ := (m₁ : ℝ) / (Real.exp ((m₁ : ℝ) * pA.f * η) - 1)
    let νB : ℝ := (m₂ : ℝ) / (Real.exp ((m₂ : ℝ) * pB.f * η) - 1)
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
        = pA.f * pA.alphaApp η - pB.f * pB.alphaApp η ∧
    pA.f * (αMinA + νA) - pB.f * (((m₂ - 1 : ℕ) : ℝ) + αMaxB + νB) ≤
        deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ∧
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ≤
        pA.f * (((m₁ - 1 : ℕ) : ℝ) + αMaxA + νA) - pB.f * (αMinB + νB) := by
  intro νA νB
  have hgen := selectivity_slope_box_bound_general pA pB
    (fun i => by rw [hnA i]; norm_num) (fun i => by rw [hnB i]; norm_num)
    hαMinA hαMaxA hαMinB hαMaxB hαA hαB hη
  have hntA := nTotal_eq_card_of_unit pA hnA
  have hntB := nTotal_eq_card_of_unit pB hnB
  have hnminA := nMin_eq_one_of_unit pA hnA
  have hnminB := nMin_eq_one_of_unit pB hnB
  have hm1 : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m₁)
  have hm2 : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m₂)
  have hcastA : ((m₁ - 1 : ℕ) : ℝ) = (m₁ : ℝ) - 1 := by
    rw [Nat.cast_sub hm1]; norm_num
  have hcastB : ((m₂ - 1 : ℕ) : ℝ) = (m₂ : ℝ) - 1 := by
    rw [Nat.cast_sub hm2]; norm_num
  rw [hntA] at hgen
  rw [hntB] at hgen
  rw [hnminA] at hgen
  rw [hnminB] at hgen
  simp only [mul_one, hcastA, hcastB] at hgen ⊢
  dsimp only [νA, νB]
  exact ⟨hgen.1, by linarith [hgen.2.1], by linarith [hgen.2.2]⟩

/-- Common-`f` form: when both branches share the same `f`, the selectivity slope
is `f (α_app,A - α_app,B)`. -/
theorem selectivity_slope_eq_common_f
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (pA : UnicyclicECatParams m₁) (pB : UnicyclicECatParams m₂)
    (hf : pA.f = pB.f) {η : ℝ} (hη : 0 < η) :
    deriv (fun t => Real.log (pA.flux t / pB.flux t)) η
      = pA.f * (pA.alphaApp η - pB.alphaApp η) := by
  have hA := pA.hasDerivAt_flux hη
  have hB := pB.hasDerivAt_flux hη
  have hpA : 0 < pA.flux η := pA.flux_pos_of_eta_pos hη
  have hpB : 0 < pB.flux η := pB.flux_pos_of_eta_pos hη
  rw [selectivity_slope_eq hA hB hpA hpB, hf]
  ring

/-! ### Parallel paths escape the unicyclic no-go -/

/-- **C2, parallel curvature decomposition.** Besides the branch contributions,
the log curvature of a parallel sum contains the nonnegative variance term
`p_A p_B (a_A - a_B)^2`; when both branch log curvatures are nonpositive the
total curvature is bounded above by this competition term. -/
theorem parallel_curvature_le_variance_term
    (J1 J2 : ℝ → ℝ) (f a1 a2 c1 c2 η : ℝ)
    (hdiff1 : ∀ᶠ t in nhds η, DifferentiableAt ℝ J1 t)
    (hdiff2 : ∀ᶠ t in nhds η, DifferentiableAt ℝ J2 t)
    (hJ1 : HasDerivAt J1 (J1 η * (f * a1)) η)
    (hJ2 : HasDerivAt J2 (J2 η * (f * a2)) η)
    (hlog1 : HasDerivAt (fun t => Real.log (J1 t)) (f * a1) η)
    (hlog2 : HasDerivAt (fun t => Real.log (J2 t)) (f * a2) η)
    (hu1 : HasDerivAt (fun t => deriv (fun s => Real.log (J1 s)) t) (f ^ 2 * c1) η)
    (hu2 : HasDerivAt (fun t => deriv (fun s => Real.log (J2 s)) t) (f ^ 2 * c2) η)
    (hp1 : 0 < J1 η) (hp2 : 0 < J2 η) (hc1 : c1 ≤ 0) (hc2 : c2 ≤ 0) :
    deriv (fun t => deriv (fun s => Real.log (J1 s + J2 s)) t) η ≤
      f ^ 2 * ((J1 η / (J1 η + J2 η)) * (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2) := by
  have hsum := UnicyclicECatParams.parallel_log_sum_second_deriv_identity J1 J2 f a1 a2 c1 c2 η
    hdiff1 hdiff2 hJ1 hJ2 hlog1 hlog2 hu1 hu2 hp1 hp2
  have hS : 0 < J1 η + J2 η := by linarith
  have hq1 : 0 ≤ J1 η / (J1 η + J2 η) := div_nonneg hp1.le hS.le
  have hq2 : 0 ≤ J2 η / (J1 η + J2 η) := div_nonneg hp2.le hS.le
  have hf2 : 0 ≤ f ^ 2 := sq_nonneg f
  have hterm1 : f ^ 2 * (J1 η / (J1 η + J2 η) * c1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hf2 (mul_nonpos_of_nonneg_of_nonpos hq1 hc1)
  have hterm2 : f ^ 2 * (J2 η / (J1 η + J2 η) * c2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hf2 (mul_nonpos_of_nonneg_of_nonpos hq2 hc2)
  have hV : 0 ≤ f ^ 2 * ((J1 η / (J1 η + J2 η)) *
      (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2) :=
    mul_nonneg hf2 (mul_nonneg (mul_nonneg hq1 hq2) (sq_nonneg _))
  rw [hsum.deriv]
  have hsplit : f ^ 2 * (J1 η / (J1 η + J2 η) * c1 + J2 η / (J1 η + J2 η) * c2 +
        (J1 η / (J1 η + J2 η)) * (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2)
      = f ^ 2 * (J1 η / (J1 η + J2 η) * c1) +
        f ^ 2 * (J2 η / (J1 η + J2 η) * c2) +
        f ^ 2 * ((J1 η / (J1 η + J2 η)) *
          (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2) := by ring
  rw [hsplit]
  linarith

/-- **C2, parallel paths escape the unicyclic no-go.** At `η₀ = log 64`, every
single unicyclic mechanism has strictly negative logarithmic curvature, while
the parallel sum of the two witness cycles has strictly positive logarithmic
curvature, equal to `1/16 - 64/63^2 > 0`. -/
theorem parallel_paths_escape_unicyclic_nogo :
    (∀ {m : ℕ} [NeZero m] (p : UnicyclicECatParams m),
      deriv (fun t => deriv (fun s => Real.log (p.flux s)) t) parallelWitnessEta < 0) ∧
    (deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t) parallelWitnessEta
        = 1 / 16 - 64 / 63 ^ 2 ∧
      0 < deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t)
        parallelWitnessEta) := by
  have hη : 0 < parallelWitnessEta := by
    unfold parallelWitnessEta
    exact Real.log_pos (by norm_num)
  obtain ⟨_, _, hEq, hPos⟩ := parallel_two_cycle_positive_curvature_witness
  exact ⟨fun p => p.log_flux_second_deriv_neg hη, hEq, hPos⟩

/-! ## Bridge to native multi-point parameter exclusion -/

/-- **Experimental falsification of a two-branch unicyclic model from a measured
selectivity-slope band.** The box endpoints are the actual bounds of
`selectivity_slope_box_bound_general`: `L = f_A(α_min,A n_min,A + ω_A) -
f_B(n_tot,B - (1 - α_max,B) n_min,B + ω_B)` and `U = f_A(n_tot,A - (1 - α_max,A)
n_min,A + ω_A) - f_B(α_min,B n_min,B + ω_B)` with `ω_i = n_tot,i / (exp(n_tot,i
f_i η) - 1)`. If a measured slope band `[y₁, y₂]` is disjoint from `[L, U]`, then
the model's selectivity slope cannot lie in the measured band
(`MultiPointFalsification.falsification_of_disjoint_param_intervals`). -/
theorem selectivity_slope_box_band_falsification_general
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (pA : UnicyclicECatParams m₁) (pB : UnicyclicECatParams m₂)
    (hnA : ∀ i, 0 ≤ pA.n i) (hnB : ∀ i, 0 ≤ pB.n i)
    {αMinA αMaxA αMinB αMaxB : ℝ}
    (hαMinA : 0 ≤ αMinA) (hαMaxA : αMaxA ≤ 1)
    (hαMinB : 0 ≤ αMinB) (hαMaxB : αMaxB ≤ 1)
    (hαA : ∀ i, αMinA ≤ pA.α i ∧ pA.α i ≤ αMaxA)
    (hαB : ∀ i, αMinB ≤ pB.α i ∧ pB.α i ≤ αMaxB)
    {η : ℝ} (hη : 0 < η) {y₁ y₂ : ℝ}
    (hdisj :
      pA.f * (pA.nTotal - (1 - αMaxA) * nMin pA +
          pA.nTotal / (Real.exp (pA.nTotal * pA.f * η) - 1))
        - pB.f * (αMinB * nMin pB +
          pB.nTotal / (Real.exp (pB.nTotal * pB.f * η) - 1)) < y₁ ∨
      y₂ < pA.f * (αMinA * nMin pA +
          pA.nTotal / (Real.exp (pA.nTotal * pA.f * η) - 1))
        - pB.f * (pB.nTotal - (1 - αMaxB) * nMin pB +
          pB.nTotal / (Real.exp (pB.nTotal * pB.f * η) - 1))) :
    ¬ (y₁ ≤ deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ∧
       deriv (fun t => Real.log (pA.flux t / pB.flux t)) η ≤ y₂) := by
  intro hband
  obtain ⟨_, hlo, hhi⟩ :=
    selectivity_slope_box_bound_general pA pB hnA hnB hαMinA hαMaxA hαMinB hαMaxB
      hαA hαB hη
  exact (FormalChem.Composition.MultiPointFalsification.falsification_of_disjoint_param_intervals
    hdisj)
    ⟨deriv (fun t => Real.log (pA.flux t / pB.flux t)) η, ⟨hlo, hhi⟩, hband⟩

/-- The same exclusion stated directly on the measured slope value: a measured
slope outside the unicyclic box `[L, U]` of
`selectivity_slope_box_band_falsification_general` cannot equal the model's
selectivity slope. -/
theorem selectivity_slope_box_falsification_general
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (pA : UnicyclicECatParams m₁) (pB : UnicyclicECatParams m₂)
    (hnA : ∀ i, 0 ≤ pA.n i) (hnB : ∀ i, 0 ≤ pB.n i)
    {αMinA αMaxA αMinB αMaxB : ℝ}
    (hαMinA : 0 ≤ αMinA) (hαMaxA : αMaxA ≤ 1)
    (hαMinB : 0 ≤ αMinB) (hαMaxB : αMaxB ≤ 1)
    (hαA : ∀ i, αMinA ≤ pA.α i ∧ pA.α i ≤ αMaxA)
    (hαB : ∀ i, αMinB ≤ pB.α i ∧ pB.α i ≤ αMaxB)
    {η y : ℝ} (hη : 0 < η)
    (hout :
      y < pA.f * (αMinA * nMin pA +
          pA.nTotal / (Real.exp (pA.nTotal * pA.f * η) - 1))
        - pB.f * (pB.nTotal - (1 - αMaxB) * nMin pB +
          pB.nTotal / (Real.exp (pB.nTotal * pB.f * η) - 1)) ∨
      pA.f * (pA.nTotal - (1 - αMaxA) * nMin pA +
          pA.nTotal / (Real.exp (pA.nTotal * pA.f * η) - 1))
        - pB.f * (αMinB * nMin pB +
          pB.nTotal / (Real.exp (pB.nTotal * pB.f * η) - 1)) < y) :
    y ≠ deriv (fun t => Real.log (pA.flux t / pB.flux t)) η := by
  intro hy
  obtain ⟨_, hlo, hhi⟩ :=
    selectivity_slope_box_bound_general pA pB hnA hnB hαMinA hαMaxA hαMinB hαMaxB
      hαA hαB hη
  rcases hout with hlt | hgt
  · rw [hy] at hlt
    linarith
  · rw [hy] at hgt
    linarith


end

end FormalChemResearch.ElectrocatalysisLimits
