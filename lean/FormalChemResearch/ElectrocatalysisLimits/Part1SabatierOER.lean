module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part I: four-step OER linear-scaling kinetic ceilings and single-term truncation error.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part1Sabatier

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open scoped BigOperators Fin.NatCast

noncomputable section

namespace UnicyclicECatParams

section OER

variable (p4 : UnicyclicECatParams 4)
variable {ν₀ Ea₀ α δ η : ℝ}

private def oerRate (ν₀ Ea₀ : ℝ) : ℝ := ν₀ * Real.exp (-p4.β * Ea₀)

private theorem oer_term_eq (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (i j : Fin 4) :
    p4.term η i j = (p4.oerRate ν₀ Ea₀)⁻¹ *
      Real.exp (p4.β * (p4.G0 i - p4.G0 j + α * p4.dG0 i) -
        ((cyclicDist j i : ℝ) + α) * (p4.f * η)) := by
  have hνpos : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  rw [term, p4.christiansenTerm_eq_exp, oerRate, ← Real.exp_log hνpos, ← Real.exp_add,
    ← Real.exp_neg, ← Real.exp_add]
  simp only [slopeX, p4.cumElec_eq_dist hn, hn, hα, mul_one, logTerm0, hν, hEa, dG0]
  congr 1
  ring

private theorem oer_three_terms (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (hLSR : p4.G0 3 - p4.G0 1 = δ) :
    let u := p4.f * η
    let x := p4.β * (p4.G0 2 - p4.G0 1)
    let D := p4.β * δ
    let r := (p4.oerRate ν₀ Ea₀)⁻¹
    p4.term η 1 1 = r * Real.exp (α * x - α * u) ∧
      p4.term η 2 2 = r * Real.exp (α * (D - x) - α * u) ∧
      p4.term η 2 1 = r * Real.exp ((1 - α) * x + α * D - (1 + α) * u) := by
  dsimp only
  have h12 : cyclicDist (1 : Fin 4) 2 = 1 := by decide
  have h2 : (2 : Fin 4) + 1 = 3 := by decide
  have h1 : (1 : Fin 4) + 1 = 2 := by decide
  simp only [p4.oer_term_eq hn hν hEa hα, dG0, cyclicDist_self, h12, h1, h2, Nat.cast_zero,
    zero_add, sub_self, Nat.cast_one]
  have hG : p4.G0 3 - p4.G0 2 = δ - (p4.G0 2 - p4.G0 1) := by linarith only [hLSR]
  rw [hG]
  constructor
  · congr 2
    ring
  constructor <;> (congr 2; ring)

private theorem oer_flux_lt_of_denom (hn : ∀ i, p4.n i = 1) (hν₀ : 0 < ν₀) (hη : 0 < η)
    {lower : ℝ} (hlower : 0 < lower) (hdenom : (p4.oerRate ν₀ Ea₀)⁻¹ * lower < p4.denom η) :
    p4.flux η < p4.oerRate ν₀ Ea₀ * (1 - Real.exp (-4 * (p4.f * η))) / lower := by
  have hrate : 0 < p4.oerRate ν₀ Ea₀ := mul_pos hν₀ (Real.exp_pos _)
  have hdrive : 0 < 1 - Real.exp (-4 * (p4.f * η)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (by norm_num) (mul_pos p4.f_pos hη)))
  have hflux : p4.flux η = (1 - Real.exp (-4 * (p4.f * η))) / p4.denom η := by
    rw [p4.flux_eq_exp_ratio, p4.nTotal_eq_length hn]
    push_cast
    rw [mul_assoc]
  rw [hflux]
  calc
    _ < (1 - Real.exp (-4 * (p4.f * η))) / ((p4.oerRate ν₀ Ea₀)⁻¹ * lower) :=
      div_lt_div_of_pos_left hdrive (mul_pos (inv_pos.mpr hrate) hlower) hdenom
    _ = _ := by rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm]

def lsrWeightFactor (α : ℝ) : ℝ := α ^ α * (1 - α) ^ (1 - α)

private theorem lsrWeightFactor_pos {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    0 < lsrWeightFactor α :=
  mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos (sub_pos.mpr hα₁) _)

private theorem weighted_exp_pair {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) (x y : ℝ) :
    Real.exp (w * x + (1 - w) * y) ≤ lsrWeightFactor w * (Real.exp x + Real.exp y) := by
  have hw' : 0 < 1 - w := sub_pos.mpr hw₁
  have hj := convexOn_exp.2 (x := x - Real.log w) (y := y - Real.log (1 - w))
    (Set.mem_univ _) (Set.mem_univ _) hw.le hw'.le (by ring : w + (1 - w) = 1)
  simp only [smul_eq_mul, Real.exp_sub, Real.exp_log hw, Real.exp_log hw',
    mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw'.ne'] at hj
  calc
    _ = lsrWeightFactor w *
      Real.exp (w * (x - Real.log w) + (1 - w) * (y - Real.log (1 - w))) := by
        unfold lsrWeightFactor
        rw [Real.rpow_def_of_pos hw, Real.rpow_def_of_pos hw', ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (lsrWeightFactor_pos hw hw₁).le

theorem lsrWeightFactor_half : lsrWeightFactor (1 / 2) = 1 / 2 := by
  rw [lsrWeightFactor, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← sq, Real.sq_sqrt (by norm_num)]

private theorem half_exp_pair (x y : ℝ) :
    2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  have h := weighted_exp_pair (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num) x y
  rw [lsrWeightFactor_half, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at h
  linarith only [h]

theorem oer_lsr_high_ceiling (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (hLSR : p4.G0 3 - p4.G0 1 = δ)
    (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      Real.exp (-(α / 2) * p4.β * δ + α * u) := by
  let u := p4.f * η
  let x := p4.β * (p4.G0 2 - p4.G0 1)
  let D := p4.β * δ
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hr : 0 < r := inv_pos.mpr (mul_pos hν₀ (Real.exp_pos _))
  obtain ⟨h11, h22, _⟩ := p4.oer_three_terms (η := η) hn hν hEa hα hLSR
  have hsubset : ({(1, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩
  have hsum : p4.term η 1 1 + p4.term η 2 2 < p4.denom η := by
    simpa [Finset.sum_insert] using p4.sum_terms_lt_denom η hsubset
  have hpair := half_exp_pair (α * x - α * u) (α * (D - x) - α * u)
  have hmean : (α * x - α * u + (α * (D - x) - α * u)) / 2 = α * D / 2 - α * u := by ring
  rw [hmean] at hpair
  have hdenom : r * (2 * Real.exp (α * D / 2 - α * u)) < p4.denom η := by
    refine (mul_le_mul_of_nonneg_left hpair hr.le).trans_lt ?_
    rw [mul_add, ← h11, ← h22]
    exact hsum
  have h := p4.oer_flux_lt_of_denom hn hν₀ hη (mul_pos two_pos (Real.exp_pos _)) hdenom
  change p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
    Real.exp (-(α / 2) * p4.β * δ + α * u)
  convert h using 1
  rw [show -(α / 2) * p4.β * δ + α * u = -(α * D / 2 - α * u) by dsimp [D]; ring,
    Real.exp_neg, oerRate]
  ring

theorem oer_lsr_low_ceiling (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < ν₀ * (α ^ α * (1 - α) ^ (1 - α)) * Real.exp (-p4.β * Ea₀) *
      (1 - Real.exp (-4 * u)) * Real.exp (-α * p4.β * δ + 2 * α * u) := by
  let u := p4.f * η
  let x := p4.β * (p4.G0 2 - p4.G0 1)
  let D := p4.β * δ
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hr : 0 < r := inv_pos.mpr (mul_pos hν₀ (Real.exp_pos _))
  obtain ⟨_, h22, h21⟩ := p4.oer_three_terms (η := η) hn hν hEa hα hLSR
  have hsubset : ({(2, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩
  have hsum : p4.term η 2 1 + p4.term η 2 2 < p4.denom η := by
    simpa [Finset.sum_insert] using p4.sum_terms_lt_denom η hsubset
  have hpair := weighted_exp_pair hα₀ hα₁
    ((1 - α) * x + α * D - (1 + α) * u) (α * (D - x) - α * u)
  have hmean : α * ((1 - α) * x + α * D - (1 + α) * u) +
      (1 - α) * (α * (D - x) - α * u) = α * D - 2 * α * u := by ring
  rw [hmean] at hpair
  have hc := lsrWeightFactor_pos hα₀ hα₁
  have hpair' := div_le_iff₀ hc |>.mpr (mul_comm (lsrWeightFactor α) _ ▸ hpair)
  have hdenom : r * (Real.exp (α * D - 2 * α * u) / lsrWeightFactor α) < p4.denom η := by
    refine (mul_le_mul_of_nonneg_left hpair' hr.le).trans_lt ?_
    rw [mul_add, ← h21, ← h22]
    exact hsum
  have h := p4.oer_flux_lt_of_denom hn hν₀ hη (div_pos (Real.exp_pos _) hc) hdenom
  change p4.flux η < ν₀ * lsrWeightFactor α * Real.exp (-p4.β * Ea₀) *
    (1 - Real.exp (-4 * u)) * Real.exp (-α * p4.β * δ + 2 * α * u)
  convert h using 1
  rw [show -α * p4.β * δ + 2 * α * u = -(α * D - 2 * α * u) by dsimp [D]; ring,
    Real.exp_neg, oerRate, div_div_eq_mul_div]
  dsimp [u]
  ring

def oerLSRCrossover (β δ α : ℝ) : ℝ := β * δ / 2 - Real.log (2 * lsrWeightFactor α) / α

theorem oer_lsr_crossover_eq {β δ α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let u := oerLSRCrossover β δ α
    (1 / 2) * Real.exp (-(α / 2) * β * δ + α * u) =
      lsrWeightFactor α * Real.exp (-α * β * δ + 2 * α * u) := by
  dsimp only
  have hc : 0 < 2 * lsrWeightFactor α := mul_pos two_pos (lsrWeightFactor_pos hα₀ hα₁)
  rw [show -(α / 2) * β * δ + α * oerLSRCrossover β δ α =
    (-α * β * δ + 2 * α * oerLSRCrossover β δ α) + Real.log (2 * lsrWeightFactor α) by
      unfold oerLSRCrossover
      field_simp [hα₀.ne']
      ring,
    Real.exp_add, Real.exp_log hc]
  ring

theorem oer_lsr_crossover_iff {β δ α u : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (1 / 2) * Real.exp (-(α / 2) * β * δ + α * u) =
      lsrWeightFactor α * Real.exp (-α * β * δ + 2 * α * u) ↔
      u = oerLSRCrossover β δ α := by
  have hc : 0 < lsrWeightFactor α := lsrWeightFactor_pos hα₀ hα₁
  have h2c : 0 < 2 * lsrWeightFactor α := mul_pos two_pos hc
  constructor
  · intro h
    have hmul : Real.exp (-(α / 2) * β * δ + α * u) =
        (2 * lsrWeightFactor α) * Real.exp (-α * β * δ + 2 * α * u) := by
      linarith
    rw [← Real.exp_log h2c, ← Real.exp_add] at hmul
    have hexp := Real.exp_injective hmul
    unfold oerLSRCrossover
    field_simp [hα₀.ne']
    linarith
  · rintro rfl
    exact oer_lsr_crossover_eq hα₀ hα₁

theorem oer_lsr_crossover_half (β δ : ℝ) : oerLSRCrossover β δ (1 / 2) = β * δ / 2 := by
  norm_num [oerLSRCrossover, lsrWeightFactor_half]

theorem oer_lsr_crossover_half_iff {β δ α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    oerLSRCrossover β δ α = β * δ / 2 ↔ α = 1 / 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hc : 0 < lsrWeightFactor α := lsrWeightFactor_pos hα₀ hα₁
  have h2c : 0 < 2 * lsrWeightFactor α := mul_pos two_pos hc
  constructor
  · intro h
    have hlog0 : Real.log (2 * lsrWeightFactor α) = 0 := by
      unfold oerLSRCrossover at h
      have hdiv : Real.log (2 * lsrWeightFactor α) / α = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hα₀.ne'
    have h2eq1 : 2 * lsrWeightFactor α = 1 := by
      have := congrArg Real.exp hlog0
      rwa [Real.exp_log h2c, Real.exp_zero] at this
    let wt : Bool → ℝ := fun b => if b then α else 1 - α
    let val : Bool → ℝ := fun b => if b then -Real.log α else -Real.log (1 - α)
    have hwt_pos : ∀ b : Bool, 0 < wt b := by
      intro b; cases b <;> simpa [wt]
    have hwt_sum : ∑ b : Bool, wt b = 1 := by
      simp [wt]
    have hlhs : Real.exp (∑ b : Bool, wt b * val b) = (lsrWeightFactor α)⁻¹ := by
      simp only [Fintype.sum_bool, wt, val, ↓reduceIte, Bool.false_eq_true, lsrWeightFactor,
        Real.rpow_def_of_pos hα₀, Real.rpow_def_of_pos h1α, ← Real.exp_add, ← Real.exp_neg]
      congr 1
      ring
    have hrhs : ∑ b : Bool, wt b * Real.exp (val b) = 2 := by
      simp only [Fintype.sum_bool, wt, val, ↓reduceIte, Bool.false_eq_true, Real.exp_neg,
        Real.exp_log hα₀, Real.exp_log h1α]
      rw [mul_inv_cancel₀ hα₀.ne', mul_inv_cancel₀ h1α.ne']
      norm_num
    have heq : Real.exp (∑ b : Bool, wt b * val b) = ∑ b : Bool, wt b * Real.exp (val b) := by
      rw [hlhs, hrhs]
      field_simp [hc.ne']
      linarith
    have hall := (exp_weighted_jensen_eq_iff wt val hwt_pos hwt_sum).mp heq true false
    simp only [val, ↓reduceIte, Bool.false_eq_true, neg_inj] at hall
    have hαeq : α = 1 - α := Real.log_injOn_pos hα₀ h1α hall
    linarith
  · rintro rfl
    exact oer_lsr_crossover_half β δ

theorem oer_lsr_half_ceiling_ratio_tendsto (β δ : ℝ) :
    Filter.Tendsto
      (fun u : ℝ => ((1 - Real.exp (-4 * u)) / (1 - Real.exp (-u))) *
        (2 * Real.exp (-β * δ / 4) / Real.sqrt (1 + Real.exp (β * δ / 2 - u))))
      Filter.atTop (nhds (2 * Real.exp (-β * δ / 4))) := by
  have hneg1 : Filter.Tendsto (fun u : ℝ => Real.exp (-u)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hneg4 : Filter.Tendsto (fun u : ℝ => Real.exp (-4 * u)) Filter.atTop (nhds 0) := by
    have h4 : Filter.Tendsto (fun u : ℝ => -4 * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp h4
  have hshift : Filter.Tendsto (fun u : ℝ => Real.exp (β * δ / 2 - u)) Filter.atTop (nhds 0) := by
    have hs : Filter.Tendsto (fun u : ℝ => β * δ / 2 - u) Filter.atTop Filter.atBot := by
      simpa [sub_eq_add_neg] using
        Filter.tendsto_atBot_add_const_left Filter.atTop (β * δ / 2) Filter.tendsto_neg_atTop_atBot
    exact Real.tendsto_exp_atBot.comp hs
  have hnum1 : Filter.Tendsto (fun u : ℝ => 1 - Real.exp (-4 * u)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hneg4
  have hden1 : Filter.Tendsto (fun u : ℝ => 1 - Real.exp (-u)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hneg1
  have hratio1 : Filter.Tendsto (fun u : ℝ => (1 - Real.exp (-4 * u)) / (1 - Real.exp (-u)))
      Filter.atTop (nhds 1) := by
    simpa only [Pi.div_def, div_one] using hnum1.div hden1 one_ne_zero
  have hrad : Filter.Tendsto (fun u : ℝ => 1 + Real.exp (β * δ / 2 - u)) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hshift
  have hsqrt : Filter.Tendsto (fun u : ℝ => Real.sqrt (1 + Real.exp (β * δ / 2 - u)))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hrad
  have hratio2 : Filter.Tendsto
      (fun u : ℝ => 2 * Real.exp (-β * δ / 4) / Real.sqrt (1 + Real.exp (β * δ / 2 - u)))
      Filter.atTop (nhds (2 * Real.exp (-β * δ / 4))) := by
    simpa only [Pi.div_def, div_one] using
      (tendsto_const_nhds (x := 2 * Real.exp (-β * δ / 4))).div hsqrt one_ne_zero
  simpa only [Pi.mul_def, one_mul] using hratio1.mul hratio2


private theorem oer_half_three_terms (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2) (hLSR : p4.G0 3 - p4.G0 1 = δ) :
    let u := p4.f * η
    let x := p4.β * (p4.G0 2 - p4.G0 1)
    let D := p4.β * δ
    let r := (p4.oerRate ν₀ Ea₀)⁻¹
    let ell := Real.log (1 + Real.exp (D / 2 - u))
    p4.term η 1 1 + p4.term η 2 1 = r * Real.exp (x / 2 - u / 2 + ell) ∧
      p4.term η 2 2 = r * Real.exp ((D - x) / 2 - u / 2) := by
  let u := p4.f * η
  let x := p4.β * (p4.G0 2 - p4.G0 1)
  let D := p4.β * δ
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  let ell := Real.log (1 + Real.exp (D / 2 - u))
  obtain ⟨h11, h22, h21⟩ := p4.oer_three_terms (η := η) hn hν hEa hα hLSR
  change p4.term η 1 1 = r * Real.exp (1 / 2 * x - 1 / 2 * u) at h11
  change p4.term η 2 2 = r * Real.exp (1 / 2 * (D - x) - 1 / 2 * u) at h22
  change p4.term η 2 1 = r * Real.exp ((1 - 1 / 2) * x + 1 / 2 * D - (1 + 1 / 2) * u) at h21
  have hell : Real.exp ell = 1 + Real.exp (D / 2 - u) :=
    Real.exp_log (add_pos one_pos (Real.exp_pos _))
  constructor
  · change p4.term η 1 1 + p4.term η 2 1 = r * Real.exp (x / 2 - u / 2 + ell)
    rw [h11, h21, ← mul_add, Real.exp_add _ ell, hell, mul_add (Real.exp _), mul_one,
      ← Real.exp_add,
      show 1 / 2 * x - 1 / 2 * u = x / 2 - u / 2 by ring,
      show (1 - 1 / 2) * x + 1 / 2 * D - (1 + 1 / 2) * u =
        x / 2 - u / 2 + (D / 2 - u) by ring]
  · rw [h22]
    congr 2
    ring

private theorem oer_three_term_sum_lt_denom (η : ℝ) :
    p4.term η 1 1 + p4.term η 2 2 + p4.term η 2 1 < p4.denom η := by
  have hsubset : ({(1, 1), (2, 2), (2, 1)} : Finset (Fin 4 × Fin 4)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩
  simpa [Finset.sum_insert, add_assoc] using p4.sum_terms_lt_denom η hsubset

theorem oer_lsr_half_ceiling (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      Real.exp (u / 2 - p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u)) := by
  let u := p4.f * η
  let x := p4.β * (p4.G0 2 - p4.G0 1)
  let D := p4.β * δ
  let ell := Real.log (1 + Real.exp (D / 2 - u))
  let z := D / 4 - u / 2
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hr : 0 < r := inv_pos.mpr (mul_pos hν₀ (Real.exp_pos _))
  obtain ⟨hpair, h22⟩ := p4.oer_half_three_terms (η := η) hn hν hEa hα hLSR
  have ham := half_exp_pair (x / 2 - u / 2 + ell) ((D - x) / 2 - u / 2)
  rw [show (x / 2 - u / 2 + ell + ((D - x) / 2 - u / 2)) / 2 = z + ell / 2 by dsimp [z]; ring]
    at ham
  have hdenom : r * (2 * Real.exp (z + ell / 2)) < p4.denom η := by
    refine (mul_le_mul_of_nonneg_left ham hr.le).trans_lt ?_
    rw [mul_add, ← hpair, ← h22]
    linarith only [p4.oer_three_term_sum_lt_denom η]
  have h := p4.oer_flux_lt_of_denom hn hν₀ hη (mul_pos two_pos (Real.exp_pos _)) hdenom
  have hsqrt : Real.sqrt (1 + Real.exp (D / 2 - u)) = Real.exp (ell / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (add_pos one_pos (Real.exp_pos _))]
    congr 1
    dsimp [ell]
    ring
  change p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
    Real.exp (u / 2 - D / 4) / Real.sqrt (1 + Real.exp (D / 2 - u))
  rw [Real.exp_add z] at h
  convert h using 1
  rw [show u / 2 - D / 4 = -z by dsimp [z]; ring, Real.exp_neg, hsqrt, oerRate]
  change (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      (Real.exp z)⁻¹ / Real.exp (ell / 2) =
    ν₀ * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) /
      (2 * (Real.exp z * Real.exp (ell / 2)))
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem oer_lsr_half_ceiling_ratio (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η / p4.sabatierCeiling (1 / 2) η <
      ((1 - Real.exp (-4 * u)) / (1 - Real.exp (-u))) *
        (2 * Real.exp (-p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u))) := by
  let u := p4.f * η
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hu : 0 < 1 - Real.exp (-u) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos p4.f_pos hη)))
  have hmean : p4.meanEa = Ea₀ := by
    simp only [meanEa, hEa, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hgeom : p4.geomMeanNu = ν₀ := by
    simp only [geomMeanNu, hν, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Real.exp_log hν₀]
  have hceiling : p4.sabatierCeiling (1 / 2) η =
      (ν₀ / 4) * Real.exp (-p4.β * Ea₀) * Real.exp (u / 2) * (1 - Real.exp (-u)) := by
    rw [sabatierCeiling, hmean, hgeom]
    simp only [neg_mul]
    congr 3
    dsimp [u]
    ring
  rw [hceiling]
  have hpos : 0 < (ν₀ / 4) * Real.exp (-p4.β * Ea₀) * Real.exp (u / 2) *
      (1 - Real.exp (-u)) := mul_pos
    (mul_pos (mul_pos (div_pos hν₀ (by norm_num)) (Real.exp_pos _)) (Real.exp_pos _)) hu
  have h := div_lt_div_of_pos_right (p4.oer_lsr_half_ceiling hn hν hEa hα hLSR hη) hpos
  refine h.trans_eq ?_
  change (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      Real.exp (u / 2 - p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u)) /
      ((ν₀ / 4) * Real.exp (-p4.β * Ea₀) * Real.exp (u / 2) * (1 - Real.exp (-u))) =
    ((1 - Real.exp (-4 * u)) / (1 - Real.exp (-u))) *
      (2 * Real.exp (-p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u)))
  rw [show u / 2 - p4.β * δ / 4 = u / 2 + (-p4.β * δ / 4) by ring, Real.exp_add]
  set drive := 1 - Real.exp (-u)
  set root := Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u))
  have hroot : 0 < root := Real.sqrt_pos.mpr (add_pos one_pos (Real.exp_pos _))
  set activation := Real.exp (-p4.β * Ea₀)
  have hactivation : 0 < activation := Real.exp_pos _
  field_simp [hν₀.ne', hactivation.ne', (Real.exp_pos (u / 2)).ne', hu.ne', hroot.ne']
  ring


theorem oer_lsr_three_term_doubling (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ)
    (hx : p4.G0 2 - p4.G0 1 =
      δ / 2 - Real.log (1 + Real.exp (p4.β * δ / 2 - p4.f * η)) / p4.β) :
    christiansenTerm (p4.kFwd η) (p4.kRev η) 1 1 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 1 =
      christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 ∧
    christiansenTerm (p4.kFwd η) (p4.kRev η) 1 1 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 1 =
      2 * christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 := by
  obtain ⟨hpair, h22⟩ := p4.oer_half_three_terms (η := η) hn hν hEa hα hLSR
  have he : p4.term η 1 1 + p4.term η 2 1 = p4.term η 2 2 := by
    rw [hpair, h22, hx]
    congr 2
    field_simp [p4.β_pos.ne']
    ring
  exact ⟨he, by linarith only [he]⟩

theorem oer_lsr_single_term_gt_two_iff (hη : 0 < η) :
    let B := christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2
    let M := p4.maxChristiansenTerm η
    let S := p4.denom η - 2 * B
    2 < p4.singleTermFlux η / p4.flux η ↔ S > 2 * (M - B) := by
  dsimp only
  rw [p4.singleTermFlux_div_flux hη, lt_div_iff₀ (p4.maxChristiansenTerm_pos η)]
  constructor <;> intro h <;> linarith only [h]

theorem oer_lsr_centered_single_term_gt_two (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2) (hδ : 0 ≤ δ)
    (hG0 : p4.G0 0 = 0) (hG1 : p4.G0 1 = -δ / 2)
    (hG2 : p4.G0 2 = -Real.log (1 + Real.exp (p4.β * δ / 2 - p4.f * η)) / p4.β)
    (hG3 : p4.G0 3 = δ / 2) (hη : 0 < η) :
    2 < p4.singleTermFlux η / p4.flux η := by
  let u := p4.f * η
  let t := p4.β * δ / 4
  let ell := Real.log (1 + Real.exp (p4.β * δ / 2 - u))
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  let energy (i : Fin 4) : ℝ :=
    match i.val with
    | 0 => 0
    | 1 => -2 * t
    | 2 => -ell
    | _ => 2 * t
  let exponent (i j : Fin 4) : ℝ :=
    (energy i + energy (i + 1)) / 2 - energy j - ((cyclicDist j i : ℝ) + 1 / 2) * u
  let expB := t + ell / 2 - u / 2
  let expM := t + ell - 3 * u / 2
  have hu : 0 < u := mul_pos p4.f_pos hη
  have ht : 0 ≤ t := div_nonneg (mul_nonneg p4.β_pos.le hδ) (by norm_num)
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hr : 0 < r := inv_pos.mpr (mul_pos hν₀ (Real.exp_pos _))
  have hlogarg : 0 < 1 + Real.exp (p4.β * δ / 2 - u) := add_pos one_pos (Real.exp_pos _)
  have hell : 0 < ell := Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos _))
  have hell_exp : Real.exp ell = 1 + Real.exp (2 * t - u) := by
    rw [show 2 * t - u = p4.β * δ / 2 - u by dsimp [t]; ring]
    exact Real.exp_log hlogarg
  have hell_ge : 2 * t - u ≤ ell :=
    Real.exp_le_exp.mp (hell_exp ▸ le_add_of_nonneg_left zero_le_one)
  have henergy (i : Fin 4) : p4.β * p4.G0 i = energy i := by
    fin_cases i
    · change p4.β * p4.G0 0 = 0
      rw [hG0, mul_zero]
    · change p4.β * p4.G0 1 = -2 * t
      rw [hG1]
      dsimp [t]
      ring
    · change p4.β * p4.G0 2 = -ell
      rw [hG2]
      change p4.β * (-ell / p4.β) = -ell
      exact mul_div_cancel₀ _ p4.β_pos.ne'
    · change p4.β * p4.G0 3 = 2 * t
      rw [hG3]
      dsimp [t]
      ring
  have hterm (i j : Fin 4) : p4.term η i j = r * Real.exp (exponent i j) := by
    rw [p4.oer_term_eq hn hν hEa hα]
    congr 2
    dsimp [exponent, dG0]
    rw [← henergy, ← henergy, ← henergy]
    ring
  have hB : p4.term η 2 2 = r * Real.exp expB := by
    rw [hterm]
    congr 2
    norm_num [exponent, energy, cyclicDist, Fin.sub_def, Fin.add_def, expB]
    ring
  have hM : p4.term η 3 2 = r * Real.exp expM := by
    rw [hterm]
    congr 2
    norm_num [exponent, energy, cyclicDist, Fin.sub_def, Fin.add_def, expM]
    ring
  have h31 : p4.term η 3 1 = r * Real.exp (3 * t - 5 * u / 2) := by
    rw [hterm]
    congr 2
    norm_num [exponent, energy, cyclicDist, Fin.sub_def, Fin.add_def]
    ring
  -- The sixteen exponents are bounded by the larger of the (2,2) and (3,2) exponents.
  have hmax (bound : ℝ) (hb : expB ≤ bound) (hm : expM ≤ bound) :
      p4.maxChristiansenTerm η ≤ r * Real.exp bound := by
    refine Finset.sup'_le _ _ fun ij _ => ?_
    obtain ⟨i, j⟩ := ij
    change p4.term η i j ≤ _
    rw [hterm]
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply Real.exp_le_exp.mpr
    dsimp [expB, expM] at hb hm
    fin_cases i <;> fin_cases j <;>
      norm_num [exponent, energy, cyclicDist, Fin.sub_def, Fin.add_def] <;>
      linarith only [hb, hm, ht, hu, hell, hell_ge]
  have hLSR : p4.G0 3 - p4.G0 1 = δ := by rw [hG3, hG1]; ring
  have hx : p4.G0 2 - p4.G0 1 = δ / 2 - ell / p4.β := by rw [hG2, hG1]; ring
  have hdouble := (p4.oer_lsr_three_term_doubling hn hν hEa hα hLSR hx).2
  change p4.term η 1 1 + p4.term η 2 2 + p4.term η 2 1 = 2 * p4.term η 2 2 at hdouble
  rw [p4.singleTermFlux_div_flux hη, lt_div_iff₀ (p4.maxChristiansenTerm_pos η)]
  by_cases hcase : ell ≤ 2 * u
  · have hbound : expM ≤ expB := by dsimp [expM, expB]; linarith only [hcase]
    have hmax' := hmax expB le_rfl hbound
    rw [← hB] at hmax'
    linarith only [hmax', hdouble, p4.oer_three_term_sum_lt_denom η]
  · have hbound : expB ≤ expM := by dsimp [expB, expM]; linarith only [lt_of_not_ge hcase]
    have hmax' := hmax expM hbound le_rfl
    rw [← hM] at hmax'
    have hdiff : p4.term η 3 2 - p4.term η 3 1 = r * Real.exp (t - 3 * u / 2) := by
      rw [hM, h31, show expM = (t - 3 * u / 2) + ell by dsimp [expM]; ring,
        show 3 * t - 5 * u / 2 = (t - 3 * u / 2) + (2 * t - u) by ring,
        Real.exp_add _ ell, Real.exp_add _ (2 * t - u), hell_exp]
      ring
    have hdiff_lt : p4.term η 3 2 - p4.term η 3 1 < p4.term η 2 2 := by
      rw [hdiff, hB]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by dsimp [expB]; linarith only [hu, hell])) hr
    have hsubset :
        ({(1, 1), (2, 2), (2, 1), (3, 2), (3, 1)} : Finset (Fin 4 × Fin 4)) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩
    have hsum : p4.term η 1 1 + p4.term η 2 2 + p4.term η 2 1 +
        p4.term η 3 2 + p4.term η 3 1 < p4.denom η := by
      simpa [Finset.sum_insert, add_assoc] using p4.sum_terms_lt_denom η hsubset
    linarith only [hmax', hdouble, hdiff_lt, hsum, p4.term_pos η 2 2]

end OER
end UnicyclicECatParams

end
end FormalChemResearch.ElectrocatalysisLimits
