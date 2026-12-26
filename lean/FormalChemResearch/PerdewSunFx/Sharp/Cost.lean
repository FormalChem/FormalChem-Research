module

public import FormalChemResearch.PerdewSunFx.Sharp.Riesz

public section
namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory RieszIntegral Real
noncomputable section

@[expose] def moment (ρ : Space → ℝ) : ℝ := ∫ x, ρ x ^ (4/3 : ℝ)

private def major (ρ : Space → ℝ) (p : Pairs) : ℝ :=
  let t := (ρ p.1) ^ (1/3 : ℝ)
  t^7 * env (t * ‖p.1-p.2‖) + t^4 * ρ p.2 / 2

private theorem estimate (t b r : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (h : b ≤ t^3) (hr : 0 ≤ r) :
    1 / (2*r) * (t^3 * b) ≤ t^7 * env (t*r) + t^4 * b / 2 := by
  rcases ht.eq_or_lt with e|hp
  · simp [← e]
  rcases hr.eq_or_lt with e|hr
  · rw [← e]; unfold env; simp; positivity
  by_cases htr : 1 ≤ t*r
  · refine le_add_of_nonneg_of_le (by unfold env; positivity) ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right htr hb]
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (pow_nonneg ht 3)) (by positivity : 0 ≤ 1/(2*r))).trans ?_
    unfold env
    field_simp
    nlinarith [mul_nonneg ht hr.le, mul_le_mul_of_nonneg_left
      (show (t*r)^2 ≤ 1 by nlinarith [mul_nonneg ht hr.le]) (mul_nonneg ht hr.le)]

private theorem cube (x : ℝ) (hx : 0 ≤ x) : (x^(1/3 : ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem major_row (ρ : Space → ℝ) (hn : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (x : Space) :
    Integrable (fun y => major ρ (x,y)) ∧
      (∫ y, major ρ (x,y)) = (2*π^2 + (∫ y, ρ y)/2) * ρ x ^ (4/3 : ℝ) := by
  let t := ρ x ^ (1/3 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg (hn x) _
  have he : t^4 = ρ x ^ (4/3 : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (hn x)]
    norm_num
  rw [← he]
  change Integrable (fun y => t^7 * env (t*‖x-y‖) + t^4 * ρ y / 2) ∧
    (∫ y, t^7 * env (t*‖x-y‖) + t^4 * ρ y / 2) = _
  rcases ht.eq_or_lt with h|ht
  · simp [← h]
  have e : (∫ y : Space, env (t * ‖x-y‖)) = (t^3)⁻¹ * (2 * π^2) := by
    rw [integral_sub_left_eq_self (fun z : Space => env (t*‖z‖)) volume x]
    have hh := Measure.integral_comp_smul_of_nonneg volume (fun z : Space => env ‖z‖)
      t (hR := ht.le)
    simpa [Space, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul, env_mass] using hh
  have hf := (Integrable.of_integral_ne_zero (e.trans_ne (by positivity))).const_mul (t^7)
  have hg := (hi.const_mul (t^4)).div_const 2
  refine ⟨hf.add hg, ?_⟩
  rw [integral_add hf hg, integral_div, integral_const_mul, integral_const_mul, e]
  field_simp

private theorem major_integral (ρ : Space → ℝ) (hn : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (hm : Integrable fun x => ρ x ^ (4/3 : ℝ)) :
    Integrable (major ρ) ∧
      (∫ p, major ρ p) = (2*π^2 + (∫ y, ρ y)/2) * moment ρ := by
  have row := major_row ρ hn hi
  have hme : AEStronglyMeasurable (major ρ) volume := by
    have h₁ : AEMeasurable (fun p : Pairs => ρ p.1) volume := hi.aestronglyMeasurable.comp_fst.aemeasurable
    have h₂ : AEMeasurable (fun p : Pairs => ρ p.2) volume := hi.aestronglyMeasurable.comp_snd.aemeasurable
    unfold major env
    apply AEMeasurable.aestronglyMeasurable
    have ht := h₁.pow_const (1/3 : ℝ)
    have hr := ht.mul (measurable_fst.sub measurable_snd).norm.aemeasurable
    have hq := hr.pow_const (2 : ℕ)
    exact ((ht.pow_const (7 : ℕ)).mul (hq.mul (aemeasurable_const.add hq)).inv).add
      (((ht.pow_const (4 : ℕ)).mul h₂).div aemeasurable_const)
  rw [Measure.volume_eq_prod] at hme ⊢
  have hint : Integrable (major ρ) (volume.prod volume) := by
    apply (integrable_prod_iff hme).mpr
    refine ⟨.of_forall fun x => (row x).1, ?_⟩
    have hn' (x y : Space) : 0 ≤ major ρ (x,y) := by
      have := hn x
      have := hn y
      unfold major env
      dsimp only
      positivity
    simp_rw [fun x y => Real.norm_of_nonneg (hn' x y), fun x => (row x).2]
    exact hm.const_mul _
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp_rw [fun x => (row x).2]
  exact integral_const_mul _ _

theorem cost_bound (ρ : Space → ℝ) (hn : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (hm : Integrable fun x => ρ x ^ (4/3 : ℝ)) :
    FiniteEnergy ρ ∧ pairing ρ ρ ≤ (4*π^2 + ∫ y, ρ y) * moment ρ := by
  obtain ⟨ha,he⟩ := major_integral ρ hn hi hm
  have hb : Integrable (fun p : Pairs => major ρ p.swap) := by
    rw [Measure.volume_eq_prod] at ha ⊢
    exact ha.swap
  have hpos (x y : Space) : 0 ≤ major ρ (x,y) := by
    have := hn x
    have := hn y
    unfold major env
    dsimp only
    positivity
  have hs (x y : Space) (h : ρ y ≤ ρ x) :
      interaction x y * (ρ x * ρ y) ≤ major ρ (x,y) := by
    have hc := cube _ (hn x)
    have hh := estimate _ _ ‖x-y‖ (Real.rpow_nonneg (hn x) (1/3 : ℝ))
      (hn y) (h.trans_eq hc.symm) (norm_nonneg _)
    rw [hc] at hh
    exact hh
  have hle (p : Pairs) : interaction p.1 p.2 * (ρ p.1 * ρ p.2) ≤
      major ρ p + major ρ p.swap := by
    rcases p with ⟨x,y⟩
    rcases le_total (ρ y) (ρ x) with h|h
    · exact (hs x y h).trans (le_add_of_nonneg_right (hpos y x))
    · have hh := hs y x h
      unfold interaction at hh ⊢
      rw [norm_sub_rev, mul_comm (ρ y)] at hh
      exact hh.trans (le_add_of_nonneg_left (hpos x y))
  have hfin : FiniteEnergy ρ := by
    have hf := hi.aestronglyMeasurable
    apply (ha.add hb).mono_nonneg _ _ (.of_forall hle)
    · exact (show Measurable (fun p : Pairs => interaction p.1 p.2) by
        unfold interaction; fun_prop).aestronglyMeasurable.mul (hf.comp_fst.mul hf.comp_snd)
    · exact .of_forall fun p => mul_nonneg (by unfold interaction; positivity)
        (mul_nonneg (hn _) (hn _))
  refine ⟨hfin, (integral_mono hfin (ha.add hb) hle).trans_eq ?_⟩
  have hswap : (∫ p : Pairs, major ρ p.swap) = ∫ p, major ρ p := by
    rw [Measure.volume_eq_prod, integral_prod_swap]
  rw [integral_add' ha hb, hswap, he]
  ring

theorem energy_finite (ρ : Space → ℝ) (hn : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (hm : Integrable fun x => ρ x ^ (4/3 : ℝ)) :
    FiniteEnergy ρ := (cost_bound ρ hn hi hm).1

@[expose] def UnitBound (C : ℝ) : Prop :=
  ∀ f : Space → ℝ, (∀ x, 0 ≤ f x) → Integrable f → (∫ x, f x) = 1 →
    FiniteEnergy f → Integrable (fun x => f x ^ (4/3 : ℝ)) → pairing f f ≤ C * moment f

end
end FormalChemResearch.PerdewSunFx.Sharp
