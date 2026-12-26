module

public import FormalChemResearch.PerdewSunFx.Reduction
public import FormalChemResearch.PerdewSunFx.Sharp.Cost

public section

namespace FormalChemResearch.PerdewSunFx.Envelope

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Sharp Real

noncomputable section

variable {n : ℕ} {u : Fin n → Space → ℂ} {ν : Fin n → ℝ}

@[expose] def localScale (u : Fin n → Space → ℂ) (x : Space) := density u x ^ (1/3 : ℝ)

theorem scale_nonnegative (u : Fin n → Space → ℂ) (x : Space) : 0 ≤ localScale u x :=
  Real.rpow_nonneg (density_nonneg u x) _

theorem scale_cube (u : Fin n → Space → ℂ) (x : Space) : localScale u x ^ 3 = density u x := by
  unfold localScale
  rw [← Real.rpow_mul_natCast (density_nonneg u x)]
  norm_num

theorem scale_four (u : Fin n → Space → ℂ) (x : Space) :
    localScale u x ^ 4 = density u x ^ (4/3 : ℝ) := by
  unfold localScale
  rw [← Real.rpow_mul_natCast (density_nonneg u x)]
  norm_num

theorem price_integrable (hp : Pauli u ν)
    (hm : Integrable fun x => density u x ^ (4/3 : ℝ)) {α : ℝ} (ha : 0 ≤ α) :
    Integrable (charge u (fun x => α * localScale u x)) := by
  have hd : Integrable (density u) := by
    apply integrable_finsetSum
    intro i _
    simpa [sq] using (hp.transition i i).norm
  have hi := ((hm.const_mul α).mul_prod hd)
  rw [Measure.volume_eq_prod]
  apply hi.mono'
  · have h₁ := (hp.density_measurable.pow_const (1/3 : ℝ)).aestronglyMeasurable
    exact (aestronglyMeasurable_const.mul h₁.comp_fst).mul hp.hole_integrable.aestronglyMeasurable
  refine .of_forall fun p => ?_
  have hh := scale_nonnegative u p.1
  rw [charge, Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha hh) (show 0 ≤ hole u p from sq_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (hole_le u p) (mul_nonneg ha hh)).trans_eq ?_
  rw [← scale_four, ← scale_cube u p.1]
  ring

@[expose] def endTerm (u : Fin n → Space → ℂ) (H : ℝ → ℝ) (p : Pairs) :=
  (localScale u p.1)^7 * H (localScale u p.1 * ‖p.1 - p.2‖)

theorem end_nonnegative (u : Fin n → Space → ℂ) {H : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ x → 0 ≤ H x) (p : Pairs) : 0 ≤ endTerm u H p :=
  mul_nonneg (pow_nonneg (scale_nonnegative _ _) _) (hn _ (mul_nonneg
    (scale_nonnegative _ _) (norm_nonneg _)))

theorem end_integral (hp : Pauli u ν) (hm : Integrable fun x => density u x ^ (4/3 : ℝ))
    {H : ℝ → ℝ} (hn : ∀ x, 0 ≤ x → 0 ≤ H x) (hH : Measurable H)
    (hi : Integrable (fun z : Space => H ‖z‖)) :
    Integrable (endTerm u H) ∧ (∫ p, endTerm u H p) =
      (∫ z : Space, H ‖z‖) * moment (density u) := by
  have row (x : Space) :
      Integrable (fun y => endTerm u H (x,y)) ∧
      (∫ y, endTerm u H (x,y)) = (∫ z : Space, H ‖z‖) * density u x ^ (4/3 : ℝ) := by
    rw [← scale_four]
    unfold endTerm
    dsimp only
    rcases (scale_nonnegative u x).eq_or_lt with h|h
    · simp [← h]
    · have hh := (hi.comp_smul h.ne').comp_sub_left x
      have he := Measure.integral_comp_smul_of_nonneg volume (fun z : Space => H ‖z‖)
        (localScale u x) (hR := h.le)
      simp only [norm_smul, Real.norm_of_nonneg h.le, smul_eq_mul,
        show Module.finrank ℝ Space = 3 by simp [Space]] at hh he
      refine ⟨hh.const_mul _, ?_⟩
      rw [integral_const_mul, integral_sub_left_eq_self
        (fun z : Space => H (localScale u x * ‖z‖)) volume x, he]
      field_simp
  have hme : AEStronglyMeasurable (endTerm u H) volume := by
    have ht : AEMeasurable (fun p : Pairs => localScale u p.1) volume :=
      (hp.density_measurable.pow_const (1/3 : ℝ)).aestronglyMeasurable.comp_fst.aemeasurable
    exact ((ht.pow_const (7 : ℕ)).mul (hH.comp_aemeasurable (ht.mul
      (measurable_fst.sub measurable_snd).norm.aemeasurable))).aestronglyMeasurable
  rw [Measure.volume_eq_prod] at hme ⊢
  have h : Integrable (endTerm u H) (volume.prod volume) := by
    refine (integrable_prod_iff hme).mpr ⟨.of_forall fun x => (row x).1, ?_⟩
    simp_rw [fun p => Real.norm_of_nonneg (end_nonnegative u hn p), fun x => (row x).2]
    exact hm.const_mul _
  refine ⟨h, ?_⟩
  rw [integral_prod _ h]
  simp_rw [fun x => (row x).2]
  exact integral_const_mul _ _

/-- Transfer of the all-density majorant. No global integrability assumptions
on the price or on the residual are required. -/
theorem exchange_of_envelope {α : ℝ} (ha : 0 < α)
    (H : ℝ → ℝ) (hn : ∀ r, 0 ≤ r → 0 ≤ H r) (hH : Measurable H)
    (hi : Integrable (fun z : Space => H ‖z‖))
    (F : ℝ → ℝ → ℝ → ℝ)
    (control : ∀ a b r, 0 < a → 0 < b → 0 < r →
      2*a^3*b^3*(1/(2*r) + F a b r - α/2*(a+b)) ≤ a^7*H (a*r) + b^7*H (b*r))
    (positive : ∀ {k : ℕ} (v : Fin k → Space → ℂ) (w : Fin k → ℝ), Pauli v w →
      Integrable (fun x => density v x ^ (4/3 : ℝ)) →
      let K := fun p : Pairs => F (localScale v p.1) (localScale v p.2) ‖p.1-p.2‖
      AEMeasurable K volume ∧ Integrable (fun p => K p * hole v p) ∧
        0 ≤ ∫ p, K p * hole v p) :
    ExchangeBound (ENNReal.ofReal (α + ∫ z : Space, H ‖z‖)) := by
  apply exchange_of_dual (add_pos_of_pos_of_nonneg ha
    (integral_nonneg fun z => hn _ (norm_nonneg z)))
  intro k v w hp hm
  let price := fun x => α * localScale v x
  let K := fun p : Pairs => F (localScale v p.1) (localScale v p.2) ‖p.1-p.2‖
  obtain ⟨hK,hKi,hKp⟩ := positive v w hp hm
  have he (x) : price x * density v x = α * density v x ^ (4/3 : ℝ) := by
    unfold price
    rw [← scale_four, ← scale_cube]
    ring
  obtain ⟨hf,hmass⟩ := end_integral hp hm hn hH hi
  have hfs : Integrable (fun p : Pairs => endTerm v H p.swap) := by
    rw [Measure.volume_eq_prod] at hf ⊢
    exact hf.swap
  have hle : excess v price K ≤ᵐ[volume] (fun p =>
      (endTerm v H p + endTerm v H p.swap) / 2) := by
    filter_upwards [off_diag] with p hxy
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hpos := div_nonneg (add_nonneg (end_nonnegative v hn p)
      (end_nonnegative v hn p.swap)) (by norm_num : (0:ℝ) ≤ 2)
    rw [excess, mul_max_of_nonneg _ _ (mul_nonneg (density_nonneg _ _) (density_nonneg _ _)),
      mul_zero]
    refine max_le ?_ hpos
    rcases (scale_nonnegative v p.1).eq_or_lt with h|h
    · rw [← scale_cube v p.1, ← h]; simpa using hpos
    rcases (scale_nonnegative v p.2).eq_or_lt with j|j
    · rw [← scale_cube v p.2, ← j]; simpa using hpos
    have hc := control _ _ _ h j hr
    unfold K price endTerm
    simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.2 p.1]
    rw [← scale_cube v p.1, ← scale_cube v p.2]
    linarith only [hc]
  have hi' := ((hf.add hfs).div_const (2:ℝ))
  have hres : Integrable (excess v price K) := by
    apply hi'.mono_nonneg _ _ hle
    · have hd := hp.density_measurable.aestronglyMeasurable
      have ht := (hp.density_measurable.pow_const (1/3 : ℝ)).aestronglyMeasurable
      have ht' : AEStronglyMeasurable price volume := aestronglyMeasurable_const.mul ht
      have hr : Measurable (fun p : Pairs => 1/(2*‖p.1-p.2‖)) := by fun_prop
      apply AEMeasurable.aestronglyMeasurable
      exact (hd.comp_fst.aemeasurable.mul hd.comp_snd.aemeasurable).mul (((hr.aemeasurable.add
        hK).sub ((ht'.comp_fst.aemeasurable.add ht'.comp_snd.aemeasurable).div
          aemeasurable_const)).sup aemeasurable_const)
    · exact .of_forall fun p => mul_nonneg
        (mul_nonneg (density_nonneg _ _) (density_nonneg _ _)) (le_max_right _ _)
  refine ⟨⟨price, K, fun x => mul_nonneg ha.le (scale_nonnegative _ x),
    price_integrable hp hm ha.le, ?_, hKi, hKp, hres, ?_⟩⟩
  · simp_rw [he]
    exact hm.const_mul _
  · simp_rw [he]
    rw [integral_const_mul]
    have hh := integral_mono_ae hres hi' hle
    have hswap : (∫ p : Pairs, endTerm v H p.swap) = ∫ p, endTerm v H p := by
      rw [Measure.volume_eq_prod, integral_prod_swap]
    simp only [Pi.add_apply, integral_div, integral_add hf hfs, hswap, hmass, moment] at hh
    linarith only [hh]

end
end FormalChemResearch.PerdewSunFx.Envelope
