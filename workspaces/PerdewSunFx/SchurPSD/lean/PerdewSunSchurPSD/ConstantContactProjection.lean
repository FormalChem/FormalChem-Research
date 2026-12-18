import PerdewSunSchurPSD.SchurPSDL2Cost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory
namespace PerdewSunSchurPSD.ConstantContact

def a (ρ : Space → ℝ) (x : Space) := ρ x ^ (1/3:ℝ)
def charge (ρ f : Space → ℝ) (x : Space) := a ρ x * f x
def coulombEnergy (g : Space → ℝ) :=
  ∫ x, ∫ y, coulombHalf x y * g x * g y

def kernelPair (F : Space → Space → ℝ) (g : Space → ℝ) (z : PairSpace) :=
  F z.1 z.2 * (g z.1 * g z.2)

def pricePair (μ g : Space → ℝ) (z : PairSpace) :=
  ((μ z.1 * g z.1) * g z.2 + g z.1 * (μ z.2 * g z.2)) / 2

def formCost (ρ : Space → ℝ) (_F : Space → Space → ℝ) (μ : Space → ℝ) (c : ℝ) :=
  c + (∫ x, μ x * ρ x) / ∫ x, ρ x ^ (4/3:ℝ)

structure AdmissibleTrial (ρ μ f : Space → ℝ) : Prop where
  measurable : AEStronglyMeasurable f volume
  square : Integrable (fun x => f x ^ 2)
  int_af : Integrable (charge ρ f)
  int_pair : Integrable (fun x => μ x * charge ρ f x)
  energy : HasCoulombEnergy (charge ρ f)
  normSq_pos : 0 < ∫ x, f x ^ 2

/-- The contact correction b and the spectral ceiling c-b are both nonnegative.
The upper form contains the whole Coulomb kernel, the signed screen and both
price orientations. No additional pair remainder is available. -/
structure AdmissibleFormPrice (ρ : Space → ℝ) (F : Space → Space → ℝ) (μ : Space → ℝ)
    (c : ℝ) : Prop where
  density_nonneg : ∀ x, 0 ≤ ρ x
  density_int : Integrable ρ
  moment_int : Integrable (fun x => ρ x ^ (4/3:ℝ))
  moment_pos : 0 < ∫ x, ρ x ^ (4/3:ℝ)
  price_nonneg : ∀ x, 0 ≤ μ x
  price_measurable : Measurable μ
  price_int : Integrable (fun x => μ x * ρ x)
  symmetric : ∀ x y, F x y = F y x
  screened : ∃ b : ℝ, 0 ≤ b ∧ b ≤ c ∧ ∀ f, AdmissibleTrial ρ μ f →
    Integrable (kernelPair F (charge ρ f)) ∧
    0 ≤ b * (∫ x, f x ^ 2) + ∫ z, kernelPair F (charge ρ f) z ∧
    (∫ z, (kernelPair coulombHalf (charge ρ f) z + kernelPair F (charge ρ f) z
      - pricePair μ (charge ρ f) z)) ≤ (c-b) * ∫ x, f x ^ 2

theorem energy_eq_pair {g : Space → ℝ} (hi : HasCoulombEnergy g) :
    coulombEnergy g = ∫ z, kernelPair coulombHalf g z := by
  erw [integral_prod (kernelPair coulombHalf g) hi]
  simp only [coulombEnergy, kernelPair, mul_assoc]

private theorem price_cancel {g μ : Space → ℝ} (hg : Integrable g)
    (hp : Integrable (fun x => μ x * g x)) (hz : (∫ x, g x) = 0) :
    Integrable (pricePair μ g) ∧ (∫ z, pricePair μ g z) = 0 := by
  have hl : Integrable (fun z : PairSpace => (μ z.1*g z.1)*g z.2) := hp.mul_prod hg
  have hr : Integrable (fun z : PairSpace => g z.1*(μ z.2*g z.2)) := hg.mul_prod hp
  refine ⟨(hl.add hr).div_const 2, ?_⟩
  unfold pricePair
  erw [integral_div, integral_add hl hr,
    integral_prod_mul (fun x => μ x * g x) g, integral_prod_mul g (fun x => μ x * g x), hz]
  ring

theorem formCost_nonneg {ρ μ : Space → ℝ} {F : Space → Space → ℝ} {c : ℝ}
    (h : AdmissibleFormPrice ρ F μ c) : 0 ≤ formCost ρ F μ c := by
  obtain ⟨_,hb,he,_⟩ := h.screened
  exact add_nonneg (hb.trans he) (div_nonneg (integral_nonneg fun x =>
    mul_nonneg (h.price_nonneg x) (h.density_nonneg x)) h.moment_pos.le)

theorem projected_trial_le_cost {ρ μ f : Space → ℝ} {F : Space → Space → ℝ} {c : ℝ}
    (h : AdmissibleFormPrice ρ F μ c) (hf : AdmissibleTrial ρ μ f)
    (horth : (∫ x, a ρ x * f x) = 0) :
    coulombEnergy (fun x => a ρ x * f x) / (∫ x, f x ^ 2) ≤ formCost ρ F μ c := by
  obtain ⟨b,_,_,hs⟩ := h.screened
  obtain ⟨hi,hp,hu⟩ := hs f hf
  obtain ⟨hμ,hz⟩ := price_cancel hf.int_af hf.int_pair horth
  have hk : Integrable (kernelPair coulombHalf (charge ρ f)) := hf.energy
  erw [integral_sub (hk.add hi) hμ, integral_add hk hi, hz, ← energy_eq_pair hf.energy] at hu
  refine le_trans (b := c) ((div_le_iff₀ hf.normSq_pos).2 ?_) (le_add_of_nonneg_right ?_)
  · change coulombEnergy (charge ρ f) ≤ _
    linarith only [hu, hp]
  · exact div_nonneg (integral_nonneg fun x =>
      mul_nonneg (h.price_nonneg x) (h.density_nonneg x)) h.moment_pos.le

theorem zero_screen {ρ : Space → ℝ} {c : ℝ} (hn : ∀ x, 0 ≤ ρ x)
    (hi : Integrable ρ) (hm : Integrable (fun x => ρ x ^ (4/3:ℝ)))
    (hp : 0 < ∫ x, ρ x ^ (4/3:ℝ)) (hc : 0 ≤ c)
    (hu : ∀ f, AdmissibleTrial ρ 0 f → coulombEnergy (charge ρ f) ≤ c * ∫ x, f x ^ 2) :
    AdmissibleFormPrice ρ (fun _ _ => 0) 0 c := by
  refine ⟨hn,hi,hm,hp,fun _ => le_rfl,measurable_const,by simp,fun _ _ => rfl,
    0,le_rfl,hc,fun f hf => ?_⟩
  have h := hu f hf
  rw [energy_eq_pair hf.energy] at h
  refine ⟨by unfold kernelPair; simp, ?_⟩
  simpa [pricePair, kernelPair] using h

end PerdewSunSchurPSD.ConstantContact
