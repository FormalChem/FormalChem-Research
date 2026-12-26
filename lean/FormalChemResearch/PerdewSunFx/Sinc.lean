module

public import FormalChemResearch.PerdewSunFx.Sharp.Newton
public import FormalChemResearch.PerdewSunFx.Marginal

public section

namespace FormalChemResearch.PerdewSunFx.Envelope

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Sharp Real

variable {n : ℕ} {u : Fin n → Space → ℂ} {ν : Fin n → ℝ}

theorem bounded_channel (hp : Pauli u ν) (f : Space → ℝ) (hm : AEMeasurable f volume)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    0 ≤ ∫ p : Pairs, hole u p * f p.1 * f p.2 := by
  have hi (ij : Fin n × Fin n) : Integrable (channel u (fun x => (f x : ℂ)) ij) := by
    refine ((hp.transition ij.2 ij.1).norm.mul_const B).mono'
      ((hp.transition ij.2 ij.1).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hm.aestronglyMeasurable)) ?_
    apply Filter.Eventually.of_forall
    intro x
    rw [channel,norm_mul,Complex.norm_real,norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have h := schur_positivity u _ hi
  simpa only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_re] using h

theorem factor_integrable (hp : Pauli u ν) (f : Space → ℝ) (hm : AEMeasurable f volume)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun p : Pairs => hole u p * f p.1 * f p.2) := by
  have ha := hm.aestronglyMeasurable
  refine (hp.hole_integrable.norm.mul_const (B*B)).mono'
    ((hp.hole_integrable.aestronglyMeasurable.mul ha.comp_fst).mul ha.comp_snd) ?_
  refine .of_forall fun p => ?_
  rw [mul_assoc,norm_mul,norm_mul,Real.norm_eq_abs (f _),Real.norm_eq_abs (f _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _) (hb _) (abs_nonneg _)
    ((abs_nonneg _).trans (hb p.1))) (norm_nonneg _)

theorem cosine_positive (hp : Pauli u ν) (f : Space → ℝ) (hm : AEMeasurable f volume)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (a : Space → ℝ) (ha : Continuous a) :
    0 ≤ ∫ p : Pairs, hole u p * f p.1 * f p.2 * cos (a p.1 - a p.2) := by
  let c := fun x => f x * cos (a x)
  let s := fun x => f x * sin (a x)
  have hc : AEMeasurable c volume := hm.mul (Real.continuous_cos.comp ha).aemeasurable
  have hs : AEMeasurable s volume := hm.mul (Real.continuous_sin.comp ha).aemeasurable
  have h₁ (x) : |c x| ≤ B := by
    unfold c
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hb _)
  have h₂ (x) : |s x| ≤ B := by
    unfold s
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hb _)
  have e (p : Pairs) : hole u p * f p.1 * f p.2 * cos (a p.1 - a p.2) =
      hole u p * c p.1 * c p.2 + hole u p * s p.1 * s p.2 := by
    rw [cos_sub]
    unfold c s
    ring
  simp_rw [e]
  rw [integral_add (factor_integrable hp c hc h₁) (factor_integrable hp s hs h₂)]
  exact add_nonneg (bounded_channel hp c hc h₁) (bounded_channel hp s hs h₂)

theorem sinc_positive (hp : Pauli u ν) (f : Space → ℝ) (hm : AEMeasurable f volume)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (t : ℝ) :
    0 ≤ ∫ p : Pairs, hole u p * f p.1 * f p.2 * sinc (t * ‖p.1 - p.2‖) := by
  let S := Metric.sphere (0:Space) 1
  let σ := (volume : Measure Space).toSphere
  let m := fun p : Pairs => hole u p * f p.1 * f p.2
  let K := fun p : Pairs × S => m p.1 * cos (t * inner ℝ (p.2 : Space) (p.1.1 - p.1.2))
  have hi : Integrable m := factor_integrable hp f hm hb
  have hk : Integrable K (volume.prod σ) := by
    have ha : Measurable (fun p : Pairs × S =>
        cos (t * inner ℝ (p.2 : Space) (p.1.1 - p.1.2))) := by fun_prop
    have ic : Integrable (fun _ : S => (1 : ℝ)) σ := integrable_const _
    refine (hi.norm.mul_prod ic).mono' (hi.aestronglyMeasurable.comp_fst.mul
      ha.aestronglyMeasurable) (.of_forall fun p => ?_)
    unfold K
    rw [norm_mul, Real.norm_eq_abs (cos _)]
    exact mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg _)
  have he : (∫ p, K p ∂volume.prod σ) =
      (4*π) * ∫ p, m p * sinc (t * ‖p.1 - p.2‖) := by
    rw [integral_prod _ hk, ← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun p => ?_
    dsimp only [K,σ]
    rw [integral_const_mul, sphere_sinc]
    ring
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*π by positivity)
  rw [← he, integral_prod_symm _ hk]
  apply integral_nonneg
  intro ω
  simp only [K,m, inner_sub_right, mul_sub]
  exact cosine_positive hp f hm hb (fun x => t * inner ℝ (ω : Space) x) (by fun_prop)

end FormalChemResearch.PerdewSunFx.Envelope
