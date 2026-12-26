module

public import FormalChemResearch.PerdewSunFx.Sinc
public import FormalChemResearch.PerdewSunFx.Control

public section

namespace FormalChemResearch.PerdewSunFx.Envelope

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Sharp Real

noncomputable section

structure Window where
  f : ℝ → ℝ
  bound : ℝ
  measurable : Measurable f
  zero : f 0 = 0
  bounded : ∀ x, |f x| ≤ bound
  integrable : Integrable f

namespace Window

variable (w : Window)

@[expose] def correction (x y : ℝ) :=
  ∫ t : ℝ, w.f (t/x) * w.f (t/y) * sinc t

theorem symm (x y : ℝ) : w.correction x y = w.correction y x := by
  simp only [correction, mul_comm (w.f (_/x)) (w.f (_/y))]

theorem correction_measurable : Measurable (Function.uncurry w.correction) := by
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      w.f (p.2/p.1.1) * w.f (p.2/p.1.2) * sinc p.2) :=
    ((w.measurable.comp (measurable_snd.div (measurable_fst.fst))).mul
      (w.measurable.comp (measurable_snd.div (measurable_fst.snd)))).mul
      (continuous_sinc.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem rescale (α a b r : ℝ) (hr : 0 < r) :
    2 * liftKernel α w.correction a b r =
      ∫ t : ℝ, w.f (t/(α*a)) * w.f (t/(α*b)) * sinc (r*t) := by
  let g := fun t => w.f (t/(α*a*r)) * w.f (t/(α*b*r)) * sinc t
  have h := Measure.integral_comp_mul_left g r
  have e (x t : ℝ) : r*t/(α*x*r) = t/(α*x) := by
    rw [mul_comm r t,mul_div_mul_right _ _ hr.ne']
  unfold g at h
  simp only [e, smul_eq_mul,abs_of_pos (inv_pos.mpr hr)] at h
  rw [h,liftKernel,correction]
  ring

theorem slice_int (a : ℝ) : Integrable (fun t => |w.f (t/a)|) := by
  by_cases ha : a = 0
  · simp [ha,w.zero]
  exact (w.integrable.comp_div ha).abs

variable {n : ℕ} (u : Fin n → Space → ℂ) (α : ℝ)

def integrand (p : Pairs × ℝ) :=
  hole u p.1 * w.f (p.2/(α*localScale u p.1.1)) *
    w.f (p.2/(α*localScale u p.1.2)) * sinc (‖p.1.1-p.1.2‖*p.2)

set_option maxHeartbeats 800000 in
theorem joint {ν : Fin n → ℝ} (hp : Pauli u ν)
    (hm : Integrable fun x => density u x ^ (4/3 : ℝ)) (ha : 0 < α) :
    Integrable (w.integrand u α) (volume.prod volume) := by
  have hl : AEMeasurable (localScale u) volume := hp.density_measurable.pow_const _
  have h₁ : AEMeasurable (fun p : Pairs × ℝ => localScale u p.1.1) (volume.prod volume) :=
    hl.aestronglyMeasurable.comp_fst.comp_fst.aemeasurable
  have h₂ : AEMeasurable (fun p : Pairs × ℝ => localScale u p.1.2) (volume.prod volume) :=
    hl.aestronglyMeasurable.comp_snd.comp_fst.aemeasurable
  have h₃ : Measurable (fun p : Pairs × ℝ => sinc (‖p.1.1-p.1.2‖*p.2)) :=
    continuous_sinc.measurable.comp (by fun_prop)
  have h₄ := hp.hole_integrable.aestronglyMeasurable
  have hme : AEStronglyMeasurable (w.integrand u α) (volume.prod volume) :=
    (((h₄.comp_fst.aemeasurable.mul (w.measurable.comp_aemeasurable
      (measurable_snd.aemeasurable.div (aemeasurable_const.mul h₁)))).mul
        (w.measurable.comp_aemeasurable
          (measurable_snd.aemeasurable.div (aemeasurable_const.mul h₂)))).mul
            h₃.aemeasurable).aestronglyMeasurable
  let W (p : Pairs × ℝ) := hole u p.1 * |w.f (p.2/(α*localScale u p.1.1))| * w.bound
  have hw : AEStronglyMeasurable W (volume.prod volume) :=
    (h₄.comp_fst.mul (w.measurable.comp_aemeasurable (measurable_snd.aemeasurable.div
      (aemeasurable_const.mul h₁))).abs.aestronglyMeasurable).mul aestronglyMeasurable_const
  have hw₀ := (abs_nonneg _).trans (w.bounded 0)
  have hint : Integrable W (volume.prod volume) := by
    apply (integrable_prod_iff hw).mpr
    refine ⟨.of_forall fun p => ((w.slice_int (α * localScale u p.1)).const_mul (hole u p)).mul_const w.bound, ?_⟩
    refine ((price_integrable hp hm ha.le).mul_const ((∫ t, |w.f t|) * w.bound)).congr ?_
    refine .of_forall fun p => ?_
    have hpos (t : ℝ) : 0 ≤ W (p,t) := mul_nonneg (mul_nonneg (show 0 ≤ hole u p from sq_nonneg _) (abs_nonneg _)) hw₀
    simp_rw [fun t => Real.norm_of_nonneg (hpos t)]
    dsimp only [W,charge]
    rw [integral_mul_const, integral_const_mul, Measure.integral_comp_div
      (fun x => |w.f x|), abs_of_nonneg (mul_nonneg ha.le (scale_nonnegative _ _)),smul_eq_mul]
    ring
  refine hint.mono' hme (.of_forall fun p => ?_)
  have hh : 0 ≤ hole u p.1 := sq_nonneg _
  simp only [integrand,W,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh]
  exact (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)).trans
    (mul_le_mul_of_nonneg_left (w.bounded _) (by positivity))

theorem positive {α : ℝ} (ha : 0 < α) : PositiveCorrection α w.correction := by
  intro n v ν hp hm
  let K := fun p : Pairs => liftKernel α w.correction (localScale v p.1) (localScale v p.2)
    ‖p.1-p.2‖
  have hi := w.joint v α hp hm ha
  have he : (fun p : Pairs => (∫ t, w.integrand v α (p,t)) / 2) =ᵐ[volume]
      (fun p => K p * hole v p) := by
    filter_upwards [off_diag] with p hxy
    have e (t : ℝ) : w.integrand v α (p,t) = hole v p * (w.f (t/(α * localScale v p.1)) *
        w.f (t/(α * localScale v p.2)) * sinc (‖p.1-p.2‖*t)) := by
      simp only [integrand,mul_assoc]
    simp_rw [e]
    rw [integral_const_mul, ← rescale w α _ _ _ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]
    unfold K
    ring
  constructor
  · have hl : AEMeasurable (localScale v) volume := hp.density_measurable.pow_const _
    have h₁ : AEMeasurable (fun p : Pairs => localScale v p.1) volume :=
      hl.aestronglyMeasurable.comp_fst.aemeasurable
    have h₂ : AEMeasurable (fun p : Pairs => localScale v p.2) volume :=
      hl.aestronglyMeasurable.comp_snd.aemeasurable
    have hr : AEMeasurable (fun p : Pairs => ‖p.1-p.2‖) volume :=
      (measurable_fst.sub measurable_snd).norm.aemeasurable
    exact (w.correction_measurable.comp_aemeasurable
      (((aemeasurable_const.mul h₁).mul hr).prodMk ((aemeasurable_const.mul h₂).mul hr))).div
        (aemeasurable_const.mul hr)
  refine ⟨(hi.integral_prod_left.div_const 2).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_div, ← integral_prod _ hi, integral_prod_symm _ hi]
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg
  intro t
  have hf : AEMeasurable (fun x => w.f (t/(α*localScale v x))) volume :=
    w.measurable.comp_aemeasurable (aemeasurable_const.div
      (aemeasurable_const.mul (hp.density_measurable.pow_const (1/3 : ℝ))))
  change (0 : ℝ) ≤ ∫ p : Pairs, w.integrand v α (p,t)
  simpa only [integrand,mul_comm t] using sinc_positive hp _ hf (fun x => w.bounded _) t

end Window

theorem positive_zero (α : ℝ) : PositiveCorrection α (fun _ _ => 0) := by
  intro n v ν hp hm
  simp [liftKernel]

theorem positive_add {α : ℝ} {F G : ℝ → ℝ → ℝ}
    (hf : PositiveCorrection α F) (hg : PositiveCorrection α G) :
    PositiveCorrection α (fun x y => F x y + G x y) := by
  intro n v ν hp hm
  obtain ⟨mf,if',pf⟩ := hf v ν hp hm
  obtain ⟨mg,ig,pg⟩ := hg v ν hp hm
  dsimp only [liftKernel] at *
  simp_rw [add_div,add_mul]
  refine ⟨mf.add mg,if'.add ig,?_⟩
  rw [integral_add if' ig]
  exact add_nonneg pf pg

theorem positive_weight {α c : ℝ} (hc : 0 ≤ c) {F : ℝ → ℝ → ℝ}
    (hf : PositiveCorrection α F) :
    PositiveCorrection α (fun x y => c * F x y) := by
  intro n v ν hp hm
  obtain ⟨mf,if',pf⟩ := hf v ν hp hm
  dsimp only [liftKernel] at *
  simp_rw [mul_div_assoc, mul_assoc c]
  refine ⟨aemeasurable_const.mul mf,if'.const_mul c,?_⟩
  rw [integral_const_mul]
  exact mul_nonneg hc pf

end
end FormalChemResearch.PerdewSunFx.Envelope
