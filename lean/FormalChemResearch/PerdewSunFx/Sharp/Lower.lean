module

public import FormalChemResearch.PerdewSunFx.Sharp.Newton
public import FormalChemResearch.PerdewSunFx.Sharp.Cutoff
public import FormalChemResearch.PerdewSunFx.Trial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

public section
namespace FormalChemResearch.PerdewSunFx.Sharp

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Real
open Radial (amplitude massValue momentValue pairValue)
noncomputable section

private theorem symmetric_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ r in (0:ℝ)..1, r*f r *
      ((∫ t in (0:ℝ)..r, t^2*f t) + r * ∫ t in r..1, t*f t)) =
    2 * ∫ r in (0:ℝ)..1, r*f r * ∫ t in (0:ℝ)..r, t^2*f t := by
  let u (r : ℝ) := ∫ t in r..1, t*f t
  let v (r : ℝ) := ∫ t in (0:ℝ)..r, t^2*f t
  have ha : Continuous (fun t => t*f t) := continuous_id.mul hf
  have hb : Continuous (fun t => t^2*f t) := (continuous_id.pow 2).mul hf
  have hu (r : ℝ) : HasDerivAt u (-(r*f r)) r :=
    intervalIntegral.integral_hasDerivAt_left (ha.intervalIntegrable r 1)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hv (r : ℝ) : HasDerivAt v (r^2*f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 r)
      hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := 1) (u := u) (v := v)
    (u' := fun t => -(t*f t)) (v' := fun t => t^2*f t)
    (fun x _ => hu x) (fun x _ => hv x) (ha.neg.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _)
  have eu : u 1 = 0 := by simp [u]
  have ev : v 0 = 0 := by simp [v]
  simp only [eu,ev,zero_mul,mul_zero,neg_mul,intervalIntegral.integral_neg,sub_zero,
    zero_sub,neg_neg] at e
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hd : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have eq (r : ℝ) : r*f r*(v r + r*u r) = r*f r*v r + u r*(r^2*f r) := by ring
  change (∫ r in (0:ℝ)..1, r*f r*(v r + r*u r)) = 2 * ∫ r in (0:ℝ)..1, r*f r*v r
  simp_rw [eq]
  rw [intervalIntegral.integral_add (f := fun x => x*f x*v x) (g := fun x => u x*(x^2*f x)) ((ha.mul hd).intervalIntegrable _ _)
    ((hc.mul hb).intervalIntegrable _ _), e, two_mul]

@[expose] def sample := radialBall 1 (fun r => amplitude r^3)

private theorem cont : Continuous amplitude := Radial.eval_continuous _

theorem sample_nonneg (x : Space) : 0 ≤ sample x := by
  apply Set.indicator_nonneg _ x
  intro y hy
  exact pow_nonneg (Radial.trial_nonnegative ⟨norm_nonneg y,
    (by simpa [Metric.mem_ball] using hy : ‖y‖ < 1).le⟩) 3

theorem sample_pow : (fun x => sample x^(4/3:ℝ)) = radialBall 1 (fun r => amplitude r^4) := by
  funext x
  by_cases h : x ∈ Metric.ball (0:Space) 1
  · have hn := Radial.trial_nonnegative ⟨norm_nonneg x,
      (by simpa [Metric.mem_ball] using h : ‖x‖ < 1).le⟩
    simp only [sample, radialBall, Set.indicator_of_mem h, ← Real.rpow_natCast_mul hn]
    norm_num
  · simp [sample, radialBall, h, Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]

theorem sample_mass : (∫ x, sample x) = 4*π*massValue := by
  rw [sample, radialBall_integral _ (by norm_num), Radial.trial_mass]

theorem sample_moment : moment sample = 4*π*momentValue := by
  rw [moment, sample_pow, radialBall_integral _ (by norm_num), Radial.trial_moment]

theorem sample_data : Integrable sample ∧ Integrable (fun x => sample x^(4/3:ℝ)) ∧
    0 < ∫ x, sample x := by
  rw [sample_pow, sample_mass]
  refine ⟨radialBall_integrable (cont.pow 3) _,radialBall_integrable (cont.pow 4) _,?_⟩
  unfold massValue
  positivity

theorem sample_energy : pairing sample sample = 8*π^2*pairValue := by
  have hd := energy_finite _ sample_nonneg sample_data.1 sample_data.2.1
  unfold FiniteEnergy at hd
  unfold pairing
  rw [Measure.volume_eq_prod] at hd ⊢
  rw [integral_prod _ hd]
  have h := radial_energy (R := 1) (by norm_num) (f := fun x => amplitude x ^ 3) (cont.pow 3)
  rw [symmetric_integral (fun x => amplitude x ^ 3) (cont.pow 3), Radial.trial_interaction] at h
  simpa only [mul_assoc, sample] using h

theorem C1_gt_1091817185 : (1091817185 : ℝ)/10^9 < C1 := by
  have hu := normalize_unit sample_nonneg sample_data.1 sample_data.2.2 sample_data.2.1
  refine lt_of_lt_of_le ?_ (show pairing (normalize sample) (normalize sample) /
      moment (normalize sample) ≤ C1 from le_csSup one_bounded ⟨_,hu,rfl⟩)
  apply (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
  rw [normalize_energy, normalize_moment sample_nonneg sample_data.2.2,
    sample_energy, sample_mass, sample_moment, div_pow (_ * _) (_ * _), mul_pow ((4*π*massValue)⁻¹ ^ (4/3:ℝ)),
    ← Real.rpow_mul_natCast (by unfold massValue; positivity : 0 ≤ (4*π*massValue)⁻¹)]
  refine Radial.trial_cube_lower.trans_eq ?_
  have ha : 0 < (massValue : ℝ) := by unfold massValue; positivity
  have hb : 0 < (momentValue : ℝ) := by unfold momentValue; positivity
  rw [show (4/3:ℝ) * ↑(3:ℕ) = 4 by norm_num]
  norm_num
  field_simp
  ring

theorem sharp_constant : C2 = C1 ∧ (1091817185 : ℝ)/10^9 < C1 :=
  ⟨C2_eq_C1, C1_gt_1091817185⟩

end
end FormalChemResearch.PerdewSunFx.Sharp
