module

public import FormalChemResearch.PerdewSunFx.RadialAccuracy

public import FormalChemResearch.PerdewSunFx.RadialCases0
public import FormalChemResearch.PerdewSunFx.RadialCases1

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis

theorem all_radial : radial.all boundedRadial = true := by
  simp only [radial,List.all_cons,List.all_nil,first_radius,
    radius_1,radius_2,radius_3,radius_4,radius_5,radius_6,radius_7,radius_8,radius_9,radius_10,
    radius_11,radius_12,radius_13,radius_14,radius_15,radius_16,radius_17,radius_18,radius_19,radius_20,
    radius_21,radius_22,radius_23,Bool.true_and]

@[expose] def aligned (e : PanelEdge) :=
  decide (center e * 2^26 = (e.1:ℤ)+e.2 ∧ (radius e:ℤ)*2^26 = (e.2:ℤ)-e.1)

theorem axes_aligned : radial.all aligned = true ∧ angle.all aligned = true := by decide +kernel

@[expose] noncomputable def interpolate (e : PanelEdge) (x : ℝ) :=
  ((1-x)*e.1+x*e.2) / 2^40

theorem aligned_interp {e : PanelEdge} (h : aligned e = true) (x : ℝ) :
    32768*interpolate e x = center e + radius e*(2*x-1) := by
  simp only [aligned,decide_eq_true_eq] at h
  have hc : (center e:ℝ) * 2^26 = e.1 + (e.2:ℝ) := by exact_mod_cast h.1
  have hw : (radius e:ℝ) * 2^26 = (e.2:ℝ) - e.1 := by exact_mod_cast h.2
  unfold interpolate
  linear_combination -hc / 2^26 - (2*x-1) * hw / 2^26

theorem radial_approx {e : PanelEdge} (he : e ∈ radial)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) {j : ℕ} (hj : j < 130) :
    |Real.cos (2*j*Real.arccos (interpolate e x)) -
      val (coefficients e j) (2*x-1) / 2^79| ≤ 2101268/2^79 := by
  have h : radial.all (fun p => decide (p.1 ≤ 2^40 ∧ p.2 ≤ 2^40)) = true := by decide +kernel
  have ht := List.all_eq_true.mp h e he
  simp only [decide_eq_true_eq] at ht
  have hl : (e.1:ℝ) ≤ 2^40 := by exact_mod_cast ht.1
  have hu : (e.2:ℝ) ≤ 2^40 := by exact_mod_cast ht.2
  refine radial_power e (List.all_eq_true.mp all_radial e he) ?_ ?_
    (aligned_interp (List.all_eq_true.mp axes_aligned.1 e he) x) hj
  · unfold interpolate
    have hp := sub_nonneg.mpr hx.2
    have hz := hx.1
    constructor
    · exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hu hz]
  · rw [abs_le]; constructor <;> linarith [hx.1,hx.2]

end Axis

end FormalChemResearch.PerdewSunFx.D128
