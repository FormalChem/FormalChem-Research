module

public import FormalChemResearch.PerdewSunFx.AngleAccuracy

public import FormalChemResearch.PerdewSunFx.ExactProjection
public import FormalChemResearch.PerdewSunFx.AngleCases0
public import FormalChemResearch.PerdewSunFx.AngleCases1
public import FormalChemResearch.PerdewSunFx.AngleCases2
public import FormalChemResearch.PerdewSunFx.AngleCases3
public import FormalChemResearch.PerdewSunFx.AngleCases4

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis

theorem all_angular : angle.all angleOK = true := by
  simp only [angle,List.all_cons,List.all_nil,
    angle_0,angle_1,angle_2,angle_3,angle_4,angle_5,angle_6,angle_7,angle_8,angle_9,angle_10,
    angle_11,angle_12,angle_13,angle_14,angle_15,angle_16,angle_17,angle_18,angle_19,angle_20,
    angle_21,angle_22,angle_23,angle_24,Bool.true_and]

theorem angular_panels {e : PanelEdge} (he : e ∈ angle)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) {k : ℕ} (hk : k < 258) :
    |harmonic (k+1) (interpolate e x) - panelValue (project (imaginary e k)) x| ≤
      frequencyError := by
  have hc : angle.all (fun p => decide ((center p).natAbs ≤ 32768)) = true := by decide +kernel
  have h := List.all_eq_true.mp hc e he
  simp only [decide_eq_true_eq] at h
  have hm : |(center e:ℝ)| ≤ 32768 := by
    simpa using (show ((center e).natAbs:ℝ) ≤ 32768 by exact_mod_cast h)
  have ht : |2*x-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
  have ha := frequency_power e (List.all_eq_true.mp all_angular e he) hm ht
    (aligned_interp (List.all_eq_true.mp axes_aligned.2 e he) x) hk
  exact (abs_sub_le _ _ _).trans ((add_le_add ha (projection _ hx)).trans
    (by unfold frequencyError;norm_num))

@[expose] def columns (inv : Bool) (e : PanelEdge) (k i : ℕ) :=
  (if inv then (-1:ℤ)^k else 1) * project (imaginary e k) i

theorem oriented_panels (inv : Bool) {e : PanelEdge} (he : e ∈ angle)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) (hu : 0 < interpolate e x) {k : ℕ} (hk : k < 258) :
    |harmonic (k+1) (if inv then (interpolate e x)⁻¹ else interpolate e x) -
      panelValue (columns inv e k) x| ≤ frequencyError := by
  cases inv
  · have h : columns false e k = project (imaginary e k) := by funext i; simp [columns]
    rw [h]; exact angular_panels he hx hk
  · have h : panelValue (columns true e k) x =
        (-1:ℝ)^k * panelValue (project (imaginary e k)) x := by
      simp only [panelValue,blendRow,columns,↓reduceIte,Int.cast_mul,Int.cast_pow,
        Int.cast_neg,Int.cast_one,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [↓reduceIte,h,harmonic_inverse k hu,← mul_sub,abs_mul,abs_pow,abs_neg,
      abs_one,one_pow,one_mul]
    exact angular_panels he hx hk

end Axis

end FormalChemResearch.PerdewSunFx.D128
