module

public import FormalChemResearch.PhaseEqNRTL.Transverse

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

namespace Transverse
variable (f : Field)

def weight (s : ℝ) := root f s * (1-root f s)
def gain (s : ℝ) := drive f (root f s) + s*(2*f.pair)*speed f s
def weightD (s : ℝ) := (1-2*root f s)*speed f s
def gainD (s : ℝ) := 4*f.pair*speed f s + s*(2*f.pair)*accel f s
def weightDD (s : ℝ) := (1-2*root f s)*accel f s - 2*(speed f s)^2
def gainDD (s : ℝ) := 6*f.pair*accel f s + s*(2*f.pair)*jerk f s

theorem drive_deriv {s : ℝ} (hs : s ∈ unit) :
    HasDerivAt (fun t => drive f (root f t)) (2*f.pair*speed f s) s := by
  convert ((((motion f hs).1.const_mul 2).sub_const 1).const_mul f.pair).const_add f.skew using 1
  · rfl
  · ring

theorem speed_eq {s : ℝ} (hs : s ∈ unit) : speed f s = weight f s * gain f s := by
  have d := (Real.hasDerivAt_sigmoid _).comp s
    (((hasDerivAt_id' s).mul (drive_deriv f hs)).const_add f.bias)
  have same : root f = fun t => response f t (root f t) := funext (fixed f)
  have h : HasDerivAt (root f) (weight f s * gain f s) s := by
    rw [same]
    convert d using 1
    · rfl
    · change weight f s * gain f s = response f s (root f s) * (1-response f s (root f s)) * _
      rw [← fixed]
      unfold weight gain
      ring
  exact (motion f hs).1.unique h

theorem first_motion {s : ℝ} (hs : s ∈ unit) :
    HasDerivAt (weight f) (weightD f s) s ∧ HasDerivAt (gain f) (gainD f s) s := by
  obtain ⟨d,u,_⟩ := motion f hs
  constructor
  · convert d.mul (d.const_sub 1) using 1 <;> first | rfl | (unfold weightD; ring)
  · convert (drive_deriv f hs).add (((hasDerivAt_id' s).mul_const (2*f.pair)).mul u) using 1
    · rfl
    · unfold gainD; ring

theorem accel_eq {s : ℝ} (hs : s ∈ unit) :
    accel f s = weightD f s * gain f s + weight f s * gainD f s := by
  obtain ⟨a,b⟩ := first_motion f hs
  apply (motion f hs).2.1.unique
  apply (a.mul b).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using speed_eq f ht

theorem jerk_eq {s : ℝ} (hs : s ∈ unit) :
    jerk f s = weightDD f s * gain f s + 2*weightD f s * gainD f s + weight f s * gainDD f s := by
  obtain ⟨d,u,v⟩ := motion f hs
  obtain ⟨a,b⟩ := first_motion f hs
  have c : HasDerivAt (weightD f) (weightDD f s) s := by
    convert (((d.const_mul 2).const_sub 1).mul u) using 1 <;> first | rfl | (unfold weightDD; ring)
  have e : HasDerivAt (gainD f) (gainDD f s) s := by
    convert (u.const_mul (4*f.pair)).add (((hasDerivAt_id' s).mul_const (2*f.pair)).mul v) using 1
    · rfl
    · unfold gainDD; ring
  have h := (c.mul b).add (a.mul e)
  have he : accel f =ᶠ[𝓝 s] (weightD f * gain f + weight f * gainD f) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using accel_eq f ht
  have eq := v.unique (h.congr_of_eventuallyEq he)
  linarith

theorem product_bound {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    |a*b| ≤ x*y := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem drive_bound (s : ℝ) : |drive f (root f s)| ≤ 1/4 := by
  have h := root_mem f s
  have le : |2*root f s-1| ≤ 1 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  apply (abs_add_le ..).trans
  linarith [product_bound (le_refl |f.pair|) le,f.small]

theorem motion_bounds {s : ℝ} (hs : s ∈ unit) :
    |speed f s| ≤ 1/8 ∧ |accel f s| ≤ 1/8 ∧ |jerk f s| ≤ 1/4 := by
  have h := root_mem f s
  have P : |f.pair| ≤ 1/4 := by linarith [f.small,abs_nonneg f.skew]
  have C (n : ℝ) (hn : 0 ≤ n) : |n*f.pair| ≤ n*(1/4) :=
    product_bound (abs_of_nonneg hn).le P
  have W : |weight f s| ≤ 1/4 := by
    unfold weight
    rw [abs_of_pos (mul_pos h.1 (sub_pos.mpr h.2))]
    nlinarith [sq_nonneg (root f s-1/2)]
  have S : |s*(2*f.pair)| ≤ 1/2 := by
    have a : |s| ≤ 1 := (abs_of_pos hs.1).trans_le hs.2.le
    linarith [product_bound a (C 2 two_pos.le)]
  have B : |gain f s| ≤ 1/4+1/2*|speed f s| :=
    (abs_add_le ..).trans (add_le_add (drive_bound f s) (product_bound S le_rfl))
  have u : |speed f s| ≤ 1/8 := by
    linarith [congrArg abs (speed_eq f hs),product_bound W B]
  have g : |gain f s| ≤ 5/16 := by linarith
  have m : |1-2*root f s| ≤ 1 := abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have wd : |weightD f s| ≤ 1/8 := (product_bound m u).trans (by norm_num)
  have bd : |gainD f s| ≤ 1/8+1/2*|accel f s| := by
    exact (abs_add_le ..).trans (add_le_add
      ((product_bound (C 4 (by norm_num)) u).trans (by norm_num)) (product_bound S le_rfl))
  have v : |accel f s| ≤ 1/8 := by
    have eq := congrArg abs (accel_eq f hs)
    linarith [product_bound wd g,product_bound W bd,
      abs_add_le (weightD f s * gain f s) (weight f s * gainD f s)]
  have gd : |gainD f s| ≤ 3/16 := by linarith
  have wdd : |weightDD f s| ≤ 5/32 := by
    apply (abs_sub _ _).trans
    rw [sq]
    linarith [product_bound m v,product_bound (show |(2:ℝ)| ≤ 2 by norm_num) (product_bound u u)]
  have gdd : |gainDD f s| ≤ 3/16+1/2*|jerk f s| := by
    apply (abs_add_le ..).trans
    exact add_le_add ((product_bound (C 6 (by norm_num)) v).trans (by norm_num))
      (product_bound S le_rfl)
  refine ⟨u,v,?_⟩
  have all := congrArg abs (jerk_eq f hs)
  have mid := product_bound (product_bound (show |(2:ℝ)| ≤ 2 by norm_num) wd) gd
  linarith [product_bound wdd g,product_bound W gdd,
    abs_add_le (weightDD f s * gain f s) (2*weightD f s * gainD f s),
    abs_add_le (weightDD f s * gain f s + 2*weightD f s * gainD f s) (weight f s * gainDD f s)]
