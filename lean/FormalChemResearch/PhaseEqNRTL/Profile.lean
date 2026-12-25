module

public import FormalChemResearch.PhaseEqNRTL.Motion

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

namespace Transverse
variable (f : Field) (g b d : ℝ)

def energyQ (q : ℝ) := binaryRegular 0 q - f.bias*q
def penalty (q : ℝ) := f.pair*q*(1-q) - f.skew*q - g
def sectionG (s q : ℝ) := binaryRegular 0 s + s*energyQ f q + s^2*penalty f g q + b*s + d
def profile (s : ℝ) := sectionG f g b d s (root f s)

def along (s : ℝ) := penalty f g (root f s)
def rate (s : ℝ) := -(drive f (root f s) * speed f s)
def bend (s : ℝ) := -(2*f.pair*speed f s*speed f s + drive f (root f s)*accel f s)
def third (s : ℝ) := -(6*f.pair*speed f s*accel f s + drive f (root f s)*jerk f s)

def first (s : ℝ) := binarySlope 0 s + energyQ f (root f s) + 2*s*along f g s + b
def second (s : ℝ) := binaryHess 0 s + 2*along f g s + s*rate f s
def cubic (s : ℝ) := -(s^2)⁻¹ + ((1-s)^2)⁻¹ + 3*rate f s + s*bend f s
def fourth (s : ℝ) := 2/s^3 + 2/(1-s)^3 + 4*bend f s + s*third f s

theorem dEnergy {q : ℝ} (hq : q ∈ unit) :
    HasDerivAt (energyQ f) (binarySlope 0 q - f.bias) q := by
  have h := (dBinary 0 hq).sub ((hasDerivAt_id' q).const_mul f.bias)
  rw [mul_one] at h; exact h

theorem dPenalty (q : ℝ) : HasDerivAt (penalty f g) (-drive f q) q := by
  have a := hasDerivAt_id' q
  convert (((a.const_mul f.pair).mul (a.const_sub 1)).sub (a.const_mul f.skew)).sub_const g using 1
  · rfl
  · unfold drive; ring

theorem derivatives {s : ℝ} (hs : s ∈ unit) :
    HasDerivAt (profile f g b d) (first f g b s) s ∧
    HasDerivAt (first f g b) (second f g s) s ∧
    HasDerivAt (second f g) (cubic f s) s ∧ HasDerivAt (cubic f) (fourth f s) s := by
  obtain ⟨u,v,w⟩ := motion f hs
  have a := hasDerivAt_id' s
  have L : HasDerivAt (along f g) (rate f s) s := by
    convert (dPenalty f g _).comp s u using 1 <;> first | rfl | (unfold rate; ring)
  have E : HasDerivAt (fun t => energyQ f (root f t)) (-(s*rate f s)) s := by
    convert (dEnergy f (root_mem f s)).comp s u using 1
    · rfl
    · rw [binarySlope,log_ratio]
      unfold rate; ring
  have R : HasDerivAt (rate f) (bend f s) s := by
    exact ((drive_deriv f hs).mul v).neg
  have B : HasDerivAt (bend f) (third f s) s := by
    convert ((((v.const_mul (2*f.pair)).mul v).add ((drive_deriv f hs).mul w))).neg using 1
    · rfl
    · unfold third; ring
  have left := hs.1
  have right := sub_pos.mpr hs.2
  refine ⟨?_,?_,?_,?_⟩
  · convert ((((dBinary 0 hs).add (a.mul E)).add ((a.pow 2).mul L)).add
      (a.const_mul b)).add_const d using 1
    · rfl
    · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,first]
      ring
  · convert (((dBinarySlope 0 hs).add E).add ((a.const_mul 2).mul L)).add_const b using 1
    · rfl
    · unfold second; ring
  · have h : HasDerivAt (binaryHess 0) (-(s^2)⁻¹+((1-s)^2)⁻¹) s := by
      convert ((a.inv left.ne').add ((a.const_sub 1).inv right.ne')).sub_const (2*0) using 1
      · ext t; simp [binaryHess,one_div]
      · simp [div_eq_mul_inv]
    convert (h.add (L.const_mul 2)).add (a.mul R) using 1
    · rfl
    · unfold cubic; ring
  · have dl := ((a.pow 2).inv (pow_ne_zero _ left.ne')).neg
    have dr := ((a.const_sub 1).pow 2).inv (pow_ne_zero _ right.ne')
    convert ((dl.add dr).add (R.const_mul 3)).add (a.mul B) using 1
    · rfl
    · simp only [fourth,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
      field_simp; ring

theorem fourth_pos {s : ℝ} (hs : s ∈ unit) : 0 < fourth f s := by
  obtain ⟨u,v,w⟩ := motion_bounds f hs
  have C : |f.pair| ≤ 1/4 := by linarith [f.small,abs_nonneg f.skew]
  have bnd : |bend f s| ≤ 1/16 := by
    unfold bend; rw [abs_neg]
    apply (abs_add_le ..).trans
    linarith [product_bound (product_bound (product_bound
      (show |(2:ℝ)| ≤ 2 by norm_num) C) u) u,product_bound (drive_bound f s) v]
  have tr : |third f s| ≤ 1/8 := by
    unfold third; rw [abs_neg]
    apply (abs_add_le ..).trans
    linarith [product_bound (product_bound (product_bound
      (show |(6:ℝ)| ≤ 6 by norm_num) C) u) v,product_bound (drive_bound f s) w]
  have lo : 2 ≤ 2/s^3 := (le_div_iff₀ (pow_pos hs.1 _)).mpr
    (by linarith [pow_le_one₀ hs.1.le hs.2.le (n := 3)])
  have sl : |s| ≤ 1 := (abs_of_pos hs.1).trans_le hs.2.le
  unfold fourth
  linarith [(abs_le.mp bnd).1,(abs_le.mp (product_bound sl tr)).1,
    div_pos two_pos (pow_pos (sub_pos.mpr hs.2) 3)]
