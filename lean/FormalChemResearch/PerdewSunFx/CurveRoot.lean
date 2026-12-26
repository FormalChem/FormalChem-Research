module

public import FormalChemResearch.PerdewSunFx.CurveRoom

public import FormalChemResearch.PerdewSunFx.RootKey

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

theorem root_curve {p q : Edge} {v : Bool} {xs ys : List ℤ} {a : Cap}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns v q)) ys)
    (ok : curved a v xs ys = true) (hc : clear p q v a = true) :
    signAt v (root p q) (baseGrid p q v (gridEntry p q v)) := by
  intro x h₁ y h₂
  have he (e : Edge) (t : ℝ) : place (e.1/2^40) (e.2/2^40) t = interpolate e t := by
    unfold place interpolate; ring
  dsimp only [root]
  rw [he,he,grid_formula]
  intro hr hu _
  have hw : 0 < (if v then (interpolate q y)⁻¹ else interpolate q y) := by
    have := hu.1; split <;> positivity
  have hp := sub_pos.mpr hr.2
  have hq : 0 < 1+interpolate p x := by linarith [hr.1]
  have hz : 0 ≤ (if v then interpolate q y else 1)*(1-interpolate p x)*(1+interpolate p x) := by
    have := hu.1; split <;> positivity
  refine add_nonneg (mul_nonneg scale_positive.le ?_) (mul_nonneg scale_positive.le
    (mul_nonneg hz (payment_nonnegative hr hw)))
  have hb := clear_mean hc h₁ h₂
  dsimp only at hb
  have hd := mul_le_mul_of_nonneg_left (curve_upper hx hy ok h₁ h₂) hz
  linear_combination hb / (3*2^44) + hd / 2^44

theorem curve_record {p q : Edge} {v : Bool} {xs ys ms zs : List ℤ} {a : Cap}
    (hxs : pass false (radialRows p) xs = true)
    (hys : pass true (angularRows q) ys = true)
    (hms : ms = matrixWords v)
    (hzs : middleCheck ms ys zs = true)
    (ho : curved a v xs zs = true)
    (n : ℕ) (ha : polarity n = v)
    (hr : radial[n/50]? = some p) (hq : angle[n%25]? = some q)
    (ht : parse (codeAt (n/50) (n%25) v) = some (.terminal 4))
    (hm : clear p q v a = true) : Done n := by
  refine ⟨p,q,hr,hq,?_⟩
  rw [ha]
  exact ⟨ht,root_curve (pass_correct hxs) (middle_correct (pass_correct hys) hms hzs) ho hm⟩

end Blocks

end FormalChemResearch.PerdewSunFx.D128
