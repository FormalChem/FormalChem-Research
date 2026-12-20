import BoxFactors
import Mathlib.Algebra.Group.ForwardDiff

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

private theorem axis_low_difference {k d : ℕ} (hd : k < d) (c e u : ℝ) :
    finiteDiff d (fun x => (c-e*x)^k) u = 0 := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    rw [finiteDiff]
    rcases (show k ≤ d by omega).eq_or_lt with rfl | h
    · have h (x : ℝ) := finiteDiff_moment k 0 c e x
      simp only [zero_add,pow_zero,cubeMean_const,mul_one] at h
      rw [h,h,sub_self]
    · rw [ih h,ih h,sub_self]

private theorem axis_difference (k d : ℕ) (c e u : ℝ) :
    finiteDiff d (fun x => (c-e*x)^k) u = e^d * gapMoment k d c e u := by
  by_cases hd : d ≤ k
  · have h := finiteDiff_moment d (k-d) c e u
    rw [Nat.sub_add_cancel hd] at h
    rw [h,gapMoment]; ring
  · simp [axis_low_difference (by omega : k < d),gapMoment,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < d)]

/-- Numerator of the signed gap moment after clearing the power of ε.
Rates use the normalized variable x = 22ε. -/
def boxAxisNumerator (c : ℚ) (k : ℕ) : ℕ → ℕ → Polynomial ℚ
  | 0, u => (C c - X*C ((u:ℚ)/22))^k
  | d+1, u => boxAxisNumerator c k d u - boxAxisNumerator c k d (u+1)

theorem box_axis_numerator_eval (c : ℚ) (k d u : ℕ) (e : ℝ) :
    evalRat (boxAxisNumerator c k d u) (22*e) =
      e^d * gapMoment k d c e u := by
  rw [← axis_difference]
  induction d generalizing u with
  | zero =>
    simp only [boxAxisNumerator,evalRat,map_pow,map_sub,map_mul,aeval_C,aeval_X,finiteDiff]
    push_cast
    congr 1
    change (c:ℝ) - 22*e*((u:ℝ)/22) = _
    ring
  | succ d ih =>
    simp only [boxAxisNumerator,evalRat,map_sub,finiteDiff,← Nat.cast_add_one]
    exact congrArg₂ (·-·) (ih u) (ih (u+1))

/-- A rational polynomial axis table is verified by its finite-difference
numerator. Factorials correspond to ordinary power series. -/
theorem box_axis_table_sound (c : ℚ) (k d u : ℕ) (p : Polynomial ℚ)
    (hp : p * C (k.factorial:ℚ) * (X*C (1/22:ℚ))^d = boxAxisNumerator c k d u)
    {e : ℝ} (he : 0 < e) :
    evalRat p (22*e) = gapMoment k d c e u / k.factorial := by
  have hx : evalRat (X*C (1/22:ℚ)) (22*e) = e := by simp [evalRat]
  have h := congrArg (fun z => evalRat z (22*e)) hp
  change evalRat _ _ = evalRat (boxAxisNumerator c k d u) _ at h
  rw [box_axis_numerator_eval] at h
  have hl : evalRat (p*C (k.factorial:ℚ)*(X*C (1/22:ℚ))^d) (22*e) =
      evalRat p (22*e) * (k.factorial:ℝ) * e^d := by
    simp [evalRat] at hx ⊢
  rw [hl,mul_comm (e^d)] at h
  apply (eq_div_iff (by positivity)).2
  exact mul_right_cancel₀ (pow_ne_zero _ he.ne') h

end
end RefinedBMV.AllNCubic.Interior
