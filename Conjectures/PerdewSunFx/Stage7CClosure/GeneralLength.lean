import Stage7CClosure.GeneralWeights
import Stage7CClosure.Dyadic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Stage7C.General
open Dyad
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

/-- The line joining the two extreme angles bounds the Euclidean norm
in an octant. Replace the irrational slope by the rational 5/12. -/
theorem octant {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    x^2 + y^2 ≤ (x + 5*y/12)^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right h hy,sq_nonneg y]

theorem length_sq (x y : ℤ) :
    (x:ℝ)^2 + (y:ℝ)^2 ≤ (lengthBound x y : ℝ)^2 := by
  have h := up_spec (5 * min x.natAbs y.natAbs) 12 (by norm_num)
  unfold lengthBound
  rw [Nat.cast_add]
  refine le_trans (b := ((max x.natAbs y.natAbs : ℕ) + (↑(5 * min x.natAbs y.natAbs:ℕ):ℝ)/12)^2)
    ?_ (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr h)) 2)
  rw [Nat.cast_max,Nat.cast_mul,Nat.cast_min,Nat.cast_natAbs,Nat.cast_natAbs,
    Int.cast_abs,Int.cast_abs,Nat.cast_ofNat,← sq_abs (x:ℝ),← sq_abs (y:ℝ)]
  rcases le_total |(y:ℝ)| |(x:ℝ)| with hy|hx
  · rw [max_eq_left hy,min_eq_right hy]
    exact octant (abs_nonneg _) hy
  · rw [max_eq_right hx,min_eq_left hx,add_comm ((|(x:ℝ)|)^2)]
    exact octant (abs_nonneg _) hx

theorem projected_bound (θ : ℝ) (x y : ℤ) :
    |(Real.cos θ * (x:ℝ) - Real.sin θ * (y:ℝ))/2^104| ≤
      val (lengthBound x y * 2^248) := by
  have h : (Real.cos θ * (x:ℝ) - Real.sin θ * (y:ℝ))^2 ≤ (x:ℝ)^2 + (y:ℝ)^2 := by
    have he := congrArg (fun z : ℝ => z*((x:ℝ)^2+(y:ℝ)^2)) (Real.sin_sq_add_cos_sq θ)
    linarith only [he,sq_nonneg (Real.sin θ * (x:ℝ) + Real.cos θ * (y:ℝ))]
  have hm : |Real.cos θ * (x:ℝ) - Real.sin θ * (y:ℝ)| ≤ (lengthBound x y : ℝ) :=
    le_of_sq_le_sq (by rw [sq_abs]; exact h.trans (length_sq x y)) (by positivity)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104)]
  refine (div_le_div_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 2^104)).trans_eq ?_
  norm_num [val,D]
  ring

end Stage7C.General
