module

public import FormalChemResearch.PerdewSunFx.Rotation

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis
open Complex
noncomputable section

@[expose] def sample (xs : List Pair) (i : ℕ) := xs[i]?.getD (0,0)

@[expose] def sumAt (xs : List Pair) (t : ℝ) :=
  ∑ i ∈ range 61, asC (sample xs i) * (t:ℂ)^i

theorem lagged (xs : List Pair) (t : ℝ) :
    sumAt ((0,0)::xs) t = t*sumAt xs t - asC (sample xs 60)*(t:ℂ)^61 := by
  unfold sumAt
  rw [sum_range_succ' _ 60,sum_range_succ _ 60]
  have h (i : ℕ) : sample ((0,0)::xs) (i+1) = sample xs i := rfl
  have hz : asC (sample ((0,0)::xs) 0) = 0 := by simp [asC,sample]
  simp only [h,hz,zero_mul,add_zero,mul_add,mul_sum]
  rw [show (t:ℂ) * (asC (sample xs 60) * (t:ℂ)^60) =
    asC (sample xs 60) * (t:ℂ)^61 by ring,add_sub_cancel_right]
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem sweep_read (e : PanelEdge) (xs : List Pair) (a b : Pair) (i : ℕ)
    (hi : i < xs.length) :
    let ys := sweep e (a.1+b.1,a.2+b.2) xs
    let u := sample (a::xs) i
    let v := sample (b::ys) i
    sample ys i = rotate e (sample xs i) (u.1+v.1,u.2+v.2) := by
  induction i generalizing xs a b with
  | zero => cases xs with
    | nil => simp at hi
    | cons p ps => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons p ps =>
      exact ih ps p (rotate e p (a.1+b.1,a.2+b.2)) (by simpa using hi)

theorem step_sum (e : PanelEdge) (xs : List Pair) (hx : xs.length = 61)
    (hc : |(center e:ℝ)| ≤ 32768) {t : ℝ} (ht : |t| ≤ 1) :
    let ys := sweep e (0,0) xs
    ‖rightFactor (center e)*sumAt xs t + radius e*I *
        (sumAt ((0,0)::xs) t + sumAt ((0,0)::ys) t) -
      leftFactor (center e)*sumAt ys t‖ ≤ 61*131072 := by
  dsimp only
  simp only [sumAt,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _i ∈ range 61,(131072:ℝ)) ?_ (by norm_num))
  refine sum_le_sum fun i hi => ?_
  have h := sweep_read e xs (0,0) (0,0) i (by rw [hx]; exact mem_range.mp hi)
  let ys := sweep e (0,0) xs
  let u := sample ((0,0)::xs) i
  let v := sample ((0,0)::ys) i
  have ha : asC u + asC v = asC (u.1+v.1,u.2+v.2) := by simp [asC];ring
  simp only [← mul_assoc,← add_mul,← sub_mul,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · rw [norm_pow,norm_real,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) ht
  · rw [ha,show sample ys i = rotate e (sample xs i) (u.1+v.1,u.2+v.2) from h]
    exact rotation_error e _ _ hc

end
end Axis

end FormalChemResearch.PerdewSunFx.D128
