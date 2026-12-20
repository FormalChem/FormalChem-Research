import BoxAxisPoly
import BoxPolyBounds
import BoxAxis

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

theorem box_axis_entry_abs (c : ℚ) (hc : 0 ≤ c) (k d u j : ℕ) :
    |boxAxisEntry c k d u j| = boxAxisEntry c k d u j * (-1)^j := by
  by_cases hj : j ≤ k-d
  · let z := ((k.descFactorial d:ℚ)/k.factorial) *
      ((Nat.fast_choose (k-d) j:ℚ)*c^(k-d-j)*(1/22:ℚ)^j*boxMomentRat d j u)
    have hz : 0 ≤ z := by
      dsimp [z]
      have hn := box_momentRat_nonneg d j u
      positivity
    have h : boxAxisEntry c k d u j = z * (-1)^j := by
      simp only [boxAxisEntry,hj,ite_true,z]
      rw [show (-1/22:ℚ)^j = (1/22:ℚ)^j*(-1)^j by rw [← mul_pow]; norm_num]
      ring
    rw [h,abs_mul,abs_of_nonneg hz,abs_pow]
    rw [mul_assoc z,← mul_pow]
    norm_num
  · simp [boxAxisEntry,hj]

def boxAxisPositive (c : ℚ) (k d u : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (k-d+1), C |boxAxisEntry c k d u j| * X^j

theorem box_positive_axis_majorizes (c : ℚ) (k d u : ℕ) :
    BoxMajorizes (boxAxisPositive c k d u) (boxAxisPoly c k d u) := by
  intro j
  rw [box_axis_poly_coeff,boxAxisPositive,finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases h : j ≤ k-d
  · simp [h,Nat.lt_succ_iff]
  · simp [h,Nat.lt_succ_iff,boxAxisEntry]

theorem box_positive_axis_mass (c : ℚ) (hc : 0 ≤ c) (k d u : ℕ) :
    (boxAxisPositive c k d u).eval 1 = (boxAxisPoly c k d u).eval (-1) := by
  have repr : boxAxisPoly c k d u =
      ∑ j ∈ range (k-d+1), C (boxAxisEntry c k d u j)*X^j := by
    ext j
    rw [box_axis_poly_coeff,finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hj : j ≤ k-d <;> simp [hj,Nat.lt_succ_iff,boxAxisEntry]
  rw [repr,boxAxisPositive]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,box_axis_entry_abs c hc]

private theorem mass_diff_eval (r : ℤ) (k d u : ℕ) :
    (boxMassDiff r k d u:ℝ) = (-1:ℝ)^d*66^k*evalRat (boxAxisNumerator ((r:ℚ)/3) k d u) (-1) := by
  induction d generalizing u with
  | zero =>
    simp [boxMassDiff,boxAxisNumerator,evalRat,← mul_pow]
    congr 1; ring
  | succ d ih =>
    simp only [boxMassDiff,Int.cast_sub,ih,boxAxisNumerator,evalRat,map_sub,pow_succ]
    ring

theorem box_axis_mass_exact (r : ℤ) (hr : 0 ≤ r) (k d u : ℕ) :
    (boxAxisPositive ((r:ℚ)/3) k d u).eval 1 =
      (22:ℚ)^d*(boxMassDiff r k d u:ℚ)/(66^k*(k.factorial:ℚ)) := by
  rw [box_positive_axis_mass _ (by positivity : 0 ≤ (r:ℚ)/3)]
  have hpoly := box_axis_poly_eval ((r:ℚ)/3) k d u (-1/22)
  have hnu := box_axis_numerator_eval ((r:ℚ)/3) k d u (-1/22)
  have hm := mass_diff_eval r k d u
  have hx : (22:ℝ)*(-1/22) = -1 := by norm_num
  rw [hx] at hpoly hnu
  rw [hnu] at hm
  have heval (p : Polynomial ℚ) : ((p.eval (-1):ℚ):ℝ) = evalRat p (-1) := by
    simpa [evalRat,aeval_def] using
      (Polynomial.eval₂_hom (p := p) (algebraMap ℚ ℝ) (-1:ℚ)).symm
  let G := gapMoment k d (((r:ℚ)/3:ℚ):ℝ) (-1/22) u
  change (boxMassDiff r k d u:ℝ) = (-1:ℝ)^d*66^k*((-1/22)^d*G) at hm
  have hcancel : (22:ℝ)^d * (-1)^d * (-1/22)^d = 1 := by
    rw [← mul_pow,← mul_pow]; norm_num
  have hscaled : (22:ℝ)^d * (boxMassDiff r k d u:ℝ) = 66^k*G := by
    rw [hm]
    linear_combination (66^k*G)*hcancel
  apply Rat.cast_injective (α := ℝ)
  rw [heval,hpoly]
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_ofNat]
  have hs : (22:ℝ)^d * (boxMassDiff r k d u:ℝ) =
      66^k * gapMoment k d ((r:ℝ)/3) (-1/22) u := by simpa [G] using hscaled
  rw [hs]
  field_simp


end
end RefinedBMV.AllNCubic.Interior
