import BoxFastAxisData
import BoxAxisInt
import BoxPositiveAxis

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private theorem diff_word_eval (r b : ℤ) (k d u : ℕ) :
    (boxDifferenceWord r b k d u : ℝ) =
      3^k*evalRat (boxAxisNumerator ((r:ℚ)/3) k d u) (22*(b:ℝ)) := by
  induction d generalizing u with
  | zero =>
    simp [boxDifferenceWord,boxAxisNumerator,evalRat,←mul_pow]
    congr 1
    ring
  | succ d ih =>
    simp only [boxDifferenceWord,Int.cast_sub,ih,boxAxisNumerator,evalRat,map_sub]
    ring

theorem box_axis_pack_eval (r b : ℤ) (cap k d u D : ℕ) (hk : k≤cap) (hD : k≤D) :
    (boxAxisPack b D (boxAxisInt r cap k d u) : ℝ) =
      (cap.factorial:ℝ)*3^k*evalRat (boxAxisPoly ((r:ℚ)/3) k d u) (22*(b:ℝ)) := by
  let p := boxAxisPoly ((r:ℚ)/3) k d u
  have deg : p.natDegree < D+1 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [p,box_axis_poly_coeff,boxAxisEntry,show ¬j≤k-d by omega]
  rw [show evalRat p (22*(b:ℝ)) = ∑ j ∈ range (D+1), (p.coeff j:ℝ)*(22*(b:ℝ))^j from
    eval₂_eq_sum_range' _ deg _,boxAxisPack,Int.cast_sum,mul_sum]
  apply sum_congr rfl; intro j _
  have h : (boxAxisEntry ((r:ℚ)/3) k d u j:ℝ)*(cap.factorial:ℝ)*3^k*22^j =
      (boxAxisInt r cap k d u j:ℝ) := by exact_mod_cast box_int_axis_sound r cap k d u j hk
  simp only [Int.cast_mul,Int.cast_pow,p,box_axis_poly_coeff,mul_pow]
  rw [← h]; ring

theorem box_full_axis_word_eq (r b : ℤ) (cap k d u D : ℕ) (hk : k≤cap) (hD : k≤D) (hb : b≠0) :
    boxFullAxisWord r b cap k d u = boxAxisPack b D (boxAxisInt r cap k d u) := by
  have hc : (cap.factorial:ℤ)*boxDifferenceWord r b k d u =
      boxAxisPack b D (boxAxisInt r cap k d u)*((k.factorial:ℤ)*b^d) := by
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow]
    rw [diff_word_eval,box_axis_numerator_eval,box_axis_pack_eval r b cap k d u D hk hD,box_axis_poly_eval]
    field_simp
    <;> ring
  rw [boxFullAxisWord,hc,Int.mul_ediv_cancel]
  exact mul_ne_zero (by positivity) (pow_ne_zero _ hb)

theorem box_axis_integer_sign (r : ℤ) (hr : 0≤r) (cap k d u j : ℕ) (hk : k≤cap) :
    |boxAxisInt r cap k d u j| = boxAxisInt r cap k d u j*(-1)^j := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_abs,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,←box_int_axis_sound _ _ _ _ _ _ hk]
  simp only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (cap.factorial:ℚ)),abs_of_nonneg (by positivity : 0 ≤ (3:ℚ)^k),
    abs_of_nonneg (by positivity : 0 ≤ (22:ℚ)^j),box_axis_entry_abs _ (by positivity : 0≤(r:ℚ)/3)]
  ring

theorem box_axis_mass_le_full (r : ℤ) (hr : 0≤r) (cap k d u D : ℕ) (hk : k≤cap) :
    boxAxisMass D (boxAxisInt r cap k d u) ≤ boxFullAxisWord r (-1) cap k d u := by
  rw [box_full_axis_word_eq r (-1) cap k d u (max D k) hk (le_max_right ..) (by norm_num)]
  unfold boxAxisMass boxAxisPack
  have h := sum_le_sum_of_subset_of_nonneg
    (f := fun j => |boxAxisInt r cap k d u j|)
    (range_mono (Nat.succ_le_succ (le_max_left D k))) (fun j _ _ => abs_nonneg _)
  simpa only [box_axis_integer_sign r hr cap k d u _ hk] using h

end
end RefinedBMV.AllNCubic.Interior
