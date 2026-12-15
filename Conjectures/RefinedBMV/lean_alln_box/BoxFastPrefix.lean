import BoxIntegerAxis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_prefix_word_congr (r b : ℤ) (cap k d u D : ℕ) (hk : k≤cap) (hb : b≠0) :
    boxFullAxisWord r b cap k d u ≡ boxAxisPack b D (boxAxisInt r cap k d u) [ZMOD b^(D+1)] := by
  rw [box_full_integer_axis_word _ _ _ _ _ _ (max D k) hk (le_max_right ..) hb]
  unfold boxAxisPack
  have he : max D k+1 = (D+1)+(max D k-D) := by omega
  rw [he,sum_range_add]
  have h : b^(D+1) ∣ ∑ i ∈ range (max D k-D), boxAxisInt r cap k d u (D+1+i)*b^(D+1+i) := by
    apply Finset.dvd_sum; intro i _
    use boxAxisInt r cap k d u (D+1+i)*b^i
    rw [pow_add]; ring
  simpa only [add_zero] using (Int.ModEq.refl (n := b^(D+1))
    (∑ i ∈ range (D+1), boxAxisInt r cap k d u i*b^i)).add (Int.modEq_zero_iff_dvd.mpr h)

private theorem pack_bound (b : ℤ) (hb : 1≤b) (D : ℕ) (z : ℕ → ℤ) :
    |boxAxisPack b D z| ≤ boxAxisMass D z*b^D := by
  rw [boxAxisMass,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro i hi
  rw [abs_mul,abs_of_nonneg (pow_nonneg (by omega : 0≤b) _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by simpa using hi)) (abs_nonneg _)

theorem box_fast_prefix_eq (r b : ℤ) (hr : 0≤r) (hb : 0<b) (cap k d u D : ℕ) (hk : k≤cap)
    (hbound : 2*boxFullAxisWord r (-1) cap k d u < b) :
    boxFastPrefixWord r b cap k d u D = boxAxisPack b D (boxAxisInt r cap k d u) := by
  let s := boxAxisPack b D (boxAxisInt r cap k d u)
  let m := b^(D+1)
  have h₁ := pack_bound b (by omega) D (boxAxisInt r cap k d u)
  have h₂ := box_integer_axis_mass_le r hr cap k d u D hk
  have h₃ : 2*|s| < m := by
    dsimp [s,m]
    calc
      _ ≤ 2*(boxFullAxisWord r (-1) cap k d u * b^D) := by
        exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hb.le _))) (by decide +kernel)
      _ < b*b^D := by
        rw [←mul_assoc]
        exact mul_lt_mul_of_pos_right hbound (pow_pos hb D)
      _ = _ := (pow_succ' b D).symm
  have hc := (box_prefix_word_congr r b cap k d u D hk hb.ne').add (Int.ModEq.refl (n := m) (m/2))
  have h : (boxFullAxisWord r b cap k d u+m/2)%m = (s+m/2)%m := hc
  have hh := abs_le.mp (le_refl |s|)
  unfold boxFastPrefixWord
  change (boxFullAxisWord r b cap k d u+m/2)%m-m/2 = s
  rw [h,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem box_fast_prefix_mass (r b : ℤ) (hr : 0≤r) (hb : 0<b) (cap k d u D : ℕ) (hk : k≤cap)
    (hbound : 2*boxFullAxisWord r (-1) cap k d u < b) :
    (boxFastPrefixWord r b cap k d u D)%(b+1) = boxAxisMass D (boxAxisInt r cap k d u) := by
  rw [box_fast_prefix_eq _ _ hr hb _ _ _ _ _ hk hbound]
  have hz : b ≡ -1 [ZMOD b+1] := by
    apply Int.modEq_iff_dvd.mpr
    use -1; ring
  have H : boxAxisPack b D (boxAxisInt r cap k d u) ≡ boxAxisMass D (boxAxisInt r cap k d u) [ZMOD b+1] := by
    unfold boxAxisPack boxAxisMass
    induction D with
    | zero =>
      simp [box_integer_axis_sign r hr cap k d u 0 hk]
    | succ D ih =>
      rw [sum_range_succ _ (D+1),sum_range_succ _ (D+1)]
      apply ih.add
      rw [box_integer_axis_sign r hr cap k d u (D+1) hk]
      exact (Int.ModEq.refl _).mul (hz.pow _)
  have hn : 0 ≤ boxAxisMass D (boxAxisInt r cap k d u) := sum_nonneg fun i _ => abs_nonneg _
  have hu := box_integer_axis_mass_le r hr cap k d u D hk
  change (boxAxisPack b D (boxAxisInt r cap k d u))%(b+1) = (boxAxisMass D (boxAxisInt r cap k d u))%(b+1) at H
  exact H.trans (Int.emod_eq_of_lt hn (by omega))


end RefinedBMV.AllNCubic.Interior
