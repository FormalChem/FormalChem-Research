import BoxPrefixData
import BoxRowSound

namespace RefinedBMV.AllNCubic.Interior

private theorem prefix_mul (m a b : ℤ) : a*b ≡ boxPrefixProduct m a b [ZMOD m] := by
  have H := ((Int.mod_modEq a m).mul (Int.mod_modEq b m)).symm
  by_cases eq : b%m=0 <;> simpa [boxPrefixProduct,eq] using H

private theorem prefix_second (large small : ℤ) (div : small ∣ large) (a b : Array ℤ) (k : ℕ) :
    boxSecondRow large a b k ≡ boxPrefixSecond small a b k [ZMOD small] := by
  let f := fun i : ℕ => a[i]?.getD 0*b[k-i]?.getD 0
  let g := fun i : ℕ => boxPrefixProduct small (a[i]?.getD 0) (b[k-i]?.getD 0)
  have h (xs : List ℕ) : (xs.map f).sum ≡ (xs.map g).sum [ZMOD small] := by
    induction xs with
    | nil => rfl
    | cons i t ih => exact (prefix_mul small _ _).add ih
  exact ((box_mod_sum_sound large (k+1) f).of_dvd div).trans
    ((h _).trans (box_mod_sum_sound small (k+1) g).symm)

theorem box_prefix_f1_mod (large small : ℤ) (div : small ∣ large) (g h p q : Array ℤ) (k : ℕ)
    (signed : Bool) : boxStageF1 large g h p q k signed ≡ boxPrefixF1 small g h p q k signed [ZMOD small] := by
  have lhs := prefix_second large small div g h k
  have rhs := prefix_second large small div p q k
  cases signed
  · exact lhs.add rhs
  · exact lhs.sub rhs

private theorem div_digit_congr (a b x y : ℤ) (ha : a ≠ 0) (h : x ≡ y [ZMOD a*b]) :
    (x/a)%b=(y/a)%b := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp h
  rw [ht,show x+a*b*t=x+(t*b)*a by ring,Int.add_mul_ediv_right _ _ ha]
  simp

theorem box_prefix_block (w slots shortSlots l stride d : ℕ) (x y : ℤ)
    (hl : stride*l+(d+1)≤shortSlots) (h : x ≡ y [ZMOD ((1 <<< (w*shortSlots):ℕ):ℤ)]) :
    boxStageBlock w slots l stride d x=boxStageBlock w slots l stride d y := by
  simp only [boxStageBlock,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat] at h ⊢
  apply div_digit_congr _ _ _ _ (by positivity)
  apply (h.add_right (boxLaneBias w slots)).of_dvd
  rw [←pow_add,←Nat.mul_add]
  exact pow_dvd_pow _ (Nat.mul_le_mul_left w hl)

theorem box_prefix_sum (w slots shortSlots l stride d : ℕ) (x y : ℤ)
    (hl : stride*l+(d+1)≤shortSlots) (h : x ≡ y [ZMOD ((1 <<< (w*shortSlots):ℕ):ℤ)]) :
    boxStagePrefixSum w slots l stride d x=boxStagePrefixSum w slots l stride d y := by
  unfold boxStagePrefixSum
  rw [box_prefix_block w slots shortSlots l stride d x y hl h]

end RefinedBMV.AllNCubic.Interior
