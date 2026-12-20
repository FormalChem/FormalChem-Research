import BoxRowSound
import BoxKernelData

namespace RefinedBMV.AllNCubic.Interior

theorem box_bias_geom (b h : ℤ) (n : ℕ) :
    boxBias b h n * (b-1) = h*(b^n-1) := by
  induction n with
  | zero => simp [boxBias]
  | succ n ih =>
    rw [boxBias,pow_succ]
    linear_combination b*ih

private theorem shift_pow (w j : ℕ) :
    (((1 <<< (w*j) : ℕ):ℤ)) = (((1 <<< w : ℕ):ℤ))^j := by
  simp only [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

private theorem box_lane_bias_eq (w s : ℕ) (hw : 0 < w) :
    boxLaneBias w s = boxBias ((1 <<< w : ℕ):ℤ) (((1 <<< w : ℕ):ℤ)/2) s := by
  let b : ℤ := (1 <<< w : ℕ)
  have hb : 1 < b := by
    change (1:ℤ) < ((1 <<< w : ℕ):ℤ)
    exact_mod_cast (show 1 < (1 <<< w : ℕ) by simpa [Nat.shiftLeft_eq] using Nat.one_lt_two_pow hw.ne')
  unfold boxLaneBias
  rw [shift_pow]
  change (b/2)*(b^s-1)/(b-1) = boxBias b (b/2) s
  rw [← box_bias_geom b (b/2) s,Int.mul_ediv_cancel _ (by omega)]

private theorem bias_add (b h : ℤ) (n t : ℕ) :
    boxBias b h (n+t) = boxBias b h n + b^n*boxBias b h t := by
  induction n with
  | zero => simp [boxBias]
  | succ n ih =>
    rw [Nat.succ_add,show boxBias b h ((n+t)+1) = h+b*boxBias b h (n+t) from rfl,
      ih,show boxBias b h (n+1) = h+b*boxBias b h n from rfl,pow_succ]
    ring

theorem box_lane_eq_digit (w slots j : ℕ) (hw : 0 < w) (hj : j < slots) (x : ℤ) :
    boxLane w slots j x = boxPackedDigit ((1 <<< w : ℕ):ℤ) (((1 <<< w : ℕ):ℤ)/2) j x := by
  let b : ℤ := (1 <<< w : ℕ)
  have hb : 0 < b := by
    change (0:ℤ) < ((1 <<< w : ℕ):ℤ)
    exact_mod_cast (show 0 < (1 <<< w : ℕ) by simp [Nat.shiftLeft_eq])
  have s : slots = (j+1)+(slots-(j+1)) := by omega
  unfold boxLane boxPackedDigit
  rw [box_lane_bias_eq w slots hw,shift_pow]
  change ((x+boxBias b (b/2) slots)/b^j)%b-_ = _
  rw [s,bias_add]
  rw [show x+(boxBias b (b/2) (j+1)+b^(j+1)*boxBias b (b/2) (slots-(j+1))) =
      (x+boxBias b (b/2) (j+1)) + (boxBias b (b/2) (slots-(j+1))*b)*b^j by rw [pow_succ]; ring,
      Int.add_mul_ediv_right _ _ (pow_ne_zero _ hb.ne'),Int.add_mul_emod_self_right]

end RefinedBMV.AllNCubic.Interior
