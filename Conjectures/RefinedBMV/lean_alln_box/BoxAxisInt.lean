import BoxAxisPoly

namespace RefinedBMV.AllNCubic.Interior

private theorem choose_identity (k d j : ℕ) :
    k.descFactorial d * (k-d).choose j = k.choose (j+d) * (j+d).descFactorial d := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul (n := k) (k := j+d) (s := d) (by omega)
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using congrArg (d.factorial * ·) h.symm

theorem box_int_axis_sound (rate : ℤ) (cap k d u j : ℕ) (hk : k ≤ cap) :
    boxAxisEntry ((rate:ℚ)/3) k d u j * (cap.factorial:ℚ) * 3^k * 22^j =
      (boxAxisInt rate cap k d u j:ℚ) := by
  by_cases hj : j+d ≤ k
  · have hj' : j ≤ k-d := by omega
    have hf : (0:ℚ) < (j+d).descFactorial d := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    have hf' : (0:ℚ) < k.factorial := by positivity
    have hd : ((cap.factorial/k.factorial:ℕ):ℚ) = (cap.factorial:ℚ)/k.factorial :=
      Nat.cast_div (Nat.factorial_dvd_factorial hk) hf'.ne'
    have hh : (k.descFactorial d:ℚ)*(k-d).choose j =
        (k.choose (j+d):ℚ)*(j+d).descFactorial d := by exact_mod_cast choose_identity k d j
    simp only [boxAxisEntry,boxAxisInt,hj,hj',ite_true,← Nat.choose_eq_fast_choose,
      boxMomentRat,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Int.cast_ofNat,hd]
    rw [show (3:ℚ)^k = 3^(k-d-j)*3^(j+d) by rw [← pow_add]; congr 1 <;> omega]
    rw [div_pow,show (-1/22:ℚ)^j = (-1)^j/22^j by rw [div_pow]]
    field_simp
    linear_combination ((rate:ℚ)^(k-d-j)*(boxStepPower (j+d) d u:ℚ)) * hh
  · rw [boxAxisInt,if_neg hj]
    by_cases h : j ≤ k-d
    · have hd : k < d := by omega
      simp [boxAxisEntry,h,Nat.descFactorial_eq_zero_iff_lt.mpr hd]
    · simp [boxAxisEntry,h]

end RefinedBMV.AllNCubic.Interior
