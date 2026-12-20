import Stage7CClosure.PhaseDigits

noncomputable section
namespace Stage7C.Phase.Vector
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- The sign bit and all arithmetic on its mask act independently in each
digit. No negative integer is truncated before the offset is added. -/
theorem word_offset {n d : ℕ} {f : ℕ → ℤ} (hf : ∀ i < n, -(d:ℤ) ≤ f i) :
    (encode n f + ↑(d * ones n)).toNat = word n (fun i => (f i + d).toNat) := by
  rw [ones_eq]
  have h : encode n f + (word n (fun _ => d) : ℤ) =
      (word n (fun i => (f i + d).toNat) : ℤ) := by
    rw [cast_word,cast_word,encode,encode,encode,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.toNat_of_nonneg (by have := hf _ i.isLt; omega),add_mul]
  rw [h,Int.toNat_natCast]

def sign (z : ℤ) : ℕ := if 0 ≤ z then 1 else 0

theorem bit_eq {z : ℤ} (hz : |z| < digit) :
    (z + digit).toNat &&& digit = digit * sign z := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  unfold digit sign at *
  rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  split
  · have e : (z + ↑(2^144:ℕ)).toNat / 2^144 % 2 = 1 := by
      norm_num at *
      omega
    rw [e]; simp
  · have e : (z + ↑(2^144:ℕ)).toNat / 2^144 % 2 = 0 := by
      norm_num at *
      omega
    rw [e]; simp

theorem select_eq {z : ℤ} (hz : |z| < digit) :
    (z + digit).toNat &&& ((digit-1)*sign z) = z.toNat := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  unfold sign
  split
  · rw [mul_one,digit,Nat.and_two_pow_sub_one_eq_mod]
    norm_num [digit] at *
    omega
  · rw [mul_zero,Nat.and_zero]
    omega

theorem positive_eq {n : ℕ} {f : ℕ → ℤ} (hf : ∀ i < n, |f i| < digit) :
    (positive n (encode n f) : ℤ) = encode n (fun i => (f i).toNat) := by
  let a := fun i => (f i + digit).toNat
  let s := fun i => sign (f i)
  have hl (i : ℕ) (hi : i < n) : -(digit : ℤ) ≤ f i := (abs_lt.mp (hf i hi)).1.le
  have ha (i : ℕ) (hi : i < n) : a i < base := by
    have := (abs_lt.mp (hf i hi)).2
    norm_num [a,digit,base] at *
    omega
  have hs (i : ℕ) (_ : i < n) : (digit-1) * s i < base := by
    unfold s sign
    split <;> norm_num [digit,base]
  have bits : word n a &&& (digit * ones n) = digit * word n s := by
    rw [ones_eq,word_and ha (fun _ _ => by decide),word,word,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    exact congrArg (· * base^i.val) (bit_eq (hf _ i.isLt))
  have width : (digit * word n s) >>> 144 = word n s := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < digit)
  have sub : digit * word n s - word n s = word n (fun i => (digit-1)*s i) := by
    rw [← show (digit-1)*word n s = digit*word n s-word n s by rw [Nat.sub_mul,one_mul]]
    simp only [word,Finset.mul_sum,mul_assoc]
  change (↑(((encode n f + ↑(digit * ones n)).toNat &&&
    (((encode n f + ↑(digit * ones n)).toNat &&& (digit*ones n)) -
    (((encode n f + ↑(digit * ones n)).toNat &&& (digit*ones n)) >>> 144)))) : ℤ) = _
  rw [word_offset hl,bits,width,sub,word_and ha hs,cast_word]
  unfold encode
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [a,s,select_eq (hf _ i.isLt)]

theorem read_offset {n d k : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i < n, |f i| < d) (hd : 2*d ≤ base) (hk : k < n) :
    (lane (encode n f + ↑(d * ones n)).toNat k : ℤ) - d = f k := by
  have hl (i : ℕ) (hi : i < n) : -(d:ℤ) ≤ f i := (abs_lt.mp (hf i hi)).1.le
  rw [word_offset hl,lane_word _ hk]
  · have := hl _ hk
    omega
  · intro i hi
    have := (abs_lt.mp (hf i hi)).2
    have : 0 < base := by decide
    omega

end Stage7C.Phase.Vector
