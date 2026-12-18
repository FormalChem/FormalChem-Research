import BoxRoundedNormData

namespace RefinedBMV.AllNCubic.Interior

def boxBitRoundedNorm (w slots stride d l : Nat) (word : Int) : Int :=
  let col := (((word + boxLaneBias w slots) >>> (w*(stride*l))) %
    ((1 <<< (w*(d+1)) : Nat) : Int)).toNat
  let mask := 2^w-1
  let half := ((1 <<< w : Nat) : Int)/2
  ((List.range (d+1)).map fun j => |((((col >>> (w*j)) &&& mask : Nat) : Int) - half)|).sum

theorem box_masked_digit_eq (w j : Nat) (col : Int) (hc : 0 ≤ col) :
    ((((col.toNat >>> (w*j)) &&& (2^w-1) : Nat) : Int) - ((1 <<< w : Nat) : Int)/2) =
      boxBlockDigit w j col := by
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Int.natCast_emod,
    Int.natCast_ediv, Int.toNat_of_nonneg hc, Nat.cast_pow, Nat.cast_ofNat, boxBlockDigit,
    Nat.shiftLeft_eq, one_mul]

theorem box_rounded_norm_bit (w slots stride d l : Nat) (word : Int) :
    boxRoundedNorm w slots stride d l word = boxBitRoundedNorm w slots stride d l word := by
  have eqn : ((word + boxLaneBias w slots) >>> (w*(stride*l))) %
      ((1 <<< (w*(d+1)) : Nat) : Int) = boxStageBlock w slots l stride d word := by
    simp [boxStageBlock, Int.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hc : 0 ≤ boxStageBlock w slots l stride d word := by
    unfold boxStageBlock
    apply Int.emod_nonneg
    simp [Nat.shiftLeft_eq]
  simp only [boxRoundedNorm, boxBitRoundedNorm, eqn, box_masked_digit_eq _ _ _ hc]

end RefinedBMV.AllNCubic.Interior
