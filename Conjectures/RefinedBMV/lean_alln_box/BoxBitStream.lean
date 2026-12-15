import BoxStreamingColumn

namespace RefinedBMV.AllNCubic.Interior

def boxBitDigits (width mask : Nat) (half target : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, _ => 0
  | n+1, x, num, den =>
    (((x &&& mask : Nat) : Int) - half) * num / den +
      target * boxBitDigits width mask half target n (x >>> width) num (den * 22)

private theorem bit_digits (w : Nat) (b : Int) (n x : Nat) (num den : Int) :
    boxBitDigits w (2^w-1) (((2^w : Nat) : Int)/2) b n x num den =
      boxStreamDigits ((2^w : Nat) : Int) b n x num den := by
  induction n generalizing x den with
  | zero => rfl
  | succ n ih =>
    simp only [boxBitDigits, boxStreamDigits, ih, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Int.natCast_emod, Int.natCast_ediv]

def BoxSeedLayout.bitColumn (c : BoxSeedLayout) (x : Int) (k l : Nat) : Int :=
  boxBitDigits c.sourceWidth (2^c.sourceWidth-1) (c.sourceBase/2)
    ((1 <<< c.jetWidth : Nat) : Int) (c.degree+1) x.toNat
    ((2^c.precision*c.betaCap^k*c.qCap^l : Nat) : Int)
    ((c.betaCap.factorial*c.qCap.factorial*63^k*12^l : Nat) : Int)

private theorem bit_column (c : BoxSeedLayout) (x : Int) (k l : Nat) :
    c.bitColumn (x % (2 : Int)^(c.sourceWidth*(c.degree+1))) k l =
      c.streamColumn (x % (2 : Int)^(c.sourceWidth*(c.degree+1))) k l := by
  have h : c.sourceBase = ((2^c.sourceWidth : Nat) : Int) := by
    simp [BoxSeedLayout.sourceBase, Nat.shiftLeft_eq]
  unfold BoxSeedLayout.bitColumn BoxSeedLayout.streamColumn
  rw [h, bit_digits, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]

def BoxSeedLayout.bitRound (c : BoxSeedLayout) (k : Nat) (xs : List Int) : Int :=
  xs.zipIdx.foldr (fun p acc =>
    c.bitColumn (p.1 % ((2 : Int)^(c.sourceWidth*(c.degree+1)))) k p.2 +
      (((1 <<< c.jetWidth : Nat) : Int)^c.jetStride)*acc) 0

theorem box_stream_bit_round (c : BoxSeedLayout) (k : Nat) (xs : List Int) :
    c.streamRound k xs = c.bitRound k xs := by
  simp only [BoxSeedLayout.streamRound, BoxSeedLayout.bitRound, bit_column]

end RefinedBMV.AllNCubic.Interior
